#!/usr/bin/env python3
"""Fill a fixed Lean proof hole, with optional offline model retries."""

import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile
import textwrap


HOLE = "  -- LOCAL_PROOF"
DEFAULT_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
PROBES = ("assumption", "rfl", "simp", "decide", "omega")
PROHIBITED = re.compile(
    r'\b(?:sorry|admit|sorryAx|native_decide|run_tac|run_meta|elab|macro|unsafe|axiom)\b'
    r'|[#"\x60«»\x00-\x08\x0b-\x1f]'
)
GUARD = r"""
import Lean

open Lean Elab Tactic in
elab "localFormalizerProof " body:str : tactic => do
  let source := "by\n" ++ String.intercalate "\n"
    (body.getString.splitOn "\n" |>.map ("  " ++ ·))
  match Parser.runParserCategory (← getEnv) (Name.mkSimple "term") source with
  | .error message => throwError "{message}"
  | .ok stx => do
    let proof : TSyntax `term := ⟨stx⟩
    evalTactic (← `(tactic| exact $proof))
""".lstrip()


def atomic_write(path, text):
    partial = path.with_suffix(path.suffix + ".tmp")
    partial.write_text(text, encoding="utf-8")
    partial.replace(path)


def write_json(path, data):
    atomic_write(path, json.dumps(data, ensure_ascii=False, indent=2) + "\n")


def body_from_text(text, header):
    fences = re.findall(r"(?ms)^ *\x60{3}(?:lean4?|)[ \t]*\n(.*?)^ *\x60{3}[ \t]*$", text)
    if len(fences) > 1:
        raise ValueError("Return a single tactic block.")
    body = textwrap.dedent(fences[0] if fences else text).strip()
    if re.match(r"^(?:theorem|lemma)\s", body):
        parts = re.split(r":=\s*by\s*\n", body, maxsplit=1)
        if len(parts) != 2 or " ".join(parts[0].split()) != header:
            raise ValueError("Candidate changed the fixed declaration header.")
        body = parts[1]
        if any(line.strip() and not line.startswith(" ") for line in body.splitlines()):
            raise ValueError("Candidate included text outside the proof.")
    if body.startswith("by\n"):
        body = textwrap.dedent(body[3:]).strip()

    body = textwrap.dedent(
        "\n".join(line for line in body.splitlines() if not line.lstrip().startswith("--"))
    ).strip()
    if not body or PROHIBITED.search(body):
        raise ValueError("Candidate must contain only proof tactics, with no placeholders.")
    return body


class Lean:
    def __init__(self, args, before, after, scratch):
        self.command = shlex.split(args.lean_command)
        self.project = args.project
        self.timeout = args.lean_timeout
        self.theorem = args.theorem
        self.allowed = set(args.allow_axiom or DEFAULT_AXIOMS)
        if args.zero_axioms:
            self.allowed.clear()

        self.before = before
        match = re.search(r"(?ms)^(?:theorem|lemma)\s+[^\n]+.*?:=\s*by\s*\Z", before)
        headers = list(re.finditer(r"(?m)^(?:theorem|lemma)\s+", before)) if match else []
        self.header = (
            " ".join(re.sub(r":=\s*by\s*\Z", "", before[headers[-1].start():]).split())
            if headers else None
        )
        self.after = after
        self.scratch = scratch
        self.guard_ready = False
        self.environment = os.environ.copy()
        paths = [str(scratch), self.environment.get("LEAN_PATH", "")]
        self.environment["LEAN_PATH"] = os.pathsep.join(filter(None, paths))

    def run(self, *options):
        try:
            result = subprocess.run(
                [*self.command, *map(str, options)],
                cwd=self.project, env=self.environment,
                check=False, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                text=True, encoding="utf-8", errors="replace", timeout=self.timeout,
            )
        except subprocess.TimeoutExpired as exc:
            raise ValueError(f"Lean timed out after {self.timeout} seconds.") from exc
        return result.returncode, result.stdout

    def compile_file(self, name, source, *options):
        path = self.scratch / name
        path.write_text(source, encoding="utf-8")
        return self.run("--trust=0", "-R", self.scratch, *options, path)

    def source(self, proof):
        return self.before + proof + "\n" + self.after

    def certified(self, name, source, extra_args=()):
        code, output = self.compile_file(name, source, *extra_args)
        declaration = re.escape(self.theorem)
        zero = re.findall(rf"(?m)^'{declaration}' does not depend on any axioms$", output)
        used = re.findall(rf"(?m)^'{declaration}' depends on axioms: \[([^\]]*)\]$", output)
        if code or len(zero) + len(used) != 1:
            return None, output or "Lean produced no matching axiom audit."
        axioms = used[0].replace("\n", "").split(",") if used else []
        axioms = [name.strip() for name in axioms]
        unexpected = set(axioms) - self.allowed
        if unexpected or "sorryAx" in axioms:
            return None, output + f"\nForbidden axioms: {', '.join(sorted(unexpected | ({'sorryAx'} & set(axioms))))}"
        return axioms, output

    def check(self, body):
        if not self.guard_ready:
            code, output = self.compile_file(
                "LocalFormalizerGuard.lean", GUARD, "-o", self.scratch / "LocalFormalizerGuard.olean",
            )
            if code:
                raise RuntimeError(f"Could not build Lean proof guard:\n{output}")
            self.guard_ready = True

        audit = f"\n#print axioms {self.theorem}\n"
        quoted = self.source("  localFormalizerProof " + json.dumps(body, ensure_ascii=False))
        axioms, diagnostics = self.certified(
            "Candidate.lean", "import LocalFormalizerGuard\n" + quoted + audit,
        )
        if axioms is None:
            return None, diagnostics
        source = self.source(textwrap.indent(body, "  "))
        axioms, diagnostics = self.certified("Verified.lean", source + audit)
        if axioms is None:
            return None, diagnostics
        return {"axioms": axioms, "diagnostics": diagnostics, "source": source}, diagnostics


class LocalModel:
    def __init__(self, model, device):
        import torch
        from transformers import AutoModelForCausalLM, AutoTokenizer

        self.torch = torch
        self.device = torch.device(device)
        if self.device.type == "cuda" and not torch.cuda.is_available():
            raise RuntimeError("CUDA was requested but is unavailable.")
        self.tokenizer = AutoTokenizer.from_pretrained(model, local_files_only=True, trust_remote_code=False)
        dtype = torch.bfloat16
        if self.device.type == "cuda" and not torch.cuda.is_bf16_supported():
            dtype = torch.float16
        self.model = AutoModelForCausalLM.from_pretrained(
            model, local_files_only=True, trust_remote_code=False,
            use_safetensors=True, dtype=dtype, device_map={"": str(self.device)},
        ).eval()

    def generate(self, prompt, index, args):
        torch = self.torch
        tokenizer = self.tokenizer
        batch = tokenizer.apply_chat_template(
            [{"role": "user", "content": prompt}],
            add_generation_prompt=True, tokenize=True, return_dict=True, return_tensors="pt",
            enable_thinking=False,
        )
        input_tokens = batch.input_ids.shape[-1]
        limit = getattr(self.model.config, "max_position_embeddings", None) or args.context
        if input_tokens + args.max_new_tokens > min(args.context, limit):
            raise ValueError("Prompt exceeds the context budget. Reduce surrounding Lean context.")
        torch.manual_seed(args.seed + index)
        batch = batch.to(self.device)
        settings = (
            {"temperature": 1.0, "top_p": 1.0, "top_k": 50}
            if index == 1 else {"temperature": 0.6, "top_p": 0.95}
        )
        pad_token = tokenizer.pad_token_id
        if pad_token is None:
            pad_token = tokenizer.eos_token_id
        with torch.inference_mode():
            output = self.model.generate(
                **batch, **settings, do_sample=index != 1, use_model_defaults=False,
                max_new_tokens=args.max_new_tokens, pad_token_id=pad_token,
            )[0, input_tokens:]
        return tokenizer.decode(output, skip_special_tokens=True), input_tokens, len(output)


def try_candidate(lean, args, label, body, receipt):
    try:
        body = body_from_text(body, lean.header)
        result, diagnostics = lean.check(body)
    except ValueError as exc:
        result, diagnostics = None, str(exc)

    receipt.update({"body": body, "diagnostics": diagnostics, "passed": result is not None})
    if result is not None:
        receipt["axioms"] = result["axioms"]
    write_json(args.out / (label + ".json"), receipt)
    print(f"{label}: {'PASS' if result is not None else 'FAIL'}", flush=True)
    if result is not None:
        atomic_write(args.out / "Verified.lean", result["source"])
        write_json(args.out / "verified.json", receipt)
    return result, body, diagnostics


def run(args, template, lean):
    identity = {"template_sha256": hashlib.sha256(template.encode()).hexdigest(), "theorem": args.theorem}
    manifest = args.out / "task.json"
    if manifest.exists() and json.loads(manifest.read_text()) != identity:
        raise ValueError("Output directory belongs to a different template or theorem.")
    write_json(manifest, identity)
    code, version = lean.run("--version")
    if code:
        raise RuntimeError(f"Could not invoke Lean:\n{version}")
    version = version.strip()
    previous = args.out / "verified.json"
    body, diagnostics = "", ""

    candidates = []
    if previous.exists():
        candidates.append(("replay", json.loads(previous.read_text())["body"]))
    if args.candidate:
        candidates.append(("provided", args.candidate.read_text(encoding="utf-8")))
    if not args.skip_probes:
        candidates.extend((f"probe-{i}", tactic) for i, tactic in enumerate(PROBES, 1))

    for label, candidate in candidates:
        result, body, diagnostics = try_candidate(lean, args, label, candidate, {
            "input_tokens": 0, "generated_tokens": 0, "lean_version": version,
        })
        if result is not None:
            return 0

        if label == "replay":
            previous.unlink(missing_ok=True)
            (args.out / "Verified.lean").unlink(missing_ok=True)

    if not args.attempts:
        return 1

    history = sorted(args.out.glob("attempt-*.json"))
    next_index = 1
    if history:
        last = json.loads(history[-1].read_text())
        next_index = last["attempt"] + 1
        body, diagnostics = last["body"], last["diagnostics"]
    if next_index > args.attempts:
        print(f"Local attempt budget exhausted ({next_index - 1}/{args.attempts}).", file=sys.stderr)
        return 1

    model = LocalModel(args.model, args.device)
    for index in range(next_index, args.attempts + 1):
        prompt = (
            "Fill LOCAL_PROOF. Return only the Lean tactics for this hole in one lean4 code block. "
            "Keep all definitions and statements fixed. Do not use sorry, admit or native_decide.\n\n"
            + template
        )
        if diagnostics:
            prompt += (
                "\nPrevious tactics:\n" + body[-1500:] +
                "\nLean diagnostics:\n" + diagnostics[-2400:]
            )
        output, input_tokens, new_tokens = model.generate(prompt, index, args)
        receipt = {
            "attempt": index, "prompt": prompt, "output": output, "model": str(args.model),
            "input_tokens": input_tokens, "generated_tokens": new_tokens, "lean_version": version,
        }
        result, body, diagnostics = try_candidate(lean, args, f"attempt-{index:06}", output, receipt)
        if result is not None:
            return 0
    return 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("template", type=Path, help="Lean file with one indented -- LOCAL_PROOF line")
    parser.add_argument("--theorem", required=True, help="Fully qualified name for the Lean axiom audit")
    parser.add_argument("--out", type=Path, required=True, help="Directory for proof, diagnostics and retry history")
    parser.add_argument("--project", type=Path, default=Path.cwd(), help="Working directory for Lean")
    parser.add_argument("--lean-command", default="lake env lean", help="Lean argv as a shell-quoted string")
    parser.add_argument("--lean-timeout", type=int, default=30)
    parser.add_argument("--candidate", type=Path, help="Proof body to verify before invoking a model")
    parser.add_argument("--skip-probes", action="store_true")
    parser.add_argument("--allow-axiom", action="append", help="Repeat to override the standard axiom allowlist")
    parser.add_argument("--zero-axioms", action="store_true")
    parser.add_argument("--model", type=Path, help="Existing local Transformers safetensors model directory")
    parser.add_argument("--attempts", type=int, default=0, help="Total local generation attempts, including saved attempts")
    parser.add_argument("--max-new-tokens", type=int, default=384)
    parser.add_argument("--context", type=int, default=8192)
    parser.add_argument("--seed", type=int, default=30)
    parser.add_argument("--device", default="cuda:0")

    args = parser.parse_args()
    if not re.fullmatch(r"[\w']+(\.[\w']+)*", args.theorem):
        parser.error("--theorem must be a fully qualified Lean identifier")
    if args.attempts < 0 or min(args.lean_timeout, args.max_new_tokens, args.context) < 1:
        parser.error("budgets must be positive and attempts must be nonnegative")
    if args.attempts and (args.model is None or not args.model.is_dir()):
        parser.error("local inference requires --model pointing to an existing directory")
    if not shlex.split(args.lean_command):
        parser.error("Lean command must be nonempty")

    template = args.template.read_text(encoding="utf-8")
    lines = template.splitlines(keepends=True)
    holes = [i for i, line in enumerate(lines) if line.rstrip("\n") == HOLE]
    if len(holes) != 1:
        parser.error(f"template must contain exactly one line {HOLE!r}")
    hole = holes[0]
    before = "".join(lines[:hole])
    after = "".join(lines[hole + 1:])
    args.out.mkdir(parents=True, exist_ok=True)
    with (args.out / ".lock").open("w") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            with tempfile.TemporaryDirectory(prefix="local-lean-") as directory:
                return run(args, template, Lean(args, before, after, Path(directory)))
        except (OSError, ValueError, RuntimeError, ImportError) as exc:
            print(f"formalize: {exc}", file=sys.stderr)
            return 2


if __name__ == "__main__":
    sys.exit(main())

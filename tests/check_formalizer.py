"""Exercise the real CLI with a mock at the external Lean command boundary."""

import csv
from contextlib import redirect_stderr, redirect_stdout
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "skills/local-lean-formalize/scripts/formalize.py"
SPEC = importlib.util.spec_from_file_location("formalize", SCRIPT)
formalize = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(formalize)

TEMPLATE = "import Lean\n\ntheorem demo : 1 = 1 := by\n  -- LOCAL_PROOF\n"
VERIFIED = TEMPLATE.replace("-- LOCAL_PROOF", "rfl")
AUDITS = {
    "empty": "'demo' does not depend on any axioms\n",
    "missing": "'other' does not depend on any axioms\n",
    "forbidden": "'demo' depends on axioms: [Classical.choice]\n",
}


class FormalizerContract(unittest.TestCase):
    def test_zero_model_candidate_receipts(self):
        with Path(__file__).with_name("formalizer_cases.tsv").open() as fixture:
            cases = list(csv.DictReader(fixture, delimiter="\t"))
        for case in cases:
            with self.subTest(case=case["case"]), tempfile.TemporaryDirectory() as scratch:
                project = Path(scratch)
                template = project / "Task.lean"
                template.write_text(TEMPLATE)
                candidate = project / "candidate.txt"
                candidate.write_text("rfl\n")
                output = project / "output"
                calls = []
                arguments = [
                    str(SCRIPT), str(template), "--theorem", "demo",
                    "--project", str(project), "--out", str(output),
                    "--lean-command", "fake-lean --fixed", "--candidate", str(candidate),
                    "--skip-probes", "--zero-axioms",
                ]

                def lean(command, **options):
                    calls.append(command)
                    self.assertEqual(command[:2], ["fake-lean", "--fixed"])
                    self.assertEqual(options["cwd"], project)
                    self.assertEqual(options["timeout"], 30)
                    self.assertEqual(options["stdout"], subprocess.PIPE)
                    self.assertEqual(options["stderr"], subprocess.STDOUT)
                    if command[-1] == "--version":
                        return subprocess.CompletedProcess(command, 0, "Lean mock\n")
                    self.assertEqual(command[2:4], ["--trust=0", "-R"])
                    source = Path(command[-1])
                    if source.name == "LocalFormalizerGuard.lean":
                        self.assertIn("localFormalizerProof", source.read_text())
                        self.assertEqual(command[-3], "-o")
                        return subprocess.CompletedProcess(command, 0, "")
                    text = source.read_text()
                    self.assertTrue(text.endswith("#print axioms demo\n"))
                    if source.name == "Candidate.lean":
                        self.assertIn('localFormalizerProof "rfl"', text)
                        if case["case"] == "replay_error":
                            return subprocess.CompletedProcess(command, 0, AUDITS["empty"])
                    else:
                        self.assertEqual(source.name, "Verified.lean")
                        self.assertTrue(text.startswith(VERIFIED))
                    return subprocess.CompletedProcess(command, int(case["lean_exit"]), AUDITS[case["audit"]])

                stdout, stderr = io.StringIO(), io.StringIO()
                with (
                    patch.object(sys, "argv", arguments),
                    patch.object(formalize.subprocess, "run", side_effect=lean),
                    patch.object(formalize, "LocalModel") as inference,
                    redirect_stdout(stdout), redirect_stderr(stderr),
                ):
                    code = formalize.main()
                inference.assert_not_called()
                self.assertEqual(code, int(case["exit"]), stderr.getvalue())
                receipt = json.loads((output / "provided.json").read_text())
                self.assertEqual(receipt["passed"], code == 0)
                self.assertEqual(receipt["input_tokens"], 0)
                self.assertEqual(receipt["generated_tokens"], 0)
                self.assertEqual(receipt["lean_version"], "Lean mock")
                self.assertEqual(len(calls), 4 if case["case"] in {"accepted", "replay_error"} else 3)
                if code == 0:
                    self.assertEqual(receipt["axioms"], [])
                    self.assertEqual((output / "Verified.lean").read_text(), VERIFIED)
                    self.assertEqual(json.loads((output / "verified.json").read_text()), receipt)
                else:
                    self.assertFalse((output / "Verified.lean").exists())
                    self.assertFalse((output / "verified.json").exists())


if __name__ == "__main__":
    unittest.main(verbosity=2)

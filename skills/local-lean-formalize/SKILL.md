---
name: local-lean-formalize
description: 用 Python 驱动本地小模型补全固定的 Lean 4 定理，自动调用 Lean 验收并用诊断重试。适用于用户要求离线形式化、节省云端 token、零模型调用复验或续跑本地证明搜索。
---

# 本地 Lean 形式化

先从原文和钉版库确定完整命题，检索已经覆盖它的冻结声明和库定理。复用匹配结果。需要生成证明时，准备一个可信的 Lean 文件，保留原导入、定义和定理陈述，在目标定理的 `:= by` 下用一行缩进两个空格的 `-- LOCAL_PROOF` 标出证明位置。传给脚本的是小而完整的编译单元，优先导入已有依赖模块，再在文件里写当前目标。

## 零模型 token

```lean
import Lean

namespace Demo
theorem add_bound (x y : Nat) (h : x ≤ y) : x + 7 ≤ y + 7 := by
  -- LOCAL_PROOF
end Demo
```

```bash
python3 scripts/formalize.py Task.lean --theorem Demo.add_bound \
  --project /path/to/lean-project --out /path/to/run
```

示例从本技能目录执行。脚本默认在目标项目里运行 `lake env lean`。无 Lake 项目时用 `--lean-command /path/to/pinned/lean`。默认 `--attempts 0`，只复验已保存的证明、`--candidate` 指定的 tactic 文件以及内置的短 tactic 探针。用 `--skip-probes` 只复验前两类。此模式需要 Python 标准库和 Lean。

## 本地小模型自动迭代

```bash
python3 scripts/formalize.py Task.lean --theorem Demo.add_bound \
  --project /path/to/lean-project --out /path/to/run \
  --model /path/to/local-model --attempts 8 --max-new-tokens 384
```

在已安装 CUDA 版 PyTorch、Transformers 和 Accelerate 的 Python 环境中运行。`--model` 指向已下载的 safetensors 模型目录，需带聊天模板。推荐用已部署的 DeepSeek-Prover-V2-7B 或 Pythagoras-Prover-4B。默认使用 `cuda:0`，模型按需加载一次。脚本离线读取模型，只让它生成证明体，再把上一轮 Lean 诊断送回本地模型。

用 `--max-new-tokens` 限制每轮生成量，用 `--context` 限制输入与生成预算之和。没有通过的结果时，复用同一 `--out` 提高 `--attempts` 可从下一轮续跑。达到次数上限后，优先缩短上下文、补充已核对的库引理或把问题拆成可验收的子命题。Codex 只需读取简要回执，避免逐轮搬运提示、证明和报错。

## 验收与记录

成功时查看运行目录内的 `Verified.lean` 和 `verified.json`。Lean 先在固定陈述的证明位置检查候选，再检查可独立重放的输出文件。默认允许 Lean 的三项标准公理，用 `--zero-axioms` 要求空公理闭包。每轮 JSON 保留实际 Lean 诊断、候选与本地输入和生成 token。零调用路径记录两个 token 计数均为 0。退出码 `0` 表示有验证通过的证明，`1` 表示本轮无通过结果，`2` 表示配置或运行错误。

发布到 trureturing 时，按目标仓核对原文陈述、冻结库、Blueprint、编译与冻结条件。暂存的辅助证明只代表其各自的 Lean 陈述已经通过检查。

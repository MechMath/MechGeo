# MechGeo

MechGeo 是 AAAI 投稿实验使用的几何自动形式化与证明工具。GeoFormalizer 将自然语言题目翻译为几何中间语言 GeoIR，再生成 Lean 4 命题。GeoProver 接收 Lean 命题，尝试证明原陈述，也提供单独的命题修复入口。三个启动脚本默认使用同一组 2 道样题。

## 安装

以下命令在仓库根目录执行。运行实验需要 Linux、Python 3.10 或更高版本、Lean 和 Bubblewrap。Bubblewrap 需要系统允许创建用户及网络命名空间。

```bash
# Ubuntu / Debian
sudo apt update
sudo apt install -y python3 python3-venv git curl build-essential bubblewrap

python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -m pip check
```

脚本默认使用本仓库的 `.venv/bin/python`。已有 Python 环境也可以使用，先在该环境中安装依赖，再通过 `PY=/path/to/env/bin/python` 指定解释器。

安装 Lean 版本管理器 elan 后，Lake 会根据仓库内的 `lean-toolchain` 选择 Lean 4.27.0，并根据 `lake-manifest.json` 获取固定版本的依赖。首次安装和下载依赖时需要联网。[elan 安装说明](https://lean-lang.org/install/manual/)

```bash
# 首次安装 elan 时执行
curl -sSf https://elan.lean-lang.org/elan-init.sh | sh
source "$HOME/.elan/env"

lake exe cache get
lake build
```

`lake build` 构建 `GeoTheorem`、`GeoIR` 和 `GeoCert`。几何定义、代数化策略和证书检查源码均在本仓库内。部分代数搜索策略还可使用系统提供的 `Singular` 可执行文件。

## 先做离线检查

前三条命令分别加载样题、检查输入并显示选题数量。最后一条运行回归测试，其中的 Lean 检查使用上一步编译的库。四条命令均可在未登录模型服务时运行。

```bash
bash scripts/run_formalizer.sh --dry-run
bash scripts/run_prover.sh --dry-run
bash scripts/run_prover_repair.sh --dry-run
.venv/bin/python -m unittest discover -s tests -v
```

## 运行一题

Formalizer 启动脚本使用 Claude Code 生成命题、Codex CLI 评估忠实度。两个 Prover 启动脚本使用 Codex CLI。先安装并登录相应的命令行工具，再把下面的模型占位符替换为账号可用的模型名。安装 Python 依赖后仍需单独安装这些 CLI。[Claude Code 安装说明](https://code.claude.com/docs/en/setup) · [Codex CLI 安装说明](https://developers.openai.com/codex/cli/)

```bash
# 形式化并用 Lean 检查命题
MODEL='<Claude 模型名>' JUDGE='codex:<Codex 模型名>' WORKERS=1 CHECK_WORKERS=1 \
  bash scripts/run_formalizer.sh --limit 1

# 证明输入中的原命题
MODEL='<Codex 模型名>' WORKERS=1 \
  bash scripts/run_prover.sh --limit 1

# 尝试原命题证明，必要时提交反证、修复后的命题和见证
MODEL='<Codex 模型名>' WORKERS=1 \
  bash scripts/run_prover_repair.sh --limit 1
```

脚本保留了实验所用的模型和预算默认值。可用 `--help` 查看各入口的参数，通过 `WORKERS` 设置并行题数。Prover 的 `TIMEOUT` 是单题代理预算（秒），`LEAN_TIMEOUT` 是单次最终 Lean 检查的超时（秒）。

## 实验输入

| 文件 | 题数 | 用途与来源 |
| --- | ---: | --- |
| [lean_proof_bench_v2_selected.json](data/lean_proof_bench_v2_selected.json) | 2 | 从原始工作表选出的样题，含题面与 Lean 陈述，供三个脚本快速试跑。 |
| [informal_200.json](data/informal_200.json) | 200 | 投稿实验的原始自然语言输入，保留题目 ID、来源标签与题面。 |
| [mg200_prover.json](data/mg200_prover.json) | 200 | MG200 证明实验的固定输入，从实验文件 `Geoformalizer_generated_our.json` 提取生成的 Lean 陈述，保留原顺序。 |
| [imo14_repair.json](data/imo14_repair.json) | 14 | 从 `Geoformalizer_generated_our_IMO_unsolved14.json` 提取的 IMO 修复实验输入。 |

每条命令可先加 `--dry-run` 核对题数。去掉该参数即可按脚本配置调用模型。

```bash
DATASET=informal200 bash scripts/run_formalizer.sh --dry-run
BENCH=data/mg200_prover.json bash scripts/run_prover.sh --dry-run
BENCH=data/imo14_repair.json bash scripts/run_prover_repair.sh --dry-run
```

自己的题目可用 JSON 的 `problems` 数组传入。Formalizer 也接受 JSONL，每行一题。文本字段支持 `informal`、`problem` 或 `problem_nl`。以下样例同时适用于形式化和证明入口，分别通过 `DATASET` 和 `BENCH` 指定文件路径。

```json
{"problems": [{"id": "mechgeo_half_positive_example", "informal": "Prove that one half is positive.", "lean": "theorem mechgeo_half_positive_example : (1 / 2 : ℝ) > 0 := by sorry"}]}
```

## 如何解读结果

- **形式化。** `summary.json` 中的 `typecheck` 统计 Lean 能接受的命题。生成文件可以含有 `by sorry` 的证明占位符。查看 `samples.jsonl` 可区分生成、编译和忠实度反馈。
- **忠实度。** 默认启用裁判时，加权项为 `0.7 × 裁判分 + 0.3 × 点名覆盖率`，脚本阈值为 `0.6`。低于 `0.3` 的裁判分会限制最终分数，结构检查另行标记退化命题。请求的裁判未返回有效结果时，样本记录 `judge_error`，汇总显示错误数，命令以非零状态退出。
- **多项式等价。** 可选的 `--metric polyeq` 将生成陈述与参考陈述的代数约束作比较。无法提取完整约束或需要处理有序不等式时，比较器返回 `undetermined`。
- **严格证明。** `proved` 统计原陈述通过 Lean 检查、证明无占位且公理依赖通过检查的题数。启动脚本会先移除 Lean 输入中可能带有题面或解答的注释。最终复核在禁用网络、使用临时主目录的 Bubblewrap 环境中运行。
- **命题修复。** `proved_repaired` 要求同时通过原命题的 Lean 反证、修复后命题的证明，以及针对该命题实际参数和假设的存在性见证。`proved_total` 是 `proved` 与 `proved_repaired` 之和。只有 CAS 诊断或缺少见证的待审结果不计入该总数。修复是否忠实于自然语言原题仍需另行评估。

仓库保留了证明实验当时使用的 Lean 输入。当前 Formalizer 修正了数值字面量的实数类型和忠实度计分，重新生成的命题及新验证器的统计可能与投稿记录不同。比较两次运行时，请同时记录输入文件、模型、预算和代码版本。

## 输出与续跑

每次启动会在 `results/` 下创建独立的运行目录，并打印路径。要续跑一次实验，用 `OUT` 指向它，沿用相同的选题和实验参数。例如，两次执行以下命令将复用同一份可恢复的结果。

```bash
OUT=results/mg200-one BENCH=data/mg200_prover.json WORKERS=1 \
  MODEL='<Codex 模型名>' bash scripts/run_prover.sh --limit 1
```

`run-config.json` 记录配置及输入指纹。模型、选题或相关参数改变时请指定新的输出目录。一个目录同时允许一个运行进程。Prover 将逐题状态写入运行目录的 `results/`，证明工作文件写入 `work/`，汇总写入 `summary.json`。代理登录状态与可恢复会话保存在用户私有目录 `~/.mechgeo/sessions/`。

## 许可证与数据来源

MechGeo 的自有代码采用 [Apache License 2.0](LICENSE)。`data/` 中的题面及第三方材料沿用各自来源的授权条件。实验记录的 200 道题来自 PriminaryBench（22）、IMOBench（43）、LeanGeoBench_GeoTheorem（77）和 OmniGeometry（58）。源文件保留了来源标签，复用或再分发题目时需核对相应来源的许可及署名要求。Lean、Mathlib、DSLean 和其他依赖适用各自的许可证。

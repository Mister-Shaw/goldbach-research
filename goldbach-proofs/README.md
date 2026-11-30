# 哥德巴赫猜想研究代码

本目录保存两个研究任务的 Lean 源码。每份源码都保留了原分支中的定理名和前提。

| 源码 | 内容与证明状态 |
| --- | --- |
| [Mertens 下界](lean/Conjectures/Cuts/Task47d0aca2ea0a7c6a11464fda.lean) | 形式化了部分区间的无条件下界。`CurrentBoxJoin.frozen_of_riemannHypothesis` 以普通黎曼猜想（RH）为前提，推出任务所要求的完整下界。 |
| [五个二次幂](lean/Conjectures/Cuts/Taske3fd73016ffe2702a766b4a3.lean) | 研究充分大偶数表示为两个素数与五个正指数的 2 的幂之和。代码给出了计数判据及分段计数结果，逐个偶数所需的下界仍是前提。 |
| [Mertens 研究台提交版](variants/external-rh/lean/Conjectures/Cuts/Task47d0aca2ea0a7c6a11464fda.lean) | 对每个实数 `x > 10^15` 给出任务要求的倒数素数和下界，证明调用研究台 `Main` 模块中的 `riemannHypothesis`。本地 Lean 4.36.0 编译及 `CheckLemma` 内核核验通过。 |

## 复核源码

两份主源码使用 [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs) 的项目环境。下表列出各自的上游基线，以及归档源码对应的本地研究提交。

| 任务 | 上游基线 | 本地研究提交 |
| --- | --- | --- |
| Mertens 下界 | `cb6e6b22d10792fb5888b90ebdbe1d1694fdbc96` | `5cfc4a9716fd9614fdd64ebe7906c6a54afc2ce3` |
| 五个二次幂 | `f61b1fef0b14cca66fa5345f7e52a9c107523ee8` | `7591f6e87a709cc895a074c6ca5119a3baa3d0ee` |
| Mertens 研究台提交版 | `db5574dbfe31223dfff3a62489377c3b7802f085` | `eb613d88e9d719fb633f5aa9b2b21be1af5bdc17` |

检出对应上游基线，将要验证的主源码按 `lean/Conjectures/Cuts/` 原路径复制进去。在上游 `lean/` 目录下，用仓库指定的 Lean 4.36.0 和 `lake-manifest.json` 锁定的 Mathlib 运行对应命令。

```sh
lake exe cache get
lake build Conjectures.Cuts.Task47d0aca2ea0a7c6a11464fda
```

五个二次幂任务在其上游基线运行 `lake exe cache get` 后，执行 `lake build Conjectures.Cuts.Taske3fd73016ffe2702a766b4a3`。

Mertens 研究台提交版与主源码使用同一模块名。复核时，在上表对应基线的独立工作树中，将 `variants/external-rh/lean/` 内的文件按原路径放入 `lean/`，并使用研究台 `grh_show_term` 包提供的 `Main` 及其传递依赖。本地 `CheckLemma` 核对了任务指定的命题，并重新检查了 69,718 个常量，结果为 `ACCEPTED (check)`。

2026 年 11 月 30 日，`mister-shaw` 向研究台提交了这份源码。提交编号为 `8e8a9bf05607b7d29bc6ac00a8d4b4f3a4d819c3`，回执状态为 `released`，未列出正式裁决。该题的线上 `ACCEPTED` 记录对应另一份证明。归档源码的 SHA-256 为 `c5326b5e918fe4829afce1c9382c7be3612ee57aba21ca04bd5af9df291109bf`。[研究台题目](https://www.movan.tech/goldbach/?lang=zh&lemma=L-goldbach-cut-47d0aca2ea0a7c6a11464fda) · [同题验收记录](https://www.movan.tech/goldbach/api/record-manifest?run=1796049975939543&attempt=1)

上游代码使用 [Apache License 2.0](LICENSE)。各源码保留了引用和改编说明。

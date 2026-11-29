# 哥德巴赫猜想研究代码

本目录保存两个研究任务的 Lean 源码。每份源码都保留了原分支中的定理名和前提。

| 源码 | 内容与证明状态 |
| --- | --- |
| [Mertens 下界](lean/Conjectures/Cuts/Task47d0aca2ea0a7c6a11464fda.lean) | 形式化了部分区间的无条件下界。`CurrentBoxJoin.frozen_of_riemannHypothesis` 以普通黎曼猜想（RH）为前提，推出任务所要求的完整下界。 |
| [五个二次幂](lean/Conjectures/Cuts/Taske3fd73016ffe2702a766b4a3.lean) | 研究充分大偶数表示为两个素数与五个正指数的 2 的幂之和。代码给出了计数判据及分段计数结果，逐个偶数所需的下界仍是前提。 |
| [Mertens 外部 RH 版本](variants/external-rh/lean/Conjectures/Cuts/Task47d0aca2ea0a7c6a11464fda.lean) | 单独保存的候选版本。它通过 `import Main` 引用外部项目的 `riemannHypothesis`。本次归档核对了源码字节，外部依赖链的完整编译尚待验证。 |

## 复核源码

两份主源码使用 [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs) 的项目环境。下表列出各自的上游基线，以及归档源码对应的本地研究提交。

| 任务 | 上游基线 | 本地研究提交 |
| --- | --- | --- |
| Mertens 下界 | `cb6e6b22d10792fb5888b90ebdbe1d1694fdbc96` | `5cfc4a9716fd9614fdd64ebe7906c6a54afc2ce3` |
| 五个二次幂 | `f61b1fef0b14cca66fa5345f7e52a9c107523ee8` | `7591f6e87a709cc895a074c6ca5119a3baa3d0ee` |

检出对应上游基线，将要验证的主源码按 `lean/Conjectures/Cuts/` 原路径复制进去。在上游 `lean/` 目录下，用仓库指定的 Lean 4.36.0 和 `lake-manifest.json` 锁定的 Mathlib 运行对应命令。

```sh
lake exe cache get
lake build Conjectures.Cuts.Task47d0aca2ea0a7c6a11464fda
```

五个二次幂任务在其上游基线运行 `lake exe cache get` 后，执行 `lake build Conjectures.Cuts.Taske3fd73016ffe2702a766b4a3`。

外部 RH 版本使用同一个 Mertens 模块名。复核该版本时，单独使用一份 Mertens 工作树，并为 Lean 配置外部项目的 `Main` 及其传递依赖。源码指定的外部项目提交为 [`14f383e5`](https://github.com/leanprover-community/riemann-hypothesis/tree/14f383e5edeae10b9991d9b8aec26b58aabc57eb)。

上游代码使用 [Apache License 2.0](LICENSE)。各源码保留了引用和改编说明。

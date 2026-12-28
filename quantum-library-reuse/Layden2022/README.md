# Layden 2022 • Lean 对照

实验目标是 Layden (2022) 式 (12)–(14) 的误差界。两条证明都以 `LaydenSpec.lean` 的 `Target.Layden` 为验收条件。任意有限维复厄米矩阵、非负时间和正整数步数，使用欧氏算子范数。矩阵最右因子先作用，每步先 A 再 B。命题允许 t=0，包含两个块范数取小、双交换子两种权重取优以及酉差上界 2。没有附加精度、对易或小时间假设。数值例、选步反解及测量特例不在本次目标内。

## 固定来源

- [Qatlib](https://github.com/quantum-atlas-ai/qatlib/tree/98d8f86bce8b759e9e52c4977b960bd1d5bbf19a) • 4.35.0
- [FQFP](https://github.com/BryceT233/Foresight-Quantum-Formalization-Projects/tree/9261b7066fcbab7132fb50ab1afe7b8da51c67c4) • 4.37.1
- [Layden, PRL 128, 210501](https://doi.org/10.1103/PhysRevLett.128.210501) • [v1](https://arxiv.org/abs/2107.08032v1)

## 先看验证结果

[RESULTS.md](RESULTS.md) 给出定理、对照结果和计数口径。验收用的两个文件是 [CheckQ.lean](stock/CheckQ.lean) 和 [CheckF.lean](stock/CheckF.lean)。[proof-lines.csv](evidence/proof-lines.csv) 按 stock 中的源文件行号标注。用 Python 3 运行 evidence/metrics.py 可重算。evidence/counts.txt 的数字列依次为数学、接口、工程、总计。

## 主实验 · 统一版本直接导入

按 [direct/README.md](direct/README.md) 复现。Lean 与 Mathlib 同为 4.37.0。使用 stock/ 中直接导入两个库的证明，依赖范围包括证明所需的全部模块。Q 侧使用与 Mathlib 匹配的 Physlib 和补丁，F 侧保留原始源码。双方用原始一阶、二阶误差定理和证明。[Q-direct.log](evidence/Q-direct.log) 与 [F-direct.log](evidence/F-direct.log) 记录最终构建和公理检查输出，[Q-modules.csv](evidence/Q-modules.csv) 和 [F-modules.csv](evidence/F-modules.csv) 分别记录源码散列和编译产物字节数。

## 其他复现方式

**各自锁定环境。** 以下命令供原工具链复核，本次未在这两个环境中运行。`stock/` 保存直接引用仓库模块的代码。进入该目录，按需在两个已安装相应依赖和工具链的固定版本仓库上运行。脚本用临时目录放置实验文件，核对 git commit，调用 lake build 构建相关模块。标准包构建会更新本地构建缓存。

```bash
bash stock.sh Q /path/to/qatlib
bash stock.sh F /path/to/Foresight-Quantum-Formalization-Projects
```

**快速复核。** `isolated/` 是另一个已跑通的源码子集实验，可在不另行安装 Qatlib 和 FQFP 的情况下核验两份证明。进入一个带 Mathlib 的 Lean 4.37.0 项目，使用 Mathlib b19a33db3379b26e9dd8e640ee93c4f0548fca0a，并在项目根目录运行以下脚本。

```bash
lake env bash /path/to/isolated/replay.sh
```

QSlice 和 FSlice 在各自文件内标明上游来源。两者都使用上游一阶与二阶主定理的实际证明。源码子集修改了导入和分节，F 还把 exp_duhamel 的证明改为微积分基本定理路径，contDiff_exp_smul_const 显式指定实标量。这些属于环境适配，不计入论文证明。请以附带的源文件为准，保留上游 Apache-2.0 许可和署名。


源码子集的适配只用于快速复核。主实验直接导入完整模块，包括 FQFP 原始 Duhamel 证明。provenance/verify.sh 读取两个原版仓库中对应的源文件，用抽取程序、补丁和 cmp 核查快速版的来源与证明正文。运行时传入两个原版仓库目录，先 Qatlib 后 FQFP。

```bash
bash provenance/verify.sh /path/to/original/qatlib /path/to/original/fqfp
```

在本目录下校验所归档的文件，请运行 `sha256sum -c SHA256SUMS`。

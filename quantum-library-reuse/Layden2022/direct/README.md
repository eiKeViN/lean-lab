# 在相同工具链上直接导入模块

使用 Lean 4.37.0 与 Mathlib b19a33db3379b26e9dd8e640ee93c4f0548fca0a。脚本 `direct.py` 根据 `modules.json` 在临时目录中重建目标模块用到的全部库内依赖，再分别检查 `stock/` 的共同规格、证明和验收定理。它使用 lean 命令行，不应用整个仓库的 Lake lint 设置。它不依赖 isolated 下的任何文件。原实验并行编译，这里逐个编译以简化复现。

- Qatlib 的版本见主 README。请在单独的源码副本里执行 `git apply /path/to/direct/Qatlib-4.37.0.patch`。其依赖采用 [Physlib v4.37.0](https://github.com/leanprover-community/physlib/tree/v4.37.0)。兼容补丁只改证明写法，不改命题。
- FQFP 的版本见主 README。依赖 [TauCeti 8da081f](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8) 与 FQFP 的 lake-manifest.json 一致。
- 在已构建好相应 Mathlib 模块及依赖的项目中运行。各版代码请在独立目录中准备，避免其他版本的同名模块出现在 LEAN_PATH 上。输入散列可在 `sources.sha256` 核对。

```bash
lake env python3 /path/to/direct/direct.py Q /path/to/qatlib-compat /path/to/physlib
lake env python3 /path/to/direct/direct.py F /path/to/fqfp /path/to/TauCeti
```

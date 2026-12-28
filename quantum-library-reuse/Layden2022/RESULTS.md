# Layden 2022 的一次 Lean 对照实验

本实验比较同一条数学结论在两个库中的新增证明。选取 [Layden 2022](https://doi.org/10.1103/PhysRevLett.128.210501) 式 (12)–(14) 的主误差界。两个独立文件分别给出 `onQ : Target.Layden` 与 `onF : Target.Layden`。相同的规格文件单独导入 Mathlib，它不引用任何一个待测库。

## 验证范围

**两份证明均已由 Lean 直接导入待测库并验收。** 两个实验都采用 Lean 4.37.0 与 [Mathlib b19a33d](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a)。两个验收定理的 `#print axioms` 分别只列出 `propext`、`Classical.choice`、`Quot.sound`。没有使用 `sorry`、自设公理或外部数值证书。核验覆盖这两个定理的导入链，未对整个仓库做独立内核重放。

| 路径 | 固定版本与实际环境 | 编译范围 |
|---|---|---:|
| [Qatlib 98d8f86](https://github.com/quantum-atlas-ai/qatlib/tree/98d8f86bce8b759e9e52c4977b960bd1d5bbf19a) | 原定 Lean 4.35.0。改用 [Physlib v4.37.0](https://github.com/leanprover-community/physlib/tree/v4.37.0)，在单独副本适配一处欧氏空间改写 | 29 个 Qatlib 和 47 个 QuantumInfo 模块 |
| [FQFP 9261b70](https://github.com/BryceT233/Foresight-Quantum-Formalization-Projects/tree/9261b7066fcbab7132fb50ab1afe7b8da51c67c4) | 原定 Lean 4.37.1。保留 [TauCeti 8da081f](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8)，FQFP 源码未修改 | 28 个 FQFP 和 93 个 TauCeti 模块 |

这是统一版本下的直接导入实验。两个仓库各自锁定环境的原样构建均未验证。两库的 Lie 和 Strang 误差证明均保持原样。本目录中的 `direct/` 提供导入清单、逐文件散列和兼容补丁，`evidence/` 提供验证输出与可复算计数。

## 1　共同命题

任意自然数维度 D，任意两个 D 阶复厄米矩阵 A、B，非负时间 t，正整数 r。令 $s=t/r$，$E_X(u)=\exp(-iuX)$，$U=E_{A+B}(t)$，$L=E_B(s)E_A(s)$。使用欧氏算子范数，记 $[X,Y]=XY-YX$，$D_X=\|[X,[X,Y]]\|$，其中 Y 取另一块。

$$
\|L^r-U\|\leq\min\left\{
 \frac{\|[A,B]\|t^2}{2r},\quad
 \frac{t}{r}\min(\|A\|,\|B\|)+
 \frac{t^3}{12r^2}\left(\min(D_A,D_B)+\frac{\max(D_A,D_B)}2\right),\quad 2\right\}.
$$

实际执行次序固定为先 A 后 B。没有对输入态、两块的大小关系、对易性或小时间作任何额外假设。范数差的方向与笔记相反，范数值相同。实验止于误差主界，未证明反解步数、测量特例或数值例子。

## 2　哪里需要新增数学

两库都提供一阶与二阶的两项局部误差估计，均保留系数 1/2、1/12、1/24。需要组织的关键推理有两项。

1. **把一串 Lie 步整体改写为 Strang 步。** 令 $P=E_A(s/2)$，$S=P E_B(s)P$。由 $PL=SP$ 推出 $PL^r=S^rP$，所以 $\|L^r-U\|\le\|S^r-U\|+\|[P,U]\|$。若选择 B 的半步，则用反方向的交织关系。整个乘积只计一次端点项，实际电路始终是同一个 $L^r$。
2. **让两个最小值独立。** $[A+B,U]=0$ 给出 $[A,U]=-[B,U]$。无论用 A 还是 B 作半步，端点都可以用 $s\min(\|A\|,\|B\|)$ 控制。因此仍能自由地给较大的双对易子范数配较小的权重 1/24。若只按照范数较小的一块选半步，通常无法同时得到最优的三次项。

| 证明职责 | Qatlib | FQFP |
|---|---|---|
| 一阶全局界 | `product_formula_lie_two_term`、`pf_unitary_power_error`、`pf_evolution_pow` | `firstOrder_twoTerm`、`CStarRing.norm_pow_sub_pow_le`、`exp_smul_eq_pow_of_div` |
| 二阶全局界 | 直接实例化 `product_formula_strang_paid_precision`，只取误差分量 | `secondOrder_twoTerm` 接幂误差，展开 `adPow` |
| 整串抵消 | `transport` 用共轭幂归纳与夹乘收缩 | `shift` 用 Mathlib 的 `SemiconjBy.pow_right` 和酉乘保范 |
| 端点 | `product_formula_conjugation_commutator` 直接给估计，新增 `comm_exact` | `kubo` 用 `expSMulConj_sub_eq_integral` 及保范取得估计，`endpoint` 取小 |
| 朝向与合并 | `via_strang`、`layden` | `shiftedStrang`、`skew` |
| 对齐验收类型 | 矩阵、厄米性、演化均可直接代入 | `matrix` 令生成元为 −iA、−iB，验证反厄米性、标量相容与对易子范数不变 |

## 3　投入计数

按 Lean 顶层声明，Q 侧有 **3 个私有辅助定理、1 个主定理**，另定义 1 个双对易子范数记号。F 侧有 **4 个私有辅助引理、1 个抽象主定理和 1 个矩阵推论**，另定义 2 个记号。两边的共同验收各再用 2 行。顶层声明混合了数学论证和接口工作，因此下表按证明体逐行拆分。

| 库 | 证明 | 数学 | 接口 | 工程 | 合计 |
|---|---|---:|---:|---:|---:|
| Q | comm_exact | 17 | 1 | 3 | 21 |
| Q | transport | 14 | 8 | 0 | 22 |
| Q | via_strang | 2 | 3 | 2 | 7 |
| Q | layden | 17 | 12 | 4 | 33 |
| **Q** | **合计** | **50** | **24** | **9** | **83** |
| F | shift | 9 | 2 | 4 | 15 |
| F | kubo | 3 | 5 | 1 | 9 |
| F | endpoint | 17 | 2 | 2 | 21 |
| F | shiftedStrang | 13 | 13 | 11 | 37 |
| F | skew | 10 | 14 | 6 | 30 |
| F | matrix | 0 | 22 | 0 | 22 |
| **F** | **合计** | **52** | **58** | **24** | **134** |

**计数方法。** 统计 `stock/QProof.lean` 和 `stock/FProof.lean` 中各顶层证明的 `:= by` 之后所有非空、非注释行，含局部 have、分支、calc 及续行。排除 import、声明签名、定义、选项、上游代码、环境适配、共同规格和最后验收。每行按主要职责人工单选，跨行语句原则上随所在推理块分类。数学含新推导、关键不等式和方向选择。接口含实例化已有定理、调整对象及表示、组合库要求的酉性等前提。工程只含局部记号、类型类协调、强制转换、正性、清分母及纯代数正规化。各类边界有判断空间，尤其是混合 tactic。详见 `evidence/proof-lines.csv`。运行 `python3 evidence/metrics.py` 可检查每行恰好标注一次并重算数字。

**如何解释。** 本实现 F 比 Q 多 51 行，其中接口多 34 行，工程多 15 行，数学多 2 行。22 行用于从已证的抽象结论回到矩阵。只看生成元版本时 F 有 112 行，这只能用来解释开销来源，不能取代共同命题对比。两边写法独立，换行、抽象层次和引理选择都会影响数字。数学行数包含基础推演，无法代表创新点个数。这里没有测最短证明、证明搜索耗时或全库覆盖率。

## 4　复用潜力与限制

- Qatlib 的矩阵与时间演化语言和本题匹配。完整库还有 `NestedComm.comm_norm_le`，Mathlib 还有 `Units.conj_pow`。它们可能缩短本次手写的范数估计和幂归纳。
- FQFP 侧得到更一般的结论，适用于满足 C⋆ 条件、星运算与实标量相容的完备实范数代数中的反厄米生成元。完整库也有 `star_neg_I_smul_of_selfAdjoint`、`norm_suzuki2_pow_sub_exp_le` 及共轭余项估计。使用它们需分别适配有限族、求和或共轭差表示。本次使用两项专用定理和局部引理。额外 22 行包含可跨论文复用的转换，不能据此断言库中没有相关 API。
- 若继续比较同类文章，建议并列记录从零到矩阵命题的成本和复用已验证适配层后的边际成本。抽象结论作为额外产出单列。

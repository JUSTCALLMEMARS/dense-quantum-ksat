# 稠密量子 k-SAT 的最优线性规范抽样

本项目形式化了 2026 年 11 月 19 日中文稿《稠密量子 k-SAT 的最优线性规范抽样》的定理 1、引理 2、定理 3、引理 4 和 5、命题 6，以及第 6.3 节的经典推论。建议从 `QSat.theorem1_explicit` 开始阅读。它把上界、带维数因子的下界和最坏样本复杂度写在一个声明中，由 `QSat.theorem1` 展开定义得到。[主定理](QSat/Main.lean)

## 主定理的量词和模型

| 原文中的条件或结论 | 在 Lean 中如何核对 |
| --- | --- |
| 固定正整数 $k,d$，一个常数适用于全部实例 | 在 `theorem1_explicit` 中，`∃ C : ℝ` 位于 `∀ ε`、`∀ n`、`∀ Φ` 之前。取 $0<\varepsilon\le 1$ 和正整数 $n$。 |
| 任意正交投影，允许混合元数 | `Instance.forbidden e` 是该支撑上的复子空间。`Instance.projector` 是到它的正交投影。`projector_of_range` 证明任意正交投影均可这样表示。空支撑和大于 $k$ 的支撑取零投影。 |
| $D(\Phi)\ge\varepsilon n^k$ | `Instance.violations` 是被一个乘积赋值违反的无序支撑集合。`distance_attained` 给出最优赋值，`deletion_minimum` 证明其违约数等于最少删除支撑数。 |
| 抽取 $q$ 个顶点，并检查全部诱导约束有共同乘积态解 | `Instance.samples` 是全体 $q$ 元子集。`rejectProb` 是拒绝子集数除以子集总数。`accepts_iff_local` 把接受条件写为样本顶点上的共同赋值。 |
| 拒绝概率至少 $3/4$ | 上界采用 `min n ⌈C/ε⌉₊`，其中 `⌈·⌉₊` 是取值于自然数的向上取整。全实例有解时，`Instance.perfect_completeness` 给出拒绝概率零。 |
| $k,d\ge 2$ 时的困难实例 | 对每个 $0<\varepsilon\le 1/(3k^k)$ 和每个自然数 $N$，给出某个 $n\ge N$ 和一个 ε-远实例。每个非零投影都恰作用于 $k$ 个顶点，像由一个非零简单张量张成。达到 $3/4$ 拒绝率须有 $q\ge d/(4k^{k-1}\varepsilon)$。 |
| 固定 $k,d\ge 2$ 后的 $\Theta_{k,d}(1/\varepsilon)$ | `sampleComplexity` 取适用于所有正顶点数和远实例的最小顶点预算。`theorem1_order` 给出正数 $c,C,\eta$，使每个 $0<\varepsilon\le\eta$ 都满足双边界。 |

模型中的 $n$ 取正整数，与文中采用顶点均匀分布一致。如果把空总体纳入，$D(\Phi)\ge\varepsilon n^k$ 在 $n=0$ 时自动成立，而空样本总有解。[模型](QSat/Model.lean) · [定理 1 与命题 6 的谓词](QSat/Statements.lean) · [乘积射线及秩一性质](QSat/Rays.lean)

## 证明索引

表中名称均在 `QSat` 命名空间下。各模块可从项目入口 `import QSat` 访问。

| 原文位置 | 可直接查看的 Lean 声明 |
| --- | --- |
| §2.1–2.3，条件行、熵和引理 2 | `ConditionalRows.row_eval`、`ConditionalRows.row_degree`、`Law.lemma2`、`Law.mutual_eq_KL`、`binary_correction_five`。[条件行](QSat/ConditionalRows.lean) · [熵](QSat/Entropy.lean) · [互信息](QSat/Information.lean) |
| §3.1，定理 3 与式 (3.1) | `ProbeModel` 允许每个身份的特征任意依赖整个隐藏字，并在该身份的所有中心间共用。`ProbeModel.best_is_minimum` 证明最小失败率可达，`theorem3` 给出统一比较常数。[实验模型](QSat/Paired.lean) · [定理 3](QSat/Main.lean) |
| §3.2–3.3，引理 4 和 5 | `Evaluation.lemma4` 给出联合特征的乘法界，`Evaluation.lemma5` 给出 (3.2)，`Evaluation.dimension_bound` 给出 $R(T)\le (1-\rho)^{-a}$。[引理 4](QSat/Joint.lean) · [引理 5](QSat/PolynomialTest.lean) · [维数界](QSat/SharpPotential.lean) |
| §4.1–4.4，树上的熵预算 | `ProbeModel.hits_algebraic`、`Node.budget`、`MarkedRecord.root_entropy`、`MarkedRecord.sibling_information`、`ProbeModel.parent_bound`、`ProbeModel.finite_tree_budget` 和 `ProbeModel.treeBudget_bound` 把节点检验、根熵、兄弟互信息和有限层求和接到 (4.6)。叶子预算为 $Kp\log(1/(1-\rho))$。[检验及次数](QSat/Tables.lean) · [节点](QSat/Node.lean) · [根熵](QSat/RootEntropy.lean) · [兄弟互信息](QSat/Sibling.lean) · [合并](QSat/Transcript.lean) · [求和与极限](QSat/TreeBudget.lean) |
| §4.5–4.6，式 (4.7)–(4.9) | `RankTrials.waiting_bound`、`Dyadic.sibling_detection`、`ProbeModel.detection_estimates`。保留 $K=10^4$、同中心双检出系数 $3/4$ 和净系数 $\lambda>0.049$。[秩过程](QSat/RankTrials.lean) · [双检出](QSat/Dyadic.lean) · [三条尺度界](QSat/Scales.lean) · [推出 (3.1)](QSat/Comparison.lean) |
| §5.1–5.2，式 (5.1)–(5.4) | `delta_is_minimum`、`External.asProbe_loss` 和 `siteComparison_of_paired`。实际探针保留接受事件指示量，特征数为 $1+(k-1)(d+1)$，次数界为 $2k-1$。[有序损失](QSat/Ordered.lean) · [探针与投影](QSat/ProbeInstance.lean) · [独立留出样本](QSat/GhostSample.lean) · [式 (5.4)](QSat/Reduction.lean) |
| §5.3，式 (5.5)–(5.7) | `single_site_change`、`best_site_of_minimum`、`training_ratio`、`training_le_twice`、`optimal_derivative`、`optimal_empirical_zero` 和 `half_endpoint`。`iid_sampling` 给出实际有放回样本上 `Pr(接受) ≤ B/(mδ)`。[单点变化](QSat/Loss.lean) · [最优值与端点](QSat/Optimum.lean) · [插值](QSat/Interpolation.lean) |
| §6.1，无放回、混合元数和 $k=1$ | `canonical_le_iid`、`mixed_upper_of_iid`、`unary_rejectProb` 和 `unary_upper`。一元情形可取 $C_{1,d}=\log 4$。[无放回耦合](QSat/Coupling.lean) · [恢复所有元数](QSat/Transfer.lean) · [一元情形](QSat/Unary.lean) |
| §6.2，命题 6 和系数下界 | `Blocks.rank_one`、`Blocks.distance_count`、`Blocks.accepts_few_rare`、`proposition6` 和 `upper_coefficient_lower`。[循环乘积投影](QSat/Blocks.lean) · [命题 6](QSat/Lower.lean) · [系数下界](QSat/Corollaries.lean) |
| §6.3，对角实例与经典推论 | `DiagonalLower.construction` 对每个满足原文阈值的 $n$ 给出 `Pr(拒绝) ≤ Jₖ q ε`。`ClassicalCSP.accepts_iff`、`ClassicalCSP.distance_eq_diagonal`、`ClassicalCSP.rejectProb_eq_diagonal` 和 `ClassicalCSP.classical_order` 给出经典标签模型的对应结论。[逐实例等价](QSat/Classical.lean) · [对角构造](QSat/DiagonalLower.lean) · [经典双边界](QSat/Corollaries.lean) |

## 与原文证明写法的对应

- **射线和秩检验。** 代码用非零复向量代表射线。`passes_rescale` 证明在每个顶点独立乘非零标量保持通过条件。对多项式矩阵 $A(u)$，代码在见证字 $w_0$ 处冻结 $A(w_0)^*$，使用 $\det(A(w_0)^* A(u))$。在满列秩点取该点自身为见证即可检出，秩亏时任意见证均给零。由于左因子固定，次数界仍为 $dD_0$。[射线](QSat/Rays.lean) · [多项式证书](QSat/RankPolynomial.lean)
- **树与等待时间。** 代码按树高递归，把记录的熵、条件势和标记数合为一个量，再对左右子树求和。每份探针身份可选使该量最小的合格记录，拼接两份子记录给出父记录的上界。纠错次数用检出训练中心的次数逐点控制。秩增长用有限时域不等式 $hb\Pr(\text{秩亏})\le d$ 表达，直接得到 (4.8) 所需的概率界。[记录与势](QSat/Transcript.lean) · [二叉树递推](QSat/TreeBudget.lean) · [等待时间界](QSat/RankTrials.lean)
- **插值。** `optimal_derivative` 在最优值可微时给出 (5.6)。在最优多项式切换处，取当前达到最小值的一支控制右侧斜率。对连续的最优值使用 Grönwall 不等式得到与 (5.7) 相同的常数 $B=2^k(e^{A/2}-1)$。[插值证明](QSat/Interpolation.lean)
- **无放回抽样和下界构造。** 耦合先把去重集合补足并施加均匀随机顶点置换，利用置换传递性得到均匀子集。命题 6 取 $n=ks$，活跃分组大小为 $r,s,\ldots,s$，剩下的 $s-r$ 个顶点取孤立点。这给出原文要求的任意大总体、相同远性阈值和下界系数。[耦合](QSat/Coupling.lean) · [构造](QSat/Lower.lean)

## 编译和复核

工程固定 Lean 4.33.0 和 mathlib v4.33.0。安装 Elan 和 Git 后，在解压出的工程目录执行以下命令。全新机器首次构建需要获取工具链和锁定的依赖。`lake exe cache get` 获取 mathlib 的预编译缓存。

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker QSat
```

`Audit.lean` 从公共入口重新检查上界、下界和量词，并输出主要声明的公理依赖。`leanchecker QSat` 会用 Lean 内核逐模块重放本项目的声明。[审计入口](Audit.lean)

mathlib 的锁定提交为 `db584cd6d46c92f209a44c0f1c829460d327499d`。交付前的复建使用了与锁文件匹配的本机依赖缓存。源码包只包含工程源码、构建配置和本说明。[依赖锁文件](lake-manifest.json)

原稿 SHA-256 为 `39630529C6900A3C9A111472725F8EDDA8C3583C5FEE3190BD5123B944EB04E7`。

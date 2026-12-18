# PC-2714 · 全同号稠密长程 Ising 链的热相位样本

[英文论文](output/pdf/ising-phase-v11.pdf) · [证明与复现范围](ProofGuide.md) · [数值记录](records/ising.txt) · [v10 已发布材料](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/tree/a9dacfa9c1f3a5fa259e324a33f4f2bcf06a3bd5/research/v10)

Zongzheng Zhang · Tsinghua University

研究稿 v11。OpenAI Codex 协助推导、写作、形式化和数值核对。当前只得到部分解。下述结果允许所有距离上的耦合都为 $J_{ab}=J|a-b|^{-\alpha}>0$，取 $2<\alpha\le 5/2$ 和任意固定正温度。论文依赖第 4、7、9、10 稿列明的分析引理。

## 哪些情形已经得到控制

| 模型 | 结论 | 位置 |
|---|---|---|
| 满足横场平方和条件的区间分布在入口 | 严格线性时间窗，真实轨道 $Z_j\le C(r^{-\nu}+1/B)$，对所有 $|j|\le cB/2$ 同时成立 | 定理 1，第 2–8 节 |
| 测量区还满足分布条件 | $BZ_j$ 具有共同主项。$\Delta(K_0V)\le C_{K_0}(1+\delta\sqrt V)$，取 $\delta\le V^{-1}$ 时未截断的总变差也一致有界 | 第 8 节 |
| 所有键饱和且为正，横场处处非零，随位置按对数幂减弱 | 任意有限截取及任意探针对都成立，允许在正负二次幂站点任取场强 | 第 3 节 |
| 只有一个次线性长度的区间满足更强的弱场条件 | 对满足几何条件的探针对，时间窗扩大到 $r^{1+\eta}$，相位样本及所有窗宽的总变差都按负幂趋零 | 定理 4，第 9 节 |
| 完全均匀横场，从零场开始变化 | 端点 Pauli X 探针的截断样本向量一阶导数在 $\alpha\ge 1+\sqrt{3/2}$、$j=o(B)$ 时趋零。只改变距输入端至少 $r/8$ 的横场时覆盖全部 $\alpha>2$ 的讨论范围 | 定理 5，第 11–15 节 |

### 第 9 节的固定链

取 $\alpha=9/4$。在非负整数上，每个足够大的 $n=2^k$ 处放置长度 $\lceil(32n)^{9/10}\rceil$ 的区间。区间内用 $h_i=h_0(1+i)^{-7/5}$，其余站点都用常数 $h_0>0$。所有距离上的键都不变。到距离 $r$ 为止，只有 $O(r^{9/10})$ 个站点用了较弱的场。对 $x=0,y=r$，时间范围可取 $|t|\le r^{21/20}$。这不保证同一条链上任意起点的结论。

### 还差什么

第 10 节把真正均匀场的难点表述为同时开启所有区间时的平均响应。式 (22) 是等价判据，尚未得到所需的小量界。第 15 节给出另一条路线。由零场到固定场，需要控制沿整个场强路径积分的二阶余项。取绝对值过早会丢失振荡抵消。五站点数据只核对恒等式。一般的两体哈密顿量和完整 Lean 目标都尚未解决。

## 复现

运行 `python -I -B reproduce.py`，依赖 NumPy 与 SciPy。可加 `--tex` 用 pdflatex 重编论文，或加 `--skip-numeric` 跳过数值检查。持有对应版本授权题面时，加 `--challenge PATH/Challenge.lean` 比对拼接文件与编译记录。准备好 Lean 4.35.0 与匹配的 Mathlib 后加 `--lean` 可重新编译。包内没有受限题面、拼接输入、远端连接配置或用户消息。

相关稿件见 [v4](../../submission/thermal-cuts-v4.pdf)、[v5](../../submission/thermal-front-v5.pdf)、[v6](../../submission/thermal-resonance-v6.pdf)、[v7](../v7/output/pdf/thermal-current-v7.pdf)、[v8](../v8/output/pdf/signed-thermal-current-v8.pdf)、[v9](../v9/output/pdf/frequency-cancellation-v9.pdf)、[v10](../v10/output/pdf/projected-variation-v10.pdf)。

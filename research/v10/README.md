# PC-2714 · 热演化滑动谱窗的总变差

Zongzheng Zhang · Tsinghua University · 2026-12-18

[研究稿 10](output/pdf/projected-variation-v10.pdf) · [核验说明](ProofGuide.md) · [349 条 Lean 记录](../../formal/records/lean.txt) · [有限维检验](records/windows.txt) · [GitHub v9](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/tree/08f15ea9ddaf2168cc68413457310fdb2287b2eb/research/v9)

第 10 稿，作为原部分解的补充公开。OpenAI Codex 协助推导、写作、形式化和数值核对。原题要求覆盖所有允许的哈密顿量。一般情形的完整证明仍待解决。

## 先读哪些部分

| 问题 | 位置 | 结论 |
|---|---|---|
| 第 9 稿定理 2 必须减去端点连线吗 | 第 2 节定理 1 | 对真实单站点轨道、足够大的固定 $K$，总变差一致有界与去掉端点连线校正后的原始总变差一致有界等价。 |
| 能否只测可能导致越界的增量 | 第 3 至 4 节 | 一种窗宽 $B=KV$ 和整数相位的非负样本已经足够。对每个 $j=o(B)$ 要求 $Z_j\to0$，等价于切面平均泄漏在零时刻的一致小量条件。原题的局部对易子结论由此推出。 |
| 只控制有符号一阶矩是否足够 | 第 5 节命题 4 | 抽象有限维幺正轨道能有有界的一阶矩和量级为 $\sqrt V$ 的总变差。这个例子没有给出符合题面要求的自旋链反例。 |
| 哪些模型已能控制总变差 | 第 6 至 8 节定理 5 | 在满足短键方向性估计、入口与空间分布条件的模型中，得到 $\Delta(KV)\le C_K(1+\delta\sqrt V)$。取 $\delta=1/\sqrt V$ 即得常数界。取 $\delta=1/V$ 时未截断的频率代价也有界。仅入口条件结合短键估计即可得到单侧路线的线性时间窗。 |
| 能否给出固定的非对易例子 | 第 9 节定理 7 | 一条固定的整数自旋链，含有横场，近程取 Rudin–Shapiro 符号，超过随位置变化的对数幂阈值后全取正号。对其任意有限截取、探针位置和固定正温度证明了统一界。 |

## 尚未通过的关键情形

对于 $2<\alpha\le5/2$，本稿仍无法控制每个距离尺度都同号的稠密长程相互作用加非对易横场。短键判据在该例上失效。更弱的相位条件仍然可以使用，但尚无针对任意哈密顿量的上界。

## 复现

运行 `python -I -B reproduce.py`，依赖 NumPy 和 SciPy。加 `--skip-numeric` 跳过矩阵实验，或加 `--tex` 用 pdflatex 重编译。持有原题授权文件时，加 `--challenge PATH/Challenge.lean` 核对拼接输入哈希。使用匹配的 Lean 4.35.0 和 Mathlib v4.35.0 环境，加 `--lean` 可重新编译完整审计。未附受限题面、拼接生成的输入、远端连接配置或用户消息。

[第 4 稿](../../submission/thermal-cuts-v4.pdf)、[第 5 稿](../../submission/thermal-front-v5.pdf)、[第 6 稿](../../submission/thermal-resonance-v6.pdf)、[第 7 稿](../v7/output/pdf/thermal-current-v7.pdf)、[第 8 稿](../v8/output/pdf/signed-thermal-current-v8.pdf)和[第 9 稿](../v9/output/pdf/frequency-cancellation-v9.pdf)供核查依赖。

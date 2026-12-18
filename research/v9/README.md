# PC-2714 · 频率抵消与热算符传播

Zongzheng Zhang · Tsinghua University · 2026-12-18

[研究稿 9](output/pdf/frequency-cancellation-v9.pdf) · [核验说明](ProofGuide.md) · [Lean 记录](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/08f15ea9ddaf2168cc68413457310fdb2287b2eb/formal/records/lean.txt) · [矩阵与频谱复算](records/tails.txt) · [GitHub v8](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/tree/c95681904014abdaac67898bfc134d4d321d9efd/research/v8)

这是公开的部分解补充稿。一般情形的证明仍未完成。OpenAI Codex 协助分析、形式化、数值检验和写作。

## 公式（7）的进展

1. **等价的谱窗判据。** 第 3 节定理 2 对能量差做滑动窗口投影，再计算落在每个热切面外的平方范数。将这个非负函数记作 $W_0(u)$，从它减去区间端点的连线，余下函数的总变差记作 $\Delta(B)$。式 (6) 给出原始滤波代价 $C_B$ 的双向估计。只要 $B=KV(r)$，对所有足够大的固定 $K$ 分别要求一致有界，就与 v8 第 4 节式 (7) 等价。只知道 $0\le W_0(u)\le u$ 还不够。
2. **时间域平方积分。** 第 2 节把两个平方和写成实际轨道的时间积分，给出连高频都保留的充分条件。第 4 节定理 3 在任意固定正温度下证明，困难积分在 $|t|\le ar/V(r)$ 内的贡献趋于零。第 5 节式 (11) 给出仍需控制的中间时间段。
3. **真正适用的界。** 第 6 至 7 节在充分高温、$\alpha=5/2$ 时将未截断的频率代价上界改进至 $O(\sqrt{1+\log\log(e+r)})$。在高温且定向矩阵量 $D_*$ 一致有界时得到常数界。第 10 节无条件控制物理频率 $[0,1/r]$ 上的积分。对原题允许的全部模型，仍差 $1/r<u<2KV(r)/r$ 内的统一控制。
4. **原判据可能太强。** 第 8 节的抽象有限维轨道可以在初期保持安静，晚时的振荡仍令绝对代价发散。它没有给出符合原题的自旋链反例。第 9 节给出只盖住增量的余弦上界，并精确估计这种上界的最小代价。

## 复算

本页保留第 9 稿的实验，复算脚本现核对仓库共享的 349 条 Lean 定理。

运行 `python -I -B reproduce.py` 检查文件摘要、Lean 公理清单和矩阵算例。数值部分需要 NumPy 与 SciPy。加 `--skip-numeric` 跳过矩阵测试，或加 `--tex` 用本机 pdflatex 重新生成论文。持有授权题包时可运行 `python -I -B reproduce.py --challenge PATH/Challenge.lean` 比对组装源码摘要。配置 Lean 4.35.0 与 Mathlib v4.35.0 后再加 `--lean` 可以完整重编译。仓库未附受限题面、拼接生成的完整输入或连接配置。

[第 4 稿](../../submission/thermal-cuts-v4.pdf)、[第 5 稿](../../submission/thermal-front-v5.pdf)、[第 7 稿](../v7/output/pdf/thermal-current-v7.pdf) 和 [第 8 稿](../v8/output/pdf/signed-thermal-current-v8.pdf) 可供核查依赖。

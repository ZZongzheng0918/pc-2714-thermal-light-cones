# PC-2714 · 有限温度自旋链上切面概率的瞬时变化率

Zongzheng Zhang · Tsinghua University · 2026-12-18

[英文研究稿](output/pdf/thermal-current-v7.pdf) · [证明与核验范围](ProofGuide.md) · [Lean 公理检查](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/c95681904014abdaac67898bfc134d4d321d9efd/formal/records/lean.txt) · [小规模矩阵检查](records/flux.txt) · [既有提交 #935](https://github.com/OpenRSI-Foundation/physics-commons/issues/935)

研究稿 v7。OpenAI Codex 协助推导、形式化、写作与核验。一般情形仍为部分解。此次补充没有通过官方完整解验收。

## 本次解决了什么

令 $P_i$ 是沿切面删除并恢复跨界项得到的 Gibbs 子空间正交投影，$z(t)=\tau_t(A_x)\rho^{1/2}$，$q_i(t)=\|(1-P_i)z(t)\|_2^2$。对任意固定正温度、任意时刻、任意选出的 $k$ 个切面，研究稿得到以下纸面上界。常数可依赖模型参数。

| 衰减指数 | 选定切面上的 $\sum_i\lvert q_i'(t)\rvert$ |
|---|---|
| $5/2<\alpha<3$ | $C$ |
| $\alpha=5/2$ | $C[1+\log\log(e+k)]$ |
| $2<\alpha<5/2$ | $C[\log(e+k)]^{5/2-\alpha}$ |

第 6 节将它加强成三个结论。任意固定 $b>1$ 时，$\sum_i|q_i'(t)|^b$ 有与链长、时刻均无关的上界。总变化率可以用归一化变化率的熵控制。单站点初态在起点前方所有切面上的总变化率还能把上表中的 $k$ 换为 $|t|$。当时间和传播距离成正比时，最后一条仍留有对数损失。

第 7 节允许非对易背景上出现空间分散的稠密强耦合区。若对每个大距离都有正比例中段切面避开指定长度以下的附加强键，则该模型在整个 $2<\alpha<3$ 区间满足严格线性传播时间窗。精确假设见定理 6。

第 8 节把扩展初态的反例推进到本题采用的 Gibbs 投影、平滑阈值以及路径中段。它说明算子有界、热矩有界与谱型相同不足以推出统一的有符号变化率上界。反例初态跨越许多位置，原题要求从一个站点开始。对同一批对易模型，真正的单站点探针具有统一速度上界。

第 9 节给出原题若被违反时必须出现的时空分布。它能排除仅靠少数切面瞬时加速的情形。剩余难点是排除真实轨道在大量切面上长期同时产生微小正向变化，或证明这种效应总能相互抵消。

## 核验和复现

此处的实验仍使用 v7 数据。脚本核对仓库当前共享的 349 条 Lean 定理。[历史版本的 278 条记录](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/da45f3e4019b2140f03398540a9ba25b0efdbc47/formal/records/lean.txt)保留在原提交中。

- Lean 4.35.0 与 Mathlib v4.35.0 已编译检查 278 条定理，较公开的 257 条增加 21 条。具体范围见 [ProofGuide.md](ProofGuide.md)。
- Python 数值检查依赖 NumPy 和 SciPy。运行 `python -I -B reproduce.py` 会核对摘要、公理清单并重做小链实验。只检查摘要与清单可加 `--skip-numeric`。使用 `--tex` 可在临时目录重建研究稿，需有 pdflatex。
- 在获授权的环境中使用 `python -I -B reproduce.py --challenge PATH/Challenge.lean` 可生成本地合并文件并比对记录中的摘要。额外加 `--lean` 可使用匹配的 Lean 与 LEAN_PATH 重新编译。公开仓库不含受限题面、带题面定义的合并文件或服务器配置。
- 旧稿 [v4](../../submission/thermal-cuts-v4.pdf) 与 [v5](../../submission/thermal-front-v5.pdf) 位于 submission 目录，供核对引用的引理和模型。当前稿的热态尾界依赖 v4 的纸面结果，仍需独立同行审阅。

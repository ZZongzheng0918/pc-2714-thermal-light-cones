# PC-2714 · 有限温度下的 Gibbs 输运与单站点传播

2026 年 12 月 21 日　[原提交 #935](https://github.com/OpenRSI-Foundation/physics-commons/issues/935)　[早期版本 192 条定理](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/tree/86c6eaf0c7026fb0b563f2df49ac67cc31b68a1c/formal)　[英文证明说明](ProofNotes.md)　[Lean 核验记录](records/lean.txt)

Zongzheng Zhang，Tsinghua University。由 OpenAI Codex 协助推导、形式化和检验。

**本次公开的补充材料共 1182 条辅助定理，较第 43 稿新增 17 条。** 已消除原先一般长程模型中关于 Gibbs 输运存在性的假设。一般非对易模型的线性时间窗仍有待证明。本版作为部分解的补充材料公开，原题的完整解检查器尚未通过。

第 44 稿增加了[磁化截断、双时返回和稀有事件计数](src/Return44.lean.inc)的辅助定理，见[中文导读](../research/v44/ProofGuide.md)。分析论证仍需独立审阅。

第 43 稿增加了[热权重分解、方差和磁化谱估计](src/Overlap43.lean.inc)的辅助定理，见[中文导读](../research/v43/ProofGuide.md)。分析论证仍需独立审阅。

第 42 稿增加了[有符号平方和、频窗质量和嵌套交换子](src/Resonance42.lean.inc)的辅助定理，见[中文导读](../research/v42/ProofGuide.md)。分析论证仍需独立审阅。

第 41 稿增加了[空间分解、平方和及交叉电流阈值](src/Receiver41.lean.inc)的辅助定理，见[中文导读](../research/v41/ProofGuide.md)。分析论证仍需独立审阅。

第 40 稿增加了[投影误差、变分选择和平移估计](src/Drift40.lean.inc)的辅助定理，见[中文导读](../research/v40/ProofGuide.md)。分析论证仍需独立审阅。

第 39 稿增加了[预解算子配对、简并子空间与归一化估计](src/Packet39.lean.inc)的辅助定理，见[中文导读](../research/v39/ProofGuide.md)。谱局域和热估计仍需数学审阅。

第 38 稿增加了[分段线性权重、尺度加倍、配对和位移恒等式](src/Current38.lean.inc)的辅助定理，见[中文导读](../research/v38/ProofGuide.md)。算子估计仍需数学审阅。

第 37 稿增加了[分支质量、二阶代价、反向误差和深度下界](src/Selection37.lean.inc)的辅助定理，见[中文导读](../research/v37/ProofGuide.md)。算子估计仍需数学审阅。

第 36 稿增加了[误差吸收、延迟层参数和任意正目标指数选取](src/Cascade36.lean.inc)的辅助定理，见[中文导读](../research/v36/ProofGuide.md)。解析证明仍需独立审阅，临界端点的固定线性时间窗仍未解决。

第 35 稿增加了[移动切面、交换共轭和递推不动点](src/Buffer35.lean.inc)的辅助定理，见[中文导读](../research/v35/ProofGuide.md)。解析证明仍需独立审阅，低概率分支上的长时积分估计仍未解决。

第 34 稿增加了[局部平均、递推不动点和双副本交换](src/Swap34.lean.inc)的辅助定理，见[中文导读](../research/v34/ProofGuide.md)。解析证明仍需独立审阅，长时间近端响应仍未解决。

第 33 稿增加了[窗口求和、分支选择与指数约束](src/Windows33.lean.inc)的辅助定理，见[中文导读](../research/v33/ProofGuide.md)。解析证明仍需独立数学审阅，长时间路径的近端窗口尚未解决。

第 32 稿增加了[正交分支、相干项和半径递推](src/Sender32.lean.inc)的辅助定理，见[中文导读](../research/v32/ProofGuide.md)。完整解析归纳仍需独立审阅，常速的磁化充分条件尚未得到验证。

第 31 稿增加了[方差吸收、共同路径预算和幂次条件](src/Delay31.lean.inc)的辅助定理，见[中文导读](../research/v31/ProofGuide.md)。延迟筛选的矩阵估计和物理归纳仍需独立审阅。

第 30 稿增加了[联合方向、磁化截断、窗口积分和递推](src/Clip30.lean.inc)的辅助定理，见[中文导读](../research/v30/ProofGuide.md)。Gibbs 输入上的多尺度定位与物理传播归纳仍需独立数学审阅。

第 29 稿增加了[窗口求和、外推、收缩与物理指数](src/Filter29.lean.inc)的辅助结论，见[中文导读](../research/v29/ProofGuide.md)。完整的滤波算子估计和物理传播归纳仍需独立数学审阅。

第 28 稿增加了[相位、分块磁化、漂移与指数平衡](src/Flow28.lean.inc)的辅助不等式，见[中文导读](../research/v28/ProofGuide.md)。算子论、能窗选择与物理传播的递推没有纳入本次形式化。

第 27 稿增加了[计数、熵代价、距离求和与扰动上界](src/Shell27.lean.inc)的辅助推论，见[中文导读](../research/v27/ProofGuide.md)。其中 packed_charge 在给定行列估计后控制总代价。选出不相交区间的构造以及量子算子论证尚未形式化。

第 26 稿增加了[有符号积分、谱阈值、干涉与例外占据概率](src/Work26.lean.inc)的辅助推论，见[中文导读](../research/v26/ProofGuide.md)。其中 central_loss 验证了正交分解和收缩性下的干涉估计，整篇解析证明仍未形式化。

第 25 稿增加了[漂移、计数、测量与振幅转移](src/Detection25.lean.inc)的辅助推论，见[中文导读](../research/v25/ProofGuide.md)。固定宽度能窗和四个演化算子的分析结论仍依赖论文证明。

第 24 稿增加了[条件谱窗与有符号电流估计](src/History24.lean.inc)所需的辅助推论，见[中文导读](../research/v24/ProofGuide.md)。

第 23 稿补充[返回通道和退移切面](src/Return23.lean.inc)及[能流、热权重和端点消去](src/Echo23.lean.inc)的辅助证明，见[中文导读](../research/v23/ProofGuide.md)。

第 22 稿增加了[热权重、双链交换、区间放大与能隙的辅助证明](src/Detector22.lean.inc)，详见[中文导读](../research/v22/ProofGuide.md)。

第 21 稿增加了[联合能量估计](src/Energy21.lean.inc)和[严格能量位移与谱边缘排除](src/Ladder21.lean.inc)的辅助证明，见[审阅说明](../research/v21/ProofGuide.md)。

第 20 稿核验了[有序字](src/Ordered20.lean.inc)、[奇偶分解与标量估计](src/Parity20.lean.inc)。主要算子论证尚待独立审阅，见[证明说明](../research/v20/ProofGuide.md)。

第 19 稿核验了[局部投影](src/Slab.lean.inc)与[两端约化](src/Reservoir.lean.inc)中的标量和有限求和步骤。主体算子论证仍需人工审阅，见[证明说明](../research/v19/ProofGuide.md)。

第 18 稿核验了[区间磁化](src/CellMass.lean.inc)和[支撑计数](src/BandWidth.lean.inc)中的辅助步骤。解析定理及其依赖见[证明说明](../research/v18/ProofGuide.md)。

第 17 稿核验了[分支损失与空间加权](src/Excursion.lean.inc)和[指数条件](src/Ramp.lean.inc)中的辅助步骤。解析定理及其依赖见[证明说明](../research/v17/ProofGuide.md)。

第 16 稿核验了[熵估计](src/Entropy.lean.inc)、[切面间距](src/Corridor.lean.inc)、[共振](src/Resonance.lean.inc)和[递推](src/Protected.lean.inc)中的辅助步骤。解析定理及其依赖见[证明说明](../research/v16/ProofGuide.md)。

第 15 稿核验了[有序误差合成](src/Order.lean.inc)、[移动参考系和指数计算](src/Velocity.lean.inc)等辅助步骤。解析定理及其依赖见[证明说明](../research/v15/ProofGuide.md)。

第 14 稿核验了[指数递推与时长平衡](src/Scale.lean.inc)、[奇偶配对和误差合并](src/Pairing.lean.inc)等辅助步骤。解析定理及其依赖见[证明说明](../research/v14/ProofGuide.md)。

第 13 稿核验了[矩形差分](src/Gates.lean.inc)、[激活恒等式](src/Corner.lean.inc)与[正交交换及退出平衡](src/Relay.lean.inc)等辅助步骤。解析定理及其依赖见[证明说明](../research/v13/ProofGuide.md)。

第 12 稿核验了[余项与加权方差](src/Remainder.lean.inc)及[区间与开关估计](src/Switches.lean.inc)。见[核验说明](../research/v12/ProofGuide.md)。

第 11 稿核验了[热平衡抵消](src/Tangent.lean.inc)、[正交翻转求和](src/Channels.lean.inc)和[有限去相位估计](src/Dephase.lean.inc)。见[核验说明](../research/v11/ProofGuide.md)。

第 10 稿核验了[谱窗总变差](src/Nodes.lean.inc)、[平移求和](src/Band.lean.inc)和[相位判据](src/Phase.lean.inc)。见[核验说明](../research/v10/ProofGuide.md)。

第 9 稿核验了[累计系数](src/Tails.lean.inc)、[平方和界](src/TailBound.lean.inc)、[滤波估计](src/Detrend.lean.inc)与[单侧覆盖](src/Cover.lean.inc)。见[第 9 稿的核验范围](../research/v9/ProofGuide.md)。

第 8 稿核验了[有符号净变化](src/Net.lean.inc)、[频率配对](src/Balance.lean.inc)及[离散外推](src/Cosine.lean.inc)。见[第 8 稿的核验范围](../research/v8/ProofGuide.md)。

上一版新增 [单站点速度界](src/Orbit.lean.inc)、[切面窗口估计](src/Window.lean.inc) 和 [带条件的递归求和](src/FluxTree.lean.inc)。具体核验范围见 [研究稿 7 的说明](../research/v7/ProofGuide.md)。

## 主结果

设 $H$ 为自旋链的哈密顿量，删去跨越切面的相互作用后得到 $D$，令 $K=H-D$。沿 $D+uK$ 从 $u=0$ 演化到 $1$。证明给出了同一个可积实值时间核，适用于所有链长、局域维数和切面。对任意 $\beta>0$，有

$$
\widehat f_\beta(x)=-\frac{\tanh(\beta x/4)}{x},\qquad
\widehat f_\beta(0)=-\frac{\beta}{4},\qquad
\|f_\beta\|_1=\frac{\beta}{4}.
$$

第一式适用 $x\ne0$。在零能隙处单独验证了连续延拓。正、逆向输运满足 $S'=GS$、$T'=-TG$、$S(0)=T(0)=I$。以 $\Omega$ 表示归一化 Gibbs 密度矩阵的正平方根，有 $\Omega_H=zS(1)\Omega_D S(1)^*$，其中 $z\ne0$。在直切面上，正逆算子的范数上界与系统体积无关。

| 结论 | Lean 入口 | 适用范围 |
|---|---|---|
| 可积性、傅里叶恒等式及精确范数 | [bath_filter](src/Kernel.lean.inc)、[bath_mass](src/Gibbs.lean.inc) | 所有 $\beta>0$ |
| 非交换矩阵指数的方向导数 | [exp_line](src/Duhamel.lean.inc)、[bridge_response](src/HeatEntries.lean.inc) | 包含简并能级 |
| 构造正逆输运并恢复 Gibbs 态 | [affine_exists](src/Transport.lean.inc)、[common_flow](src/Gibbs.lean.inc) | 所有允许的切面 |
| 正逆范数一致有界，切面子空间确定 | [flow_budget、exact_segment](src/Gibbs.lean.inc) | $\alpha>2$ 的直切面 |
| 任意 $s>1$ 的短时传播估计足以推出线性窗口 | [upper_of_step](src/Step.lean.inc)、[upper_of_average](src/TimeAverage.lean.inc) | 有条件，要求对整个子空间成立 |
| 只检验真实单站点轨迹的充分条件 | [upper_of_drift](src/Drift.lean.inc)、[upper_of_current](src/Current.lean.inc) | 有条件，不要求子空间中每个向量都满足传播估计 |

## 剩余问题

前一条路线要控制整个切面子空间上的短时传播。把指数写成自由参数后，证明在形式上适用于所有 $\alpha>2$。但当 $2<\alpha\le5/2$ 时，原稿三块 Ising 模型中的极化矩阵单位在自然的键分解下会阻止 $s>1$。即便改为时间平均，该障碍仍存在。这个极化输入作用于许多站点，无法作为原题的反例。

新的路线跟踪真实单站点探针 $A_x$ 在热态上的演化向量。对每个中间切面，测量它在该切面子空间之外的范数。选定阈值 $\delta>0$ 后，低于 $\delta$ 的切面贡献为零，高于 $2\delta$ 的切面贡献固定为 $\delta$，中间用光滑函数连接。若这些贡献之和在每单位时间内的净增长存在与链长无关的上界，就能得到所需线性窗口。瞬时变化率也有精确的内积求和公式。**尚未证明一般非对易长程模型有这个统一上界。** [证明说明第 6 节](ProofNotes.md)给出了对易模型的解析检验，这部分没有单独形式化。

一般模型目前无附加条件的 Lean 结论仍是 [power_window](src/Power.lean.inc) 给出的 $|t|\le c r^{(\alpha-\gamma)/(\alpha-\gamma+2)}$，其中 $2<\gamma<\alpha$。此前的解析稿给出了更强的结果。解析稿、辅助定理通过 Lean 和原题通过官方检查器是三种不同的证据。

## 复现

使用 Lean 4.35.0 和 Mathlib v4.35.0，需要具备原题包访问权。授权题包及含题面定义的合并文件均未收入仓库。脚本先核对题包 SHA-256，再取出原始定义、合并源码并逐条打印公理依赖。生成的文件位于本地 tmp/ShellMotion.lean，请只在授权环境内使用。

```sh
python -I -B assemble.py /path/to/Challenge.lean --record
lake env python -I -B assemble.py /path/to/Challenge.lean --check
python -I -B examples.py
python -I -B transport_checks.py
```

- `--record` 比对源文件摘要、定理名和已有核验记录。只有 `--check` 会重新运行 Lean。若在 Lake 工程之外，请先设置 LEAN_PATH 或从对应工程调用脚本的绝对路径。
- [数值对照](records/transport.txt)和[原有算例](records/examples.txt)只需 NumPy。非对易双自旋、零能隙、正反号以及极化输入和物理输入均有独立测试。另用九站点非对易链的两个中间切面，核对正负时间下的瞬时变化率。
- [校验清单](SHA256SUMS)覆盖本目录中的分发文件。公理依赖限定为 propext、Classical.choice、Quot.sound。带前提的定理通过核验仅表示从这些前提到结论的推理成立。

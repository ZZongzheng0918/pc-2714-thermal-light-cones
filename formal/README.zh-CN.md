# PC-2714 · 一般长程模型的传播界与热态探针

2026 年 12 月 14 日　[已提交的部分解 #935](https://github.com/OpenRSI-Foundation/physics-commons/issues/935)　[数学说明](ProofNotes.md)　[Lean 核验记录](records/lean.txt)

Zongzheng Zhang（Tsinghua University）撰写，OpenAI Codex 辅助研究及形式化。新增 96 条定理，连同上版 96 条共 192 条。**一般模型的线性光锥仍然开放。** 本补充证明未送交完整解检查器。

## 目前可以证明什么

令 $r$ 为不同探针的间距，$C_β(t)$ 为题目定义的热态 Frobenius 对易子范数。原题要求对任意允许的系统，在 $|t|≤cr$ 时保证 $C_β(t)≤ε$，其中 $c>0$ 与链长无关。

| 范围 | 得到的时间窗或结论 | Lean 入口 |
|---|---|---|
| 全部幂律模型，任意 $2<γ<α$ | $\lvert t\rvert≤c r^{(α-γ)/(α-γ+2)}$，无附加模型条件 | [power_window](src/Power.lean.inc) |
| 同上，可自由选缓冲区数量和宽度 | 显式有限距离、有限时间上界 | [thermal_mesh](src/Mesh.lean.inc) |
| 任意有限维厄米演化 | 高斯滤波探针穿过 Gibbs 权重的精确恒等式 | [smear_pass](src/Gaussian.lean.inc) |
| 全部幂律模型，$α>2$ | 跨区键在任意固定可积时间核下的远端对易误差一致趋于零 | [averaged_locality](src/Average.lean.inc) |
| 一般模型，$α>5/2$ | 若满足下文的两个前提，则有原题的线性窗口 | [upper_of_affine](src/Affine.lean.inc) |

第一行可以让时间指数从下方任意接近 $(α-2)/α$，不能直接取极限。例如在 $α=2.75$ 取 $γ=2.25$ 时，证明给出的是 $r^{1/5}$ 的时间窗。将探针距离扩大 32 倍，保证的时间窗扩大 2 倍。线性目标则要求在同样的距离变化下扩大 32 倍。这里说的是证明能够保证的时间范围，实际传播速度可能更慢。

上一版的[对易长程链](src/Commuting.lean.inc)、[最近邻链](src/Nearest.lean.inc)和[单中心长程链](src/Hub.lean.inc)仍保有各自的完整线性窗口证明。

## 一般模型的线性证明还缺什么

[AffineInput](src/Affine.lean.inc) 将未解决的内容写入定理前提。可直接从该文件回查下面两项。

1. **构造热态变换。** 为断开的两段逐步加回跨区项，找出与系统大小无关的可积核并构造 [AffineFlow](src/FlowBounds.lean.inc) 中的两条矩阵微分方程解。还要证明末端正向解把断开系统的 Gibbs 向量变换为原系统的 Gibbs 向量，允许一个非零的比例因子。
2. **证明单位时间跨区传播界。** 需要在同一族变换产生的子空间上证明 [UnitStep](src/Reduction.lean.inc)。对于整数切面 $i≤j$ 和 $|t|≤1$，其上界为 $C(1+j-i)^{3/2-α}$，$C$ 必须与体积和探针位置无关。

从上述方程和 Gibbs 恒等式到正逆变换的范数控制、归一化比例界与两端探针误差的推导已经过 Lean 检查。读出算符在指定输出子空间上严格为零。证明仍需控制滤波探针与原始探针的差异。该差异可以用预先指定的容差控制。对于 $2<α≤5/2$，现有长时间递推要求的幂次大于 1，原方案还需新的传播论证。

## 复现与核对

使用 Lean 4.35.0 和匹配的 Mathlib v4.35.0。需要有权访问 PC-2714 的原始 `Challenge.lean`。题包未包含在这个压缩文件中。脚本先比对原始题包的 SHA-256，读取原始定义并去掉待证明的占位声明，然后合并所有源文件。生成的 `tmp/FilterAudit.lean` 含有受限定义，请保留在授权环境内。

```sh
python -I -B assemble.py /path/to/Challenge.lean --record
lake env python -I -B assemble.py /path/to/Challenge.lean --check
python -I -B examples.py
```

- `--record` 比对合并文件摘要、定理名和以往记录。它不会启动 Lean。
- `--check` 实际运行 Lean。请在已配置 Mathlib 的 Lake 工程内调用脚本的绝对路径，或设置好 `LEAN_PATH` 后直接执行 Python 命令。
- [数值测试](examples.py) 需要 NumPy。[运行记录](records/examples.txt) 包含五站点算例及高斯核反号对照。数值例子只核对恒等式，不构成一致性证明。
- [SHA256SUMS](SHA256SUMS) 覆盖可分发文件。公理清单限于 `propext`、`Classical.choice` 和 `Quot.sound`。数学前提请以每条定理的声明为准。

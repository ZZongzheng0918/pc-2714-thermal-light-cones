# PC-2714 · 单站点热演化的有符号变化率

Zongzheng Zhang · Tsinghua University · 2026-12-18

[研究稿 8](output/pdf/signed-thermal-current-v8.pdf) · [核验范围](ProofGuide.md) · [306 条 Lean 记录](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/c95681904014abdaac67898bfc134d4d321d9efd/formal/records/lean.txt) · [数值诊断](records/signed.txt) · [GitHub 已发布的 v7](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/tree/da45f3e4019b2140f03398540a9ba25b0efdbc47)

公开补充研究，仍为部分解。OpenAI Codex 协助推导、形式化、数值检验和写作。已发布的 v7 是此前收录成果的补充。本次更新未申报完整解。

## 核心进展

取 $r$ 为探针距离，$m=\lfloor r/4\rfloor$，$I=\{m,\ldots,2m-1\}$。$q_i(t)$ 是真实单站点初态在 Gibbs 切面 $i$ 外的概率。对阈值函数 $f$，目标之一是控制 $\sum_{i\in I} f'(q_i)\dot q_i$。

1. **保留符号。** 第 2 节证明，用空间上单调的上包络替代阈值权重中的概率，只产生与链长无关的误差。阈值变化率由连续区间上的净变化率控制。证明使用 v4 和 v7 的解析估计。
2. **容许一次性误差。** 在真实单站点轨道上，对每个 $\eta>0$，若中段切面概率总和从零时刻到 $t$ 的增长至多为 $m\eta+C_\eta(1+|t|)$，即可得到严格线性时间窗。该蕴含关系已在 Lean 中核验。它保留切面之间以及时间上的正负抵消。
3. **定位剩余困难。** 第 4 节式 (6) 把可能违反原猜想的传播限定到一段狭窄的能量差之差。式 (7) 给出可以从频率系数计算的充分条件。尚未证明它对全部允许的模型成立。
4. **允许稠密频谱的特例。** 第 5 节的判据只限制低频累计系数的变号次数，允许密集、简并和接近简并的能级。该条件下，足够远的中段切面在 $|t|\le r+1$ 内不会进入阈值区，因而阈值电流为零。第 6 节说明连最近邻完美传输模型也可能不满足这个较强的条件，其正常的线性传播符合原猜想。

## 复现

本页保留第 8 稿的实验。复现脚本现核对仓库共享的 332 条 Lean 定理。

运行 `python -I -B reproduce.py`，需要 NumPy 与 SciPy。加 `--skip-numeric` 可只核对摘要和公理清单。加 `--tex` 可在临时目录重建 PDF。已有授权题包时，使用 `--challenge PATH/Challenge.lean` 可核对本地生成文件的 SHA-256，在匹配 Lean 4.35.0 与 Mathlib v4.35.0 的环境中加 `--lean` 可重新编译。仓库不含受限题面、完整拼接输入、连接配置或用户消息。

[研究稿 4](../../submission/thermal-cuts-v4.pdf)、[研究稿 5](../../submission/thermal-front-v5.pdf) 与 [研究稿 7](../v7/output/pdf/thermal-current-v7.pdf) 可供核对。以上研究结论仍需独立评审。

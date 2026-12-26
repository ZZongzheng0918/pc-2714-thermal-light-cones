# PC-2714 · Research note 86

[Signed thermal currents and the spatial preparation of a single spin](output/pdf/velocity-v86.pdf)

Zongzheng Zhang · Tsinghua University · 27 December 2026

**Status — partial research result.** The uniform endpoint speed and the requested full solution remain open. This note studies the saturated, positive power-5/2 transverse Ising chain at sufficiently high fixed temperature. The general bounds of [note 64](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/tree/6ecacd6e6f9875e0fa43834c0825840faf0c7e4d/research/v64) are unchanged.

## Main results

* For the real marginal prefix projections the maximum net signed displacement among bounded analytic odd involutions has order square root of log log volume, for a fixed short interval and 0 < h < J₀ along a sequence of volumes. All cuts and shell widths are included. The lower bound uses nonlocal preparations. The analytic radius for bounded displacement near a Pauli scales as the inverse fourth root of log log volume.
* Earlier prefix inputs and weak fields give a summable current after the split in Theorem 6. This separates the part requiring a pre-existing tail. It does not bound that tail at arbitrarily long times.
* For the transported measurement tree of [note 85](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/tree/078e0b1465dfb1ed368ce9370988c560f103f16b/research/v85), the conditional pressure common to the time refinements is tested on the same final amplitude. For the exact initial spin Theorem 9 removes an early and a late interval, uniformly over a macroscopic family of spatial cuts.
* Theorem 10 and equations (30)–(31) restrict a possible fast sequence to a signed sum over matched slow frequencies in the compressed frame. The remaining estimate would have to use the dependence between the physical source and the receiver means.

## Reproduction

Use Python with NumPy. Run `python -I -B reproduce.py` after extraction. It checks the file manifest, audited Lean log and six numerical studies, including a summary computed from their recorded data. Add `--lean` for fresh compilation in a Lean 4.35.0 environment with the corresponding Mathlib on the search path. Add `--tex` for a local pdfLaTeX rebuild, or run Tectonic on [the source](src/main.tex). The distributed PDF was built with Tectonic. A clean Lean compilation covers 17 auxiliary statements only.

The 100 rows in [iteration-summary.csv](iteration-summary.csv) index parameter settings within each study. Matching indices across studies identify separate runs with different inputs. Three studies use 100 adaptive updates per setting. Two use 100 quadrature nodes and one uses 100 Fourier windows. These are finite checks. No numerical sample is counted as a proof of a volume-independent bound.

See [the proof guide in Chinese](ProofGuide.md), [audit and limitations](Audit.md), and [the Lean source](formal/Pair86.lean). The public repository's existing license terms apply to this supplement.

# Conditional entropy along a moving cut

Zongzheng Zhang · Tsinghua University · 20 December 2026

[Paper](output/pdf/moving-cuts-v24.pdf) · [中文证明导读](ProofGuide.md) · [TeX](src/main.tex) · [Preceding note](../v23/output/pdf/return-channels-v23.pdf) · [Discussion](https://github.com/OpenRSI-Foundation/physics-commons/issues/935)

**Partial result for PC-2714.** The endpoint is still open. This is a research supplement for the saturated transverse-field chain with positive couplings and exponent 5/2. The official problem also covers general interactions and other exponents.

## What changed

- Sections 3–8 replace an initial sender budget by signed entropy increments. The second construction conditions the actual unweighted matrix in each interval. It accounts for interference across the windows. These are mathematical components of the path. No intermediate measurement is inserted into its dynamics.
- Sections 9–11 give a finite active interval with arbitrary passive memory, a realigned matrix optimization and a four-unitary test. None of the small optimizations establishes a bound at growing size.
- Sections 12–19 make a hypothetical failure increasingly restrictive. One mixed state in a narrow interval of the **coupled** energy must carry a common signed current across many cuts and times. A positive current J and the conditional free energy per strip site d obey c J² ≤ d ≤ 2 J/v. A bound linear in d, with the coefficient independent of the large speed v and the specified small additive error, would suffice.
- Section 20 uses signed two-point sums to shorten the spatial test to a distance of order g² in the cut average. The full right marginal remains in the logarithm.
- Sections 21–25 separate the current of energy-bin probabilities from the entropy change within the bins. A strictly positive lower bound on energy variance, a Fourier estimate and a conditional bound on the signed energy flux make the first term an arbitrarily small fraction on selected witnesses. Bins have width proportional to the square root of receiver length. Constants are fixed before sending the scale to infinity. Smaller bins and arbitrary input states are outside this exclusion.
- The remaining obstruction is the signed current within energy bins, including correlations with the passive register. An independent sufficient test is the one-sided uncentered magnetic sum of Section 1. The current test concerns a necessary condition for failure of a sufficient criterion. It does not exhibit a violating physical signal.

## Reproduction

Use Python 3.12 with NumPy and SciPy. Run from this directory with assertions enabled.

~~~sh
python -I -B reproduce.py
python -I -B reproduce.py --tex
~~~

The first command verifies SHA-256 entries, audits all 700 names and recorded axiom dependencies, checks all archived rows and reruns selected small examples. The second also requires pdflatex. It compiles twice in tmp/rebuild. The PDF is supplied so TeX is optional.

With an authorized copy of the registered task, use the following commands. Recompiling requires Lean 4.35.0 and Mathlib v4.35.0 on LEAN_PATH.

~~~sh
python -I -B reproduce.py --challenge /path/to/Challenge.lean
python -I -B reproduce.py --challenge /path/to/Challenge.lean --lean
~~~

The 30 additions in History24.lean.inc cover finite signed sums, interference, path bookkeeping, order bounds, a variance implication, population and internal costs, and the constant estimates for the two speeds. Several have explicit mathematical hypotheses. The transcript comes from a local Windows build. The official target has no completed Lean proof. Its checker does not verify the research papers.

For an optional stress check, run 'python -I -B checks/extremes.py'. It selects four rejected 11-spin cases by the largest M2, largest marginal entropy Dc, largest absolute Jc and smallest branch probability. It repeats the transport with order 12 and two segments, checks both orientations where applicable and evaluates the final entropy derivative by two centered differences. These post hoc tests are separate from the ten rows in fine.csv.

### Recomputing the tables

~~~sh
python -I -B checks/rebuild.py
~~~

This optional command regenerates all eleven tables under a new tmp/fresh directory and audits them. It refuses to overwrite a previous run. Allow many hours on a CPU, including dense complex matrices of dimension 2,048. The archived calculations used multiple independent index ranges for the main history table. The regeneration script runs the same ranges serially. BLAS, rounding and local optimizers may change low-order digits or optimizer trajectories. The paper's decimal checks refer to the archived run. No certified interval arithmetic or extrapolation to infinite size is claimed.

| Table in [records](records) | Rows | Meaning |
|---|---:|---|
| path.csv | 39,200 | History grid, five inputs and two adjoints, eight times, seven stages. Da, Db, Dc use the interacting Gibbs marginal at cuts 3, 4, 5. Ja, Jb, Jc are stationary-cut derivatives. Isolated uses the separate right Hamiltonian at cut 5. M2, D1 and D01 are squared magnetic or directed responses at that cut. Mass is the squared amplitude before normalization. |
| fine.csv | 10 | Higher collocation order, smaller time differences and ±5% perturbations. |
| slice.csv | 8,100 | Single tilted input and final output, isolated references, five real weights. The signed difference between weighted gain and ordinary tilted gain is err. |
| window.csv | 400 | Six to eight spins, width four, all offsets. Same and all are rounded first moments. Gain uses unrounded logarithms. Includes separate pure tests. |
| program.csv | 100 | Realigned matrix upper and lower values from finite trial factors. |
| bridge.csv | 100 | The corresponding hybrid tests at three temperatures. |
| band.csv | 300 | Eight-vector subspace search. Minimum is over three cuts and five observation times. |
| smooth.csv | 900 | Three Laplace rates for each search, order and tangent remainder checks. |
| tails.csv | 300 | Nonorthogonal flags and two passive references. Positive and negative tail thresholds equal half the positive mean deviation in these finite tests. |
| pop.csv | 1,200 | Four partitions per flagged state. The three distance tests keep equal numbers of sites at each side. Pop and internal are signed terms. |
| heat.csv | 100 | Canonical variance per site and a lower bound obtained from a filtered commutator. Includes tilted-bin mass tests. |

The 100 parameter triples for the main simulations vary size, field and inverse temperature. The window and matrix programs use their own smaller designs. Rows and parameter triples are dependent diagnostics. They supply no statistical guarantee.

## Attribution

OpenAI Codex assisted with mathematical development, writing, code and verification. The work is shared for independent review under the terms of the original submission.

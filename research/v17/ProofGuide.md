# Proof guide for research note 17

[Paper](output/pdf/signed-bands-v17.pdf) · [Source](src/main.tex) · [Numerical output](records/bands.txt) · [Lean audit](../../formal/records/lean.txt)

## Read the claims separately

1. Pages 3–6 treat the integral in Note 16, Eq. (25). Keep the gap between the top tested weight and the higher comparison weight positive. Interpolation gives a bound on the entropy derivative without assuming that the active row stays the same when the weight changes. The cost of a branch includes the log ratio of the incoming global moment to the surviving Hilbert norm. The estimate on page 6 replaces the latter by a comparison level at the cost of an indicator.
2. Pages 7–11 treat general incoming data subject to inherited spatial bounds. The time derivative acts on the isolated log moment. The globally monotone dual enters only in differences at grid points. In Eq. (13) summation by parts costs the maximum of the taper times a uniform comparison constant. The positive-part derivative is taken on each arc. Jumps are counted separately.
3. Theorem 2 uses Note 16, Lemma 6 with the current moment at the receiving cut as its normalization. Thus the sending cost depends on a spatial difference. Eq. (19) sums that difference against the taper. In Eq. (20) use the entropy factor for the boundary term in both channels. The unweighted receiver estimate in the second channel applies only to the other two terms.
4. Page 12 selects the smaller radius. This changes the test functional. Note 17, Eq. (25) is an open hypothesis for the supremum over continuations in the doubling argument. The price of all terms outside the square is proved separately. Pages 13–16 explain how such an estimate would imply a linear window using Note 15, Proposition 6 and Note 16, Section 11.
5. Pages 17–18 prove a linear window for the family in Eq. (29). At any separation, a rectangle of comparable span meets only a bounded number of eligible centres. Subdivision recovers the ordinary power kernel with constant multipliers. The sparse grid estimate relies on a uniform reduction of the local square on that grid. This property fails for the fully saturated chain.

## Checks and limits

The Lean files [Excursion](../../formal/src/Excursion.lean.inc) and [Ramp](../../formal/src/Ramp.lean.inc) add 25 results. These cover scalar estimates, a finite weighted sum of drops, the two budget inequalities, the strict power inequalities and parameter selection. Matrix estimates, moving-window calculus and the complete induction remain analytical. See the dependency list on page 20 and the earlier papers in the earlier research directories.

The finite experiments in [bands.py](checks/bands.py) test the transport identity, a reversal, weighted sums of nonnegative drops and counting. The grid in the five-spin check moves continuously while its sampled cuts are integer-valued. The reversal is a sign diagnostic. Neither experiment resolves the missing inner-current estimate.

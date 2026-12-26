# Work log · PC-2714

The research developed in three stages. Archived snapshot numbers are kept so that the theorem and equation references remain stable. The PDFs in submission are byte-identical to the outputs of their respective snapshots.

- [Thermal transfers](research/v4/log.md) gives the history of the main result. [Original chronology](research/v4/trace/chronology.md) records early file times. [Main source](research/v4/src/main.tex).
- [High-temperature propagation](research/v5/log.md) develops the prefix projection and the condition later tested on a single-site orbit. [Source](research/v5/src/main.tex).
- [Disorder and rare transitions](research/v6/log.md) tests the proposed condition and derives a sufficient density of regular cuts. [Source](research/v6/src/main.tex).

In preparing this partial submission the three snapshot manifests were verified and their numerical diagnostics rerun. The checker was run separately on the three PDFs in submission. Its missing-file response is reproduced verbatim in [check_output.txt](check_output.txt). It gives no mathematical evaluation of any partial theorem. No claim of a formal solution, independent review, benchmark score or priority is made.

[Selected trajectory and scope](trace/README.md)

## Lean supplement, 14 December 2026

The [new formalization](formal/README.md) proves a polynomial window for general chains and a conditional linear-window reduction. The [technical summary](trace/lean.md) records the method and limitations. The [192-theorem audit](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/86c6eaf0c7026fb0b563f2df49ac67cc31b68a1c/formal/records/lean.txt) covers only the named declarations. The official checker reported valid=false on the original three PDFs. The submission directory is unchanged.

## Gibbs transport and the single-site criterion, 14 December 2026

The [second Lean supplement](formal/README.md) adds 65 named theorems. It constructs the Gibbs transport for all positive inverse temperatures and gives a [conditional reduction](formal/src/Drift.lean.inc) using only physical single-site trajectories. The [current formula](formal/src/Current.lean.inc) identifies the signed quantity to estimate. A uniform bound in general noncommuting chains remains unproved. The [257-theorem audit](formal/records/lean.txt) and [finite tests](formal/records/transport.txt) are separate from the official full-solution checker. No change was made to the submission directory.

## Instantaneous flow, 18 December 2026

[Note 7](research/v7/output/pdf/thermal-current-v7.pdf) treats derivatives of dressed cut probabilities. The [verification map](research/v7/ProofGuide.md) separates analytical estimates from the 21 new formal theorems. The [combined audit](formal/records/lean.txt) covers 278 theorems. The original three submission files and the full-task checker output are unchanged.

## Signed thermal currents, 18 December 2026

[Research note 8](research/v8/output/pdf/signed-thermal-current-v8.pdf) studies the signed rate on physical orbits. The [verification map](research/v8/ProofGuide.md) covers the 28 new Lean theorems. The uniform bound in Section 4, Eq. (7), is a sufficient condition still to be established in general. The new material is supplementary.

## Projected spectral windows, 18 December 2026

[Research note 9](research/v9/output/pdf/frequency-cancellation-v9.pdf) gives a two-sided comparison for the filtered cost, an early-time estimate and a one-sided alternative. The [proof guide](research/v9/ProofGuide.md) distinguishes the 26 new formal results from the analytical arguments and open hypotheses.

## Total variation and phase samples, 18 December 2026

[Research note 10](research/v10/output/pdf/projected-variation-v10.pdf) proves a uniform bound under a short-bond and spatial hypothesis and develops a separate one-sided test. The [proof guide](research/v10/ProofGuide.md) specifies the analytical and formal results.

## Dense Ising couplings, 18 December 2026

[Research note 11](research/v11/output/pdf/ising-phase-v11.pdf) treats phase samples, variation and the field derivative at zero. The [proof guide](research/v11/ProofGuide.md) specifies hypotheses and formal coverage. The finite nonzero uniform field problem remains open.

## Field response and sparse barriers, 18 December 2026

[Research note 12](research/v12/output/pdf/field-response-v12.pdf) gives a lower bound for the zero-field vector response and combines multiple conserved intervals in the propagation estimate. The [proof guide](research/v12/ProofGuide.md) summarizes the hypotheses and verification scope.

## Fixed thermal measurements and ordered transmission, 18 December 2026

[Research note 13](research/v13/output/pdf/ordered-transmission-v13.pdf) obtains a fixed-measurement integral and a positive comparison by orthogonal exchanges. [Verification scope](research/v13/ProofGuide.md) distinguishes the finite lemmas from the analytical arguments. The exit probability still needs a decay estimate.

## Thermal moments on subintervals, 18 December 2026

[Note 14](research/v14/output/pdf/suffix-moments-v14.pdf) applies a moving cut to reduce the logarithmic loss below exponent 5/2. The [proof guide](research/v14/ProofGuide.md) records the dependence on earlier estimates and the open range of phase indices.

## Optimal growth of thermal moments at a moving cut, 18 December 2026

[Note 15](research/v15/output/pdf/moving-cuts-v15.pdf) determines the velocity power for arbitrary inputs and gives improved physical windows through α = 5/2. The [proof guide](research/v15/ProofGuide.md) distinguishes the obstruction for correlated inputs from the open physical question.

## Entropy transfer and resonance on projected Gibbs paths, 19 December 2026

[Note 16](research/v16/output/pdf/projected-entropy-v16.pdf) shows that projected block inputs can resonate while physical probes obey a linear cone. The [proof guide](research/v16/ProofGuide.md) explains the positive-bond family and the unresolved signed estimate in the homogeneous case.

## Signed thermal currents and moving spatial averages, 19 December 2026

[Note 17](research/v17/output/pdf/signed-bands-v17.pdf) distinguishes a signed bound for physical paths from the remaining test for projected inputs. The [proof guide](research/v17/ProofGuide.md) describes the moving average and the spatially varying family.

## A magnetization test at exponent 5/2, 19 December 2026

[Note 18](research/v18/output/pdf/critical-magnetization-v18.pdf) gives a block test and two comparisons for projected paths. The [guide](research/v18/ProofGuide.md) distinguishes the Gibbs average from the outstanding worst-input probability estimate.

## A common exceptional subspace, 19 December 2026

[Note 19](research/v19/output/pdf/exceptional-subspace-v19.pdf) studies the outstanding worst-input estimate for the saturated Ising chain. The [guide](research/v19/ProofGuide.md) separates the uniform compression and finite-size reduction from the open estimate inside the rare subspace.

## Ordered spin flips and energy windows, 19 December 2026

[Note 20](research/v20/output/pdf/ordered-spin-flips-v20.pdf) bounds the stopped histories for the saturated chain. The [guide](research/v20/ProofGuide.md) distinguishes the energy localization, the sufficient moving-moment test and the remaining uniform bound.

## Energy exchange and directed transitions, 19 December 2026

[Note 21](research/v21/output/pdf/energy-exchange-v21.pdf) studies the coupled motion of narrow-window inputs, separated magnetic frequencies and simultaneous exterior tests. The [review guide](research/v21/ProofGuide.md) distinguishes the new necessary conditions from the outstanding population estimate.

## Magnetic order and thermal weights, 19 December 2026

[Note 22](research/v22/output/pdf/energy-detectors-v22.pdf) gives an optimal energy-lowering test and bounds mixed ordered products. The [guide](research/v22/ProofGuide.md) explains why exact stationarity allows a large low-frequency response, how it persists on the sender for a growing time and which decay is missing for the distant receiver.

## Sender energy and thermal return, 19 December 2026

[Note 23](research/v23/output/pdf/return-channels-v23.pdf) studies the unresolved return test of note 22. The [guide](research/v23/ProofGuide.md) separates a near-top input theorem from a thermal energy-transfer estimate and explains why survival alone does not control a local input budget. The [checks](research/v23/checks) include direct tests of pinching, the tilted rotation and the terminal marginal. The registered problem remains open.

## Conditional entropy and the energy distribution, 20 December 2026

[Note 24](research/v24/output/pdf/moving-cuts-v24.pdf) starts from Eq. (79) of note 23. We tested signed window overlaps and kept their interference. A conditional history estimate leads to the sustained current test. The equilibrium heat bound, a remote measurement and a slower internal cut isolate the current inside energy bins. [Finite checks](research/v24/records) include projected paths, passive degrees of freedom and grouped energy measurements. The [guide](research/v24/ProofGuide.md) lists assumptions and the remaining linear estimate. This is a partial update.

## Fixed energy windows and rare measurements, 20 December 2026

[Note 25](research/v25/output/pdf/energy-windows-v25.pdf) uses a doubly stochastic walk for spectral counting and testing curves for conditional entropy. We then derived a short-time estimate and filtered a second state to restore a narrow energy interval. The [finite checks](research/v25/records) include the signed propagation difference and its two energy changes. The [guide](research/v25/ProofGuide.md) identifies two unresolved estimates for the fully coupled chain. This is a partial result.

## Signed energy currents and upward transfers, 20 December 2026

[Note 26](research/v26/output/pdf/signed-work-v26.pdf) keeps the sign of the current difference and integrates over energy thresholds. Restoring the nonpositive loss in the central interval improved the required occupation from quadratic to linear in the current. We localized the sender observable by truncating the four propagators before comparing their generators. The [pressure test](research/v26/ProofGuide.md) retains the signed sum over positions. [Four sets of finite checks](research/v26/records) include checks of the variational identity on eight spins. The pressure and tensor bounds remain open.

## Fixed perturbations and spectral windows, 20 December 2026

[Note 27](research/v27/output/pdf/pressure-shell-v27.pdf) uses a joint energy and momentum subspace for the exponential test, with a narrower sufficient window for a possible magnetic obstruction under the tensor hypothesis. Choosing disjoint intervals in increasing order of radius bounds the sum of local response powers without summing thresholds separately. The [proof guide](research/v27/ProofGuide.md) distinguishes the fourth-power unconditional count, the quadratic bound with entropy, and the linear rate still needed. Theorem 13 controls the derivative of output relative entropy by the spectral width and input divergence. Theorem 14 applies this estimate to the whole narrow trajectory. The [five tables](research/v27/records) include spin diagonalization, a variational test with a memory, exchange examples, scalar interval checks and output entropy derivatives. The endpoint remains open.

## Entropy currents and thermal propagation, 20 December 2026

[Note 28](research/v28/output/pdf/entropy-current-v28.pdf) revisits the energy thresholds of note 27 and also uses a local correction to the moving entropy. In the homogeneous saturated model the physical time divisor improves from the power $3/4$ of the double logarithm to every power above $2/3$. The [proof guide](research/v28/ProofGuide.md) explains the separate sharp and smooth estimates and the condition for the positive spectral count. The [four tables](research/v28/records) include 185 finite checks. A linear window is still open.

## Thermal propagation from filtered entropy gains, 20 December 2026

[Note 29](research/v29/output/pdf/filtered-transport-v29.pdf) estimates a signed perturbation of the spatially averaged gain. A broad filter moves with the trajectory and a narrower one resolves the instantaneous differential. Splitting the time interval and controlling the differential of the moving filter lowers the first threshold $1-1/\sqrt7$ to $3/5$ in the homogeneous model, improving $2/3$. The [proof guide](research/v29/ProofGuide.md) describes the assumptions behind the spectral counts and the bandwidth cost of the new compact average. The [four tables](research/v29/records) contain 196 finite checks. The linear window is still open.

## Thermal localization by clipping magnetic tails, 20 December 2026

[Note 30](research/v30/output/pdf/magnetic-localization-v30.pdf) separates the localization needed for a boundary differential from a bound on all inputs. Clipping the high magnetic tail in that comparison and treating the deleted interactions and moving filter on a common phase ensemble gives a physical threshold of $3(\sqrt{17}-1)/(5+3\sqrt{17})$ in the saturated model. The [proof guide](research/v30/ProofGuide.md) describes the sign test, spectral hypotheses and remaining loss. The [tables](research/v30/records) contain 278 finite checks. The fixed-speed estimate remains open.

## Delayed filters in thermal propagation, 20 December 2026

[Note 31](research/v31/output/pdf/delayed-transport-v31.pdf) transports selected inputs under the true dynamics. It uses a variance estimate for a small positive power and a common decomposition of the input and its coherent remainder. The resulting physical bound holds for every loss power above one half in the saturated model. The [guide](research/v31/ProofGuide.md) explains the successive magnetic budget, the nested-interval example and the remaining sum. Four [tables](research/v31/records) give 258 finite checks. The full linear window remains open.

## Separating old senders in thermal propagation, 20 December 2026

[Note 32](research/v32/output/pdf/separated-senders-v32.pdf) uses the extra distance between a midpoint and a moving cut to reduce the charge for repeating a sending region. The resulting time divisor power at exponent $5/2$ is $1/2$ for general two-site interactions and every power above $1/3$ in the saturated Ising chain. The [guide](research/v32/ProofGuide.md) gives the remaining conditional magnetic test and its relation to the common entropy budget. Four [tables](research/v32/records) contain 1,096 finite checks. Constant speed remains open.

## Thermal transport with conditional windows, 20 December 2026

[Note 33](research/v33/output/pdf/conditional-windows-v33.pdf) combines the basis-by-basis block construction from [Denis Titov's work](https://github.com/OpenRSI-Foundation/physics-commons/issues/851) with estimates for noncommuting currents, an information-dependent scale and fixed-power transport across a delay. At exponent $5/2$ the analytical draft gives every time divisor power above $3/10$ for general two-site interactions. The [guide](research/v33/ProofGuide.md) distinguishes this estimate from the open conditional window bound. Four [tables](research/v33/records) contain 2,706 finite checks. Constant speed remains open.

## Local entropy gains and a two-copy test, 21 December 2026

[Note 34](research/v34/output/pdf/local-gains-v34.pdf) averages the local entropy differential before moving a cut, obtaining every time divisor exponent above $1-1/\sqrt{2}$ at $\alpha=5/2$. A separate test in the saturated model uses larger cells and a prefix exchange against a thermal donor. The response retains the signed projection jumps. The [guide](research/v34/ProofGuide.md) explains the open inequality (39). The four [tables](research/v34/records) have 160 data rows including 64 finite doubled evolutions.

## Thermal propagation across a moving buffer, 21 December 2026

[Note 35](research/v35/output/pdf/thermal-buffer-v35.pdf) gives a new strict threshold $(5-\sqrt{13})/6$ at $\alpha=5/2$. It uses a small-power thermal estimate with a controlled Hilbert error and a bound on both exterior strips of the delayed filter. An independent calculation in the saturated chain changes the continuation after exchange. It removes all explicit jumps and leaves a signed integral of short crossing terms. The [guide](research/v35/ProofGuide.md) describes the open inequality (55). The four [tables](research/v35/records) have 280 data rows including 96 paired evolutions.

## Arbitrarily small double-logarithmic powers, 21 December 2026

[Note 36](research/v36/output/pdf/small-powers-v36.pdf) removes the positive lower limit on the double-logarithmic power at $\alpha=5/2$ in the proposed analytical argument. The proof uses a weighted integral over the whole time interval and local entropy estimates on nested boxes. At each fixed target only finitely many delays are needed. The constants may deteriorate, and a bounded speed remains open. A separate projection construction retains a common signed amplitude on the original selected path. The [guide](research/v36/ProofGuide.md) discusses the restriction on eligible cuts. The six [tables](research/v36/records) contain 637 rows, including 96 backward examples with 2784 nonempty sublists. The separate [entropy-drop addendum](research/v36/EntropyDrops.md) gives a correlated near-equilibrium obstruction to (A1) and adds [104 checks](research/v36/records/drop.csv), 32 with full diagonalization of the active blocks.

## Rare signals on thermal projection histories, 21 December 2026

[Note 37](research/v37/output/pdf/rare-histories-v37.pdf) gives a quadratic small-power cost for a selected projection, a bound for selected leaf families and a backward test for a common terminal direction. The reduction to poorly separated steps still uses a positive double-logarithmic power. A rotating-plane construction tests sharpness outside the class of dressed cut projections. Theorem 10 uses a register to control coherent sums at fixed deviation count for a common schedule. The [guide](research/v37/ProofGuide.md) explains why a late survival test and adaptive comparison calls still matter. The seven [tables](research/v37/records) contain 698 rows. The coherent tests include direct expansion, coefficient extraction and trace duality on 32 schedules. The [two-tree addendum](research/v37/TwoTrees.md) and [128 further checks](research/v37/records/frontiers.csv) cover independently chosen continuations, weighted reuse within a tree and signed pairings at two moving boundaries.

## 21 December 2026 · Thermal displacement from two projection trees

[Note 38](research/v38/output/pdf/two-trees-v38.pdf) uses the matching principle in the [note 37 addendum](research/v37/TwoTrees.md) at both ends of a true time step. Equation (11) expands the displacement without a history of earlier projection choices. Theorem 1 reduces it to a translated adjacent pairing at one width, up to a vanishing error. Theorem 3 tests the surviving inputs against later rare events. Theorem 6 uses opposite time directions to exclude exact equality of the two input frequencies. The signed estimate in Section 9 is open. [Five tables](research/v38/records) cover 528 finite checks, including a unitary exchange example that saturates the matching bound and tests on degenerate spectra.

## 21 December 2026 · A common current across thermal cuts

[Note 39](research/v39/output/pdf/common-current-v39.pdf) pairs resolvents from the actual input and the detected output. Theorems 1 and 2 relate transport to the least current across a fixed interior interval on a single spectrally localized vector. Sections 6 and 7 restrict input mismatch and control later thermal tests. Section 9 sums integer spacings with the signed spatial multiplier in (43). Equation (45) is an open sufficient bound on a positive time integral. The power loss in (47) persists. [Six tables](research/v39/records) give 576 finite checks of current, Fourier and grid identities.

## 21 December 2026 · Nearly complete transfer from excess thermal motion

[Note 40](research/v40/output/pdf/translation-v40.pdf) addresses the positive test in note 39. Section 6 controls all its times by one band velocity. Sections 7 to 9 derive almost complete transfer from excess motion and explain the limitation of counting singular directions. Sections 10 and 11 select one center and exact band, obtain a limiting spatial profile and identify the cross current between separated spectral intervals. Section 12 tracks the conditional thermal costs of both filters. The bound in (51) and the endpoint remain open. [Eight tables](research/v40/records) provide 740 finite checks of the identities and limiting model.

## 21 December 2026 · A square sum for thermal cut currents

[Note 41](research/v41/output/pdf/receiver-v41.pdf) addresses equation (51) of note 40. Sections 2 to 5 separate the direct Gibbs transport, build a common receiver on all scales and derive the first variation. Section 6 retains the signed mixed displacement. Section 7 passes all widths to a common translated tree. Proposition 8 gives a coefficient condition local in space for a fixed-tolerance linear cone. Section 8 combines the rank-one limit of note 40 and conditional heat to isolate a possible small-scale magnetic obstruction. Section 9 gives saturated examples and an obstruction on unrestricted matrices. The uniform same-sign endpoint is open. [Eight tables](research/v41/records) provide 512 finite checks.

## 21 December 2026 · Thermal transport and the bulk magnetic spectrum

[Note 42](research/v42/output/pdf/resonance-v42.pdf) studies the fully positive homogeneous transverse-field Ising model at exponent 5/2. Sections 2 and 3 construct the zero-momentum measure and exclude finite support. Sections 4 to 6 average the signed cut displacement and identify a detailed-balance factor after grouping the receiving cells. Sections 7 and 8 give a common terminal test, a Gaussian contour estimate and a necessary simultaneous response on the physical orbit. The uniform overlap bound in (42) is open. [Eight tables](research/v42/records) provide 877 finite cases.

## 21 December 2026 · A variational test for magnetic spectral overlap

[Note 43](research/v43/output/pdf/overlap-v43.pdf) addresses the overlap and commutator in note 42. Sections 3–5 move the choice of sending state outside the frequency integral and retain a signed difference on a common measurement outcome. Sections 6–9 give a converse on globally conjugated spins even with fixed imaginary-time and commutator bounds. Sections 10–11 compare the overlap with a finite-time spectrum and prove that the central norm cannot decay at weak field. The needed spectral summability and the physical-orbit bound are open. [Ten tables](research/v43/records) contain 926 finite cases.

## 21 December 2026 · Ordered returns of a magnetic response

[Note 44](research/v44/output/pdf/return-v44.pdf) revisits the signed difference in note 43 on the single-site orbit. Section 5 controls the full matrix of transfers outside a scale-dependent cone. Sections 6–7 and 11 extract ordered real returns on short intervals and across the full observation time. Sections 8–9 restrict both spectral tests to frequencies compatible with these returns. Sections 12–14 give a separate representation of the sampled one-time weights by chains. Their long-time speed bound retains a double logarithm. No bound on the coherent contribution of persistent slow responses is claimed. [Eleven tables](research/v44/records) contain 1082 finite cases.

## 21 December 2026 · Magnetic response of a signed displacement

[Note 45](research/v45/output/pdf/current-v45.pdf) returns to signed propagation on the original orbit in the saturated positive Ising chain. Equations (6) and (9) combine two time orientations with a uniform magnetic estimate on each outgoing sum. Section 10 identifies low-response tests on a hypothetical sequence of fast single-site orbits. Section 11 treats all the allowed measurements at once and bounds absolute errors in individual pairings. Section 12 gives a common time interval for the two retained trajectories. Input vectors in (40) are still unrestricted by this test. [Six tables](research/v45/records) contain 1042 finite cases.

## 22 December 2026 · Two endpoint tests for a thermal displacement

[Note 46](research/v46/output/pdf/joint-v46.pdf) controls mixed matrix elements under the two-time reconstruction condition (9). It uses unitarity in (30), accounts for the cut projection defects and proves a mean square bound for a single retained trajectory in (45)–(47). Section 14 illustrates the gap between observation and reconstruction with an abstract rotation. The unresolved case includes emission from components with poor joint reconstruction. [Six tables](research/v46/records) contain 1156 finite cases.

## 22 December 2026 · Propagation beyond the short-time window

[Note 47](research/v47/output/pdf/propagation-v47.pdf) uses an absolute sum on the first sender group of the earlier recursion to estimate unrestricted prefix passage in (24). The two-time product identity (29) gives separate oriented comparisons in (8). Equations (43)–(47) revisit the common trajectory and joint reconstruction cost. Section 11 tests repeated emission under unit-time passage in an abstract model. Equation (53) allows a shorter step with the remaining scales charged to the equilibrium and trajectory spectra. [Seven tables](research/v47/records) contain 731 checks. The physical endpoint remains open.

## 22 December 2026 · A self-adjoint correction for thermal currents

[Note 48](research/v48/output/pdf/corrector-v48.pdf) replaces two endpoint reconstructions by a single synthesis in a signed mean. Section 10 uses ordered columns of a perturbed Gram matrix. Equations (51) and (57)–(59) give distinct necessary conditions for failure of fixed speed. Section 14 uses conjugation to pair the signs. The same shell of frequency differences must make a positive contribution to the original displacement in (65). The remaining estimate is (64). [Twelve tables](research/v48/records) contain 751 finite checks. The endpoint and registered task remain open.

## 22 December 2026 · Two disjoint frequency windows for thermal propagation

[Note 49](research/v49/output/pdf/packets-v49.pdf) uses nested projections and a time split to connect the thermal commutator to two signed frequency tests. For the critical saturated Ising model, Sections 6–10 select a common set of physical packets and derive a necessary signed overlap at widely separated steps. Sections 11–13 give a real-time alternative, a stationary obstruction to unrestricted reconstruction and a modified test in (66). [Seven tables](research/v49/records) contain 432 finite checks. The fixed-speed endpoint and the registered challenge remain open.

## 22 December 2026 · Velocity selection and coherent transmission on a thermal orbit

[Note 50](research/v50/output/pdf/velocity-v50.pdf) turns agreement of physical vector increments into scalar motion of a selected component. Section 9 identifies the leading contribution to the signed correlation in note 49. Section 10 preserves the joint reconstruction test. Sections 11 and 12 derive survival, signed current and magnetic constraints under repeated Gibbs observations. Section 14 gives a bounded-generator example delimiting the role of the abstract cut estimates. [Nine tables](research/v50/records) contain 437 finite checks. The endpoint and the registered challenge remain open.

## 22 December 2026 · The least signed current through moving Gibbs cuts

[Note 51](research/v51/output/pdf/velocity-v51.pdf) evaluates the minimum signed current of note 50. Section 4 retains the two frequency windows and joint reconstruction. Sections 5–7 bound entropy costs for the retained histories. Sections 8–10 use these costs and the signed current on moving intervals. Section 11 restricts the earlier inputs simultaneously for spatially distributed senders. The remaining uniform bound is open. [Ten tables](research/v51/records) contain 772 finite checks. The Lean supplement proves 44 auxiliary statements.

## 22 December 2026 · Successive jumps of thermal operator fronts

[Note 52](research/v52/output/pdf/velocity-v52.pdf) combines different widths arriving at one site, uses thermal concentration for the next emission, and then fits the incoming components by a sequence of regularized inverses. Sections 8–10 apply these estimates to the current in note 51. Section 11 illustrates why the order matters and why extended inputs can still give large current. The two remaining alternatives in Corollary 10 have not been ruled out. [Eleven tables](research/v52/records) contain 532 numerical cases. Lean checks 34 auxiliary statements.

## 22 December 2026 · Separation of thermal arrivals and the signed current

[Note 53](research/v53/output/pdf/velocity-v53.pdf) uses compression of two spin multiplications and localization of the source before summing over the receiver. Sections 5–7 give tests of the measured and physical currents by positive differences of inverses. Section 9 derives a bandwise constraint on direct frequency transfer, exterior interference and signed leakage. The example in Section 10 rules out a global power inference from several abstract hypotheses alone. The uniform endpoint bound remains open. [Ten tables](research/v53/records) contain 738 numerical cases. Lean checks 24 auxiliary statements.

## 22 December 2026 · Coherent transfer between narrow frequency windows

[Note 54](research/v54/output/pdf/velocity-v54.pdf) uses early propagation from a single spin to cancel equal input frequencies and bound the cost of removing small frequency differences. The same matrix has a two-time formula. Grouping by emission size gives a bound on direct power in subspaces of controlled dimension. A spectral moment controls the sum for the full window. The original exterior signs can coexist in a nonlocal example. Section 8 tests the actual signed displacement at many block lengths. The endpoint remains open. [Twelve tables](research/v54/records) contain 994 numerical cases. Lean checks 27 auxiliary statements.

## 22 December 2026 · Ordered currents on a thermal spin chain

[Note 55](research/v55/output/pdf/velocity-v55.pdf) uses spatial order and an exchange of observation times on one orbit. A fixed mass threshold works in the block integral. A different expression of the same displacement removes both zero-transfer strips and the equal-input strip in a signed mixed test. Four interlaced lists per group give a necessary lower bound for a growing number of singular values. Section 9 reduces this condition to a common time integral of two filtered currents. The trace norm upper bound for the remainder and the endpoint remain open. [Seventeen tables](research/v55/records) contain 1,764 finite cases. Lean checks 37 auxiliary statements.

## 22 December 2026 · Conditional entropy and signed currents

[Note 56](research/v56/output/pdf/velocity-v56.pdf) differentiates the two filters in the common-time test of note 55 and isolates a surviving signed diagonal. A conditional relative entropy bound for many outputs removes small-entropy endpoints with summable total cost. A common position spectral measure and independent time choices in each interval lead to simultaneous tests at many widths. Equation (48) retains the actual conditional strip cost, while (51) dispenses with lag optimization. The required uniform time average is open. [Sixteen tables](research/v56/records) contain 3,561 finite cases. Lean checks 41 auxiliary statements.

## 22 December 2026 · One-sided entropy transport

[Note 57](research/v57/output/pdf/velocity-v57.pdf) combines a measured matching estimate with an analytic estimate at the isometric side of the strip and a finite sequence of thermal powers. This improves the logarithmic exponents below $5/2$. At the endpoint the insertion estimate on the entire suffix gives a bounded additive entropy cost at any fixed superlinear advance. Applying this to the screened pairs in note 56 allows a grid of much longer lags. A separate tracial construction with a nonlocal observable shows that the unsigned tests alone can retain the full count. The single-site dynamical question remains open. [Seven tables](research/v57/records) contain 2,758 finite checks. Lean verifies 37 scalar lemmas.

## 23 December 2026 · Single-site reachability and signed thermal currents

[Note 58](research/v58/output/pdf/velocity-v58.pdf) follows a Gibbs interval after folding the chain, tracks entropy at two successive selections and allows independent delays over a specified range of widths. A separate commutator test excludes first-hit readouts with positive hit probability along single-site trajectories. A two-copy exchange of Gibbs paths gives an asymptotically exact positive-temperature distance for contiguous blocks. A Gaussian contour shift transfers the resulting estimate to the physical current. The argument does not represent arbitrary non-diagonal histories by such readouts. The remaining signed test is (43). [Twelve tables](research/v58/records) contain 205 rows. Lean verifies 47 auxiliary statements.

## 23 December 2026 · Non-diagonal response and long delays

[Note 59](research/v59/output/pdf/velocity-v59.pdf) treats arbitrary quantum operations on magnetization-selected blocks with a shared memory. The proof uses a relative two-copy comparison, a strict loss between imaginary-time slices and two Gaussian contour shifts. It controls deviations from the mean on the physical returns. A separate argument reduces the unconditioned scalar problem to (20), with the long delay and averaging length chosen independently for each remote pair. The minimum powers and persistent mean remain open. [Eight tables](research/v59/records) contain 250 rows. Lean verifies 40 auxiliary statements.

## 23 December 2026 · Forward delays and the same pairs

[Note 60](research/v60/output/pdf/velocity-v60.pdf) selects one time scale by maximizing a weighted mean displacement. A gap in the actual transfers permits a positive-delay sign test. Time reversal gives a common average for the same labels in (32). Signed delay measures and the uniform column bound lead to the rank estimates (27) and (30). An artificial position on a commuting spin chain illustrates the remaining need for spatial information. [Ten tables](research/v60/records) contain 321 rows. The [Lean supplement](research/v60/formal/Pair60.lean) checks 41 auxiliary statements. The endpoint remains open.

## 23 December 2026 · A spectral criterion and simultaneous signed currents

[Note 61](research/v61/output/pdf/velocity-v61.pdf) groups arrivals before applying the magnetic estimate. Equations (26)–(29) control the two alternatives of note 60. Theorems 8 and 9 delimit the positive tests on globally rotated spins. Sections 12 and 13 use a single interval measure to allocate the signed current of one physical trajectory at each time. A hypothetical failure would require many common labels during a long interval, with no persistence assumption on any individual label. [Fourteen tables](research/v61/records) contain 707 rows. The [Lean supplement](research/v61/formal/Pair61.lean) checks 46 auxiliary results. The endpoint remains open.

## 23 December 2026 · Fixed labels and a thermal commutator

[Note 62](research/v62/output/pdf/velocity-v62.pdf) strengthens the count of persistent sending intervals in the homogeneous chain. It combines the receiver estimate at a common time with the projection tree of note 41, tests the signed rows over an interval, and proves a lower bound on the conditional relative entropy density summed over disjoint shells. Equation (29) preserves the two multiplication sides on the same conditional state. Corollary 8 gives a lower bound on the weight of selected labels. An auxiliary unitary example tests the remaining argument. [Nine tables](research/v62/records) contain 509 rows. The [Lean supplement](research/v62/formal/Pair62.lean) checks 29 auxiliary statements. The endpoint remains open.

## 23 December 2026 · How fast can a cut record change?

[Note 63](research/v63/output/pdf/velocity-v63.pdf) compares the information revealed by the same tree at two times on an unmeasured orbit. It applies the estimate to the selected shell cost of note 62 and combines the thermal commutator with the concentration of the bulk magnetic spectrum. A three-site sign change and an obstruction with nonlocal preparations test two stronger conjectures. The low-information initial condition excludes a fixed neighborhood of the latter examples over the times in Corollary 11. [Eight tables](research/v63/records) contain 586 rows. The [Lean supplement](research/v63/formal/Pair63.lean) checks 32 auxiliary statements. Controlling the middle of the signed history remains open.

## 23 December 2026 · Consolidated paper and postselection

[Paper 64](research/v64/output/pdf/velocity-v64.pdf) reconstructs the common proof from the three earlier windows. The [audit](research/v64/Audit.md) records the scope of review. The shortest critical layer now uses the unfiltered vector. A common spectral resolution replaces the earlier comparison with several smoothing widths. The supplement bounds signed production by the conditional entropy of the observation at the final time. Under the current hypothesis of note 63 it also forces large position entropy on the selected event. The strictly linear window at and below 5/2 remains open. The [checks](research/v64/records) include 623 finite rows, with [33 Lean statements](research/v64/formal/Pair64.lean) for auxiliary algebra.

## 23 December 2026 · Predicting positions and spin patterns

[Note 65](research/v65/output/pdf/velocity-v65.pdf) extends the position cost in paper 64 to guesses made after reading a growing prefix. A separate short-time estimate controls whole lists of strings on the exact single-site orbit at nonzero transverse field. Theorem 13 applies both bounds to one response-weighted law. The uniform bound in equation (24) remains open. The [audit](research/v65/Audit.md) describes six finite tables with 380 rows and the [33 auxiliary Lean results](research/v65/formal/Pair65.lean).

## 23 December 2026 · Signed currents at a common receiver

[Note 66](research/v66/output/pdf/velocity-v66.pdf) resolves both slots of a signed current on the same observation tree. Theorem 7 matches opposite contributions at fixed receiver on the original orbit, in integrals over a time block that can grow. Theorem 11 gives two common bounded lag intervals after filtering, with the two information costs retained under the specified observation rules. Equation (45) identifies an open uniform bound. The [audit](research/v66/Audit.md) covers 492 rows in seven finite tables and [40 auxiliary Lean results](research/v66/formal/Pair66.lean).

## 23 December 2026 · Oscillations under frequency shifts

[Note 67](research/v67/output/pdf/velocity-v67.pdf) bounds the contribution of sign-deficient sweeps in the two-band test. With one packet fixed, opposite ordered responses are necessary even at individual receivers. The finite-dimensional example tests the limit of this inference. The [audit](research/v67/Audit.md) covers 316 rows across six numerical tables and [29 auxiliary Lean statements](research/v67/formal/Pair67.lean). The fully oscillatory part of the original signed integral remains open.

## 23 December 2026 · Score comparison and repopulation

[Note 68](research/v68/output/pdf/velocity-v68.pdf) gives a size-independent comparison on the full receiver array. It restricts the signed current to decreasing score entries, reduces the problem to a one-sided moment of actual spin records and tests both the weight threshold and short-time recovery. The physical recovery example requires nonlocal data. The [audit](research/v68/Audit.md) covers 316 rows of finite checks and [33 auxiliary Lean statements](research/v68/formal/Pair68.lean). The single-site moment bound remains open.

## 24 December 2026 · Recovery and finite spectral information

[Note 69](research/v69/output/pdf/velocity-v69.pdf) restricts the arrival of large currents, excludes an entire prepared subspace and tests two other nonlocal constructions at high temperature. Matching finitely many thermal spectral moments does not force reachability from one spin. The [audit](research/v69/Audit.md) describes 404 numerical rows and [38 auxiliary Lean statements](research/v69/formal/Pair69.lean). The required signed current control on the genuine history is open.

## 24 December 2026 · Thermal histories and projected spectral correlations

[Note 70](research/v70/output/pdf/velocity-v70.pdf) tests the complete time Gram and signed correlations after the thermal observation. It gives a uniform estimate on the removed part of the record integral and bounds common receiver subspaces by ordered spectral bin masses. The [audit](research/v70/Audit.md) describes 403 numerical rows, [42 auxiliary Lean statements](research/v70/formal/Pair70.lean) and the limitations of the commuting comparisons. The high-rank residual remains open.

## 24 December 2026 · A common spectral window for thermal cut currents

[Note 71](research/v71/output/pdf/velocity-v71.pdf) localizes the displacement and the signed current on the same frequencies. It combines receiver rank and two thermal constraints, and separately optimizes a trace norm for a prescribed real covariance. The [audit](research/v71/Audit.md) covers the 100 seeded spectral examples, finite optimization trajectories and [38 Lean statements](research/v71/formal/Pair71.lean). Neither the zero-field comparison nor the small-chain tests settle the endpoint.

## 25 December 2026 · Simultaneous currents through thermal cuts

[Note 72](research/v72/output/pdf/velocity-v72.pdf) requires a common positive subspace for a family of signed currents. A three-point average yields a shared residual and separates the tests for dimensions and weights. The [audit](research/v72/Audit.md) describes 100 paired three-site comparisons, 24 optimization trajectories of 100 steps and [48 Lean statements](research/v72/formal/Pair72.lean). The critical endpoint remains open.

## 25 December 2026 · Signed returns and weak receiver directions

[Note 73](research/v73/output/pdf/velocity-v73.pdf) bounds signed variation across pairs of cuts and the weight in moving singular bands. It derives a conditional dimension lower bound for the delayed subspace. The [audit](research/v73/Audit.md) discusses the counterexamples, 100 parameter sets with 100 steps each, 700 further checks and [36 Lean statements](research/v73/formal/Pair73.lean). The endpoint remains open.

## 25 December 2026 · Delayed subspaces in thermal spin chains

[Note 74](research/v74/output/pdf/velocity-v74.pdf) constructs a positive density of delayed vectors, keeps the two physical marginal bounds for moving delays and limits transmission on selected sets of neighboring records. The [audit](research/v74/Audit.md) covers three finite searches with 100 updates on each of 100 parameter sets, 400 additional checks and [46 Lean statements](research/v74/formal/Pair74.lean). The endpoint remains open.

## 25 December 2026 · Thermal records and earlier cut positions

[Note 75](research/v75/output/pdf/velocity-v75.pdf) gives a conditional entropy bound after independent spatial deletions and a simultaneous signed-current requirement on delayed packets. The [audit](research/v75/Audit.md) covers 80,300 numerical rows and [70 Lean statements](research/v75/formal/Pair75.lean). The [iteration summary](research/v75/iteration-summary.csv) and the [synchronization comparison](research/v75/companion/README.md) supplement the paper. Run `python -I -B research/v75/companion/synchronization.py` for the latter. The critical velocity estimate remains open.

## 25 December 2026 · Ordered currents in thermal spin chains

[Note 76](research/v76/output/pdf/velocity-v76.pdf) studies common frequencies, time choices at individual groups of cuts, and the residual in the interacting spin orbit. The [audit](research/v76/Audit.md) describes eight numerical tables with 80,000 rows and 41 auxiliary Lean results. The comparison model has many-site couplings. The endpoint is open.

## 25 December 2026 · Thermal spin currents and local operator growth

[Note 77](research/v77/output/pdf/velocity-v77.pdf) studies delayed nonlinear generation, earlier conditional thermal costs and a nonlocal control. The [audit](research/v77/Audit.md) describes 120,000 dependent finite rows with [100 indexed steps](research/v77/iteration-summary.csv) and 44 auxiliary Lean results. The endpoint remains open.

## 26 December 2026 · Local detectors for signed thermal currents

[Note 78](research/v78/output/pdf/velocity-v78.pdf) isolates the middle-interval source, gives conditional separation estimates for stored endpoints and proves sharp observation orders. The [audit](research/v78/Audit.md) explains 100,000 finite calculations across [100 steps](research/v78/iteration-summary.csv) and 23 auxiliary Lean proofs. The registered statement remains open.

## 26 December 2026 · Energy differences on Gibbs cuts

[Note 79](research/v79/output/pdf/velocity-v79.pdf) treats the physical Gibbs cuts, splits the signed current into two nonnegative energies, and isolates the middle-frequency interference cost. The [audit](research/v79/Audit.md) details seven numerical tables, including three [100-step optimizations](research/v79/iteration-summary.csv). The full bound remains open.

## 26 December 2026 · Positive interference on resolved spin packets

[Note 80](research/v80/output/pdf/velocity-v80.pdf) reduces a necessary current estimate to two real vectors generated by a single resolvent. The [audit](research/v80/Audit.md) distinguishes two optimization runs and two frequency scans in the [100-step summary](research/v80/iteration-summary.csv). The endpoint remains open.

## 26 December 2026 · Signed currents from a single spin

[Note 81](research/v81/output/pdf/velocity-v81.pdf) studies fixed scaled frequency differences on the original resolvent and a separate two-window test. The [audit](research/v81/Audit.md) explains the [100-step numerical studies](research/v81/iteration-summary.csv). The endpoint remains open.

## 26 December 2026 · Coherence across magnetic scales

[Note 82](research/v82/output/pdf/velocity-v82.pdf) bounds near pairs and derives a necessary signed sum across distant scales. The [audit](research/v82/Audit.md) explains the [100-step numerical studies](research/v82/iteration-summary.csv). The endpoint remains open.

## 26 December 2026 · Delayed magnetic response

[Note 83](research/v83/output/pdf/velocity-v83.pdf) introduces a receiver minimization problem and a restricted Gibbs pressure estimate. The [audit](research/v83/Audit.md) explains the [100-step numerical studies](research/v83/iteration-summary.csv). The endpoint remains open.

## 26 December 2026 · A time interval test for thermal currents

[Note 84](research/v84/output/pdf/velocity-v84.pdf) compares the delay optimum with block averages and gives two Gibbs pressure tests. The [audit](research/v84/Audit.md) explains the [100-step numerical studies](research/v84/iteration-summary.csv). The endpoint remains open.

## 26 December 2026 · Thermal increments and energy transfer

[Note 85](research/v85/output/pdf/velocity-v85.pdf) studies conditional pressure, frequency transfer and the role of exact spatial preparation. The [audit](research/v85/Audit.md) covers the [100-step studies](research/v85/iteration-summary.csv) and the integer certificate for the low-temperature obstruction. The endpoint remains open.

## 27 December 2026 · Signed currents and spatial preparation

[Summary for reviewers](research/PROGRESS-v86.md) · [Note 86](research/v86/output/pdf/velocity-v86.pdf) · [Audit](research/v86/Audit.md)

The general propagation bound is in note 64. Note 86 gives a sharp example for a larger input class and restricts the physical test to matching frequencies in a compressed evolution. Six finite studies and 17 auxiliary Lean statements accompany the analytical argument. The uniform endpoint speed remains open.

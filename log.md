# Work log · PC-2714

The research developed in three stages. Archived snapshot numbers are kept so that the theorem and equation references remain stable. The PDFs in submission are byte-identical to the outputs of their respective snapshots.

- [Thermal transfers](research/v4/log.md) gives the history of the main result. [Original chronology](research/v4/trace/chronology.md) records early file times. [Main source](research/v4/src/main.tex).
- [High-temperature propagation](research/v5/log.md) develops the prefix projection and the condition later tested on a single-site orbit. [Source](research/v5/src/main.tex).
- [Disorder and rare transitions](research/v6/log.md) tests the proposed condition and derives a sufficient density of regular cuts. [Source](research/v6/src/main.tex).

In preparing this partial submission the three snapshot manifests were verified and their numerical diagnostics rerun. The checker was run separately on the three PDFs in submission. Its missing-file response is reproduced verbatim in [check_output.txt](check_output.txt). It gives no mathematical evaluation of any partial theorem. No claim of a formal solution, independent review, benchmark score or priority is made.

[Selected trajectory and scope](trace/README.md)

## Lean supplement, 14 December 2026

The [new formalization](formal/README.md) proves a polynomial window for general chains and a conditional linear-window reduction. The [technical summary](trace/lean.md) records the method and limitations. The [192-theorem audit](formal/records/lean.txt) covers only the named declarations. The official checker reported valid=false on the original three PDFs. The submission directory is unchanged.

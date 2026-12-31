# Formalization status

**Remaining barriers: 0 of 14 compared statements. External hypotheses: 0.** See `README.md` under Prior Work and
Antecedents and the sources in `formalization.yaml` for the special cases of Gurevich and Hadani and of Chan and Xiong,
the earlier decoding results and other antecedents. No external theorem is assumed in the proofs.

All 14 theorems listed in `comparator.json` are proved in Lean 4 without `sorry`, without
`native_decide` and without an external hypothesis.
`SemicircleCriterionSparseRandomPrincipalSubmatrices/Verify.lean` prints 1166
explicitly listed declarations of the library with their axioms. Each uses at most `propext`,
`Classical.choice` and `Quot.sound`.

| # | Compared theorem | Status | Module |
|---|---|---|---|
| 1 | `semicircle_criterion` | proved | `Main` |
| 2 | `moment_criterion` | proved | `Main` |
| 3 | `moment_decomposition` | proved | `Main` |
| 4 | `moment_laplace` | proved | `Main` |
| 5 | `moment_in_probability` | proved | `Main` |
| 6 | `optima_attained` | proved | `Main` |
| 7 | `limitOptimum_attained` | proved | `Main` |
| 8 | `sharedOptimum_bounded_iff` | proved | `Main` |
| 9 | `sharedOptimum_expansion` | proved | `Main` |
| 10 | `sampleOptimum_expansion` | proved | `Main` |
| 11 | `tightness_criterion` | proved | `Main` |
| 12 | `sampleOptimum_expansion_of_tight` | proved | `Main` |
| 13 | `rare_pairs` | proved | `Main` |
| 14 | `sparse_restrictions_and_erased_frames` | proved | `Main` |

The written proof uses no published theorem as an unproved input. All claims of `sources/target.md` are
covered by the compared theorems.

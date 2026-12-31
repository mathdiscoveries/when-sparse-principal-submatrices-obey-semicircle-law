# How the Lean proofs follow `proof.md`

Section, lemma and formula numbers are those of `proof.md`. File names are in the folder
`SemicircleCriterionSparseRandomPrincipalSubmatrices/`, and theorem names are in the namespace of the same
name. The notation is that of `target.md`. The fourteen compared theorems are proved in `Main.lean` from the
modules named here.

The Lean proof keeps the plan of `proof.md`: truncation, walks, the clipped inverse, the separation of large
entries and large eigenvalues, the transform of the sampled entry power, and for frames the reduction of the
losses to polynomials in one variable. Several steps have other arguments. They are described first. A table
for every lemma and every separate argument follows.

## Conventions

- Sequences are indexed by `j`, with sizes `n j` and `k j` (`IsSampling`). "Eventually" means for all large `j`.
- `Np p T` is the sum of `|λ|^p` over the eigenvalues of `T`, so `τ|T|^p` is `Np p T / k`. The norm `‖·‖_p` is not
  used. Its triangle inequality is replaced by `Np_add_eps`: for symmetric `A`, `B`, `p ≥ 1` and `ε > 0`,
  `|Np p (A+B) - Np p A| ≤ ε Np p A + C Np p B`, with `C` depending on `p` and `ε` only.
- A sample is the matrix `pad S T` of full order that vanishes off the rows and columns in `S`.
  `spectralSum_submatrix` says that spectral sums of functions that vanish at `0` do not change.
- `Lo a g` says that `a` is eventually below every positive multiple of `g`, and `Bo a g` that it is eventually below
  one fixed multiple. They replace `o(g)` and `O(g)` for upper bounds.
- `bern u f` is the mean of `f S` for independent selectors with probability `u`, and `sampleMean k f` the mean
  over the `k`-subsets.

## From independent selectors to the fixed size (`Fixed.lean`, `Size.lean`, `SpecNoise.lean`, `Edges.lean`)

`proof.md` couples both sampling laws as prefixes of one uniform permutation. Lean has no permutation. It uses that
a uniform `k`-subset of a uniform `l`-subset is a uniform `k`-subset (`sampleMean_nested`), and that independent
selectors are a mixture of the fixed sizes (`bern_eq_sampleMean`). By Chebyshev's inequality, for every nonnegative
function of the sample some size `l` near the mean has a mean value at most twice that for independent selectors
(`exists_size`). For the bulk limit the power
traces of the two nested samples are compared through their entry energies (`trace_nested`, `energy_diff`,
`size_step`), and not through counts of eigenvalues.

## Restriction in real orders (Lemmas 3, 4 and 5; `Rosenthal.lean`, `Master.lean`, `Layer.lean`, `RestrictReal.lean`, `RestrictMain.lean`)

`proof.md` bounds the trace of a real power of a random positive sum (Lemma 4), decouples rows and columns by two
colors, and applies the bound twice. Lean proves the restriction bound first for the powers `2r + 2`. A diagonal
entry of a power of the sample is expanded by the first return to its index (`return_rec`), and the parts between
returns are controlled by trace bounds for random sums of rank-one matrices (`rosenthal_psd`, `rosenthal_centered`).
These hold for independent selectors with probability at most `1/2`. The result is `master_bern`, and `master_fixed`
for the fixed size.

A real order `p > 2` is reached by integration over levels. At each level `t` the matrix is truncated. The bounded
part is estimated by an even power above `p` and the rest by its square. `layer_cake` integrates such inequalities over
`t`. This gives `restrict_real`, which is (13) for every real `p > 2`, with a constant that depends on `p` only. The same
integration gives the spectral part of (10) (`lift_spec`), for sample matrices that are functions of one padded
matrix.

The sharp constant `1 + η` of (11) is not proved. It is used in `proof.md` for Lemma 14 only, and Lean has another
argument there.

## The large spectral part (Lemma 14; `SpecPart.lean`, `SpecNoise.lean`, `SpecMain.lean`, `SepSpec.lean`)

`proof.md` obtains that the sampled Gram matrix `G_1` is close to `D` by comparing the upper bound (11) with a lower
bound from convexity. Lean estimates `G_1 - D` directly. For independent selectors it is a centered random sum of
rank-one matrices, and `rosenthal_centered` bounds an even power of it (`noise_bern`). For the fixed size `k` the Gram matrix
is the average of `k/l` times the Gram matrices of its subsets of a smaller size `l ≥ k/2`. By convexity the mean of
`Np p (G_1 - D)` is then at most the mean of `Np p ((k/l) G_U - D)` over the subsets `U` of size `l`. `noise_dom` bounds
this by a constant times the mean for the Gram matrix centered at a probability `u`, plus a term for the difference
between `(k/l) u` and `q`.
This gives `sm_noise`.

The rare indices are removed afterwards. The Gram matrix of the kept columns has mean at least `(1 - c) D` for a small
`c` (`kept_ge`), and the `p`-th power is superadditive on positive semidefinite matrices (`Np_add_ge`). So the Gram
matrix of the removed columns is small (`sm_removed`), and `sm_drop` and `sm_power` follow through the factorization
with the sign matrix. The errors are bounded by `ε` times the `p`-th power plus a constant times the trace `tr D`, for
single matrices, in the relation `Sm`. `lo_sm` turns this into a statement for sequences.

## Isolated edges and other entries (Lemmas 13 and 15; `Graph.lean`, `Match.lean`, `SepEntry.lean`, `Separate.lean`, `SepMain.lean`, `SepMean.lean`)

The entries above the slow level are split into those whose edge has no other sampled neighbor (`iso`) and the rest.
The entry sum of the rest is measured by `niso`, a sum of `|C_il|^p` weighted with powers of the number of other sampled
neighbors. `mean_niso` bounds its mean by a small multiple of the entry power.

`proof.md` builds one projection `Q` and three mutually orthogonal subspaces. In Lean only the kept large spectral part and the isolated
entries act on different indices, so their spectral sums add (`spectralSum_direct`). The bounded part is not compressed.
Their sum `N` has small rank, and `Pert.add_rank` shows that the spectral sum of a function that
vanishes at `0` and is stable under small `p`-th power changes is almost additive on the bounded part and `N`. Only the proof of `Pert.add_rank`
uses a compression. The result (`main`) holds for every such function at once, with entries
above a cutoff removed or kept. The cases `|x|^p`, `(x_+)^p` and odd powers are used later.

## The transform of the sampled entry power (Lemma 16; `Edges.lean`, `EdgeSum.lean`, `EntryLap.lean`)

`proof.md` uses factorial moments, inclusion–exclusion and thinning. Lean adds the edges one at a time. A new edge
`{i, l}` changes the mean of the product of the factors `1 - z_e` over the sampled edges by the factor `1 - u² z_e`,
up to the chance that a neighboring index is sampled (`bern_keepProd`). So for independent selectors the mean lies between two
products, and both are close to `exp(-u² ∑ z_e)`, whatever the size of the sum. The product decreases with the sample and lies
in `[0, 1]`, so its mean for the fixed size is between its means for independent selectors with two probabilities near
`q`, up to additive errors that tend to zero (`size_sandwich`). No subsequence and no thinning is needed.

## The transform of the moment (Section 8; `Laplace.lean`, `LapMain.lean`)

`proof.md` passes to subsequences on which `H_p` and `Λ` are bounded or tend to infinity. Lean has statements for each
tolerance `ε`: there is a number `R` such that for all large `j` the transform is at most `ε` if `H_p > R`
(`spectral_large`), and for bounded values the deletion of the entries of cost above `L` is used as in `proof.md`
(`cut_power`, `compare`). The three cases are combined in `moment`.

## Losses as positive functionals (Section 9; `Det.lean`, `Shape.lean`, `Expand.lean`, `Near.lean`, `FrameBase.lean`, `FrameNear.lean`)

`Dat` collects `q`, `a`, `(d - k)/k` and a positive functional `N` on functions of `y`. For `N` the integral against `μ` this is
the loss of one sample (`sD`), and for `N` the integral against `E μ` it is the shared loss (`mD`). So (34) to (37) are treated once.

Lemma 18 is replaced by compactness. Each factor `1 - θ_b (1 - λ)` is an affine function of `y`, and Lean divides it by the
larger of its two coefficients in absolute value (`sz`). Along a subsequence the normalized factors converge, their
product converges to a nonzero polynomial, and this polynomial has a positive integral of its square
(`semi_sq_pos`). So the product of the sizes is at most a constant times `q^(m/2)` (`prod_sz`). It follows that along a further
subsequence one step tends to `1` with `(1 - θ_b)² = O(q^(m+1))`, all other steps tend to `1/(1 - α)`, and the special
step is within every exit of positive weight (`exists_shape`). No Gram matrix of monomials and no Vandermonde matrix occurs.

`near_opt` and `near_top` turn the results for sequences into statements with `ε` and `δ` for a single functional, by
contradiction. The conditional problem then needs only that the functional of a sample is `δ`-close to its limit with
probability tending to one (`sample_near`). This replaces the choice of loss levels and tolerances in `proof.md`.

## The weighted top power (Lemma 17; `PosPow.lean`, `FrameMain.lean`, `FrameTop.lean`, `FrameExp.lean`)

`proof.md` applies (9) to `g(a + √q y)|y|^p` with a cutoff `g`. Lean expands `(a + √q y)² y^(2m)` into the powers of order
`2m`, `2m + 1` and `2m + 2`. Every entry of `A` is at most one, so an additional power of an entry costs at most a factor
`q^(-1/2)`, which the factor `√q` absorbs (`fM_step`). An odd power is the difference of the powers of the positive parts of `y` and
`-y` (`odd_pow_eq`), and both are stable functions (`pert_pp`). For an isolated pair the odd power cancels (`two_odd`).
No cutoff function is needed.

## Tightness (Section 10; `Tight.lean`, `TightPos.lean`, `FrameSample.lean`)

`proof.md` shows that tightness of `J_q(S)` bounds the sum over isolated edges, and proves a transform formula for this
sum. Lean uses the power of the positive eigenvalues `Po`. Every entry `C_il` of the sample gives
`Po ≥ |C_il|^p / k` (`entry_le_pp`, divided by `k`). So a bound `L` on `Po` removes all entries above a level (`cut_of_po`). For the matrix with these entries cut,
the separation for `(x_+)^p` says that `Po` is a constant plus half of the entry sum, up to a small error. The transform of the
entry sum at a rate inverse to its mean mass shows that this mass is bounded (`mass_bdd`). So the cut entry sum has bounded mean, and
the entry sum is tight (`tight_of_po`).

## The example (Section 11; `RareFrame.lean`, `RareValue.lean`, `RareMain.lean`)

`proof.md` uses `k/2` unit swaps with `k ~ √N`. The Lean family has one pair and much smaller samples. For `j = 0, 1, 2, …`
the frame `rareFrame j` has `2^(j+1) + 2` vectors in dimension `2^j + 1`, and `k = j + 1`. It is the direct sum of
the frame of `Walsh.lean` and two equal vectors of length `1/√2` in one more dimension. The mean number of sampled pairs tends to zero, and
the shared optimum is at least `2^j / (j+1)²` for `j ≥ 1` (`rare_shared`). The limit constant is found by writing the integral of the
square of a monic cubic polynomial as `1/64` plus three squares with nonnegative coefficients (`cubic_norm`), and not by orthogonality.

## Every step of `proof.md`

"Proved" means that the named theorem states the step, possibly with other absolute constants. "Replaced" means that
Lean proves the later results in another way or states the step in another form. The third column says how.

### Section 2: elementary estimates

| Step in `proof.md` | In Lean | Theorems |
|---|---|---|
| Orthonormal eigenbases | proved | `exists_eig` in `Trace.lean`, from the spectral theorem in Mathlib |
| Vector convexity for unit vectors and contractions | proved | `sum_quad_le`, `sum_quad_basis_le` |
| Lemma 1, `‖·‖_p` is a norm | replaced | `Np_add_le`, `Np_add_eps`: bounds for the `p`-th power of a sum of symmetric matrices |
| Lemma 1, contractions | proved for `O T Oᵀ` | `spectralSum_compress_le`, `Np_pad_le`. This is the only form that is used |
| Lemma 1, monotone trace powers | proved for `p ≥ 2` | `Np_mono` |
| Lemma 1, the product bound in (6) | replaced | `Np_conj_sub_le` bounds `P J Pᵀ - R J Rᵀ` through `(P - R)ᵀ(P - R)` and `(P + R)ᵀ(P + R)` |
| Lemma 1, the convexity inequality in (6) | replaced | Superadditivity `Np_add_ge` on positive semidefinite matrices for `p ≥ 2`, where it is needed for Lemma 14 |
| Lemma 1, (7) | proved | `Np_sqrt_sub_le`, for positive semidefinite square roots `a`, `b` and `p ≥ 1` |
| Lemma 1, (8) | proved | `sum_row_le_Np` (rows), `sum_entry_le_Np` (entries) |
| Lemma 2, the coupling of two spectra | proved | `exists_overlap` |
| Lemma 2, (9) | replaced | `Np_add_eps` and `spectralSum_perturb`, for functions that become convex after adding a multiple of `\|x\|^p`, with either sign |
| Inclusion probabilities `π_j`, and `π_j/q^j → 1` | proved | `incP`, `sampleMean_subset`, `incP_ratio` |
| Lemma 3, `ℒ T_S(Z) = Z` | proved for the fixed size | `lift_pad` |
| Lemma 3, (10), rows and entries | proved for the fixed size | `lift_rows`, `lift_entries` |
| Lemma 3, (10), spectrum | proved for `p > 2` and sample matrices `f(T_S)` | `lift_spec`. The clipped sample and the part removed by clipping have this form |
| Lemma 3, `p = 2` | proved | `sum_rowE_lift_le`, for the sum of all squared entries |
| Lemma 3, bounded samples | proved with other constants | `opLe_lift` (`4K`), `abs_lift_le` (`K q`), `rowE_lift_le_op` (`2K² q`) |
| Lemma 3 for independent selectors | not used | Lean uses the inverse for the fixed size only |

### Section 3: restriction in real orders

| Step in `proof.md` | In Lean | Theorems |
|---|---|---|
| Lemma 4, (11) and (12) | replaced | `rosenthal_psd` and `rosenthal_centered`: integer powers, probability at most `1/2`, and a constant in place of `1 + η`. The rank-one update is expanded by the last visit (`quad_rk1_rec`, `quad_rk1_psd`, `quad_rk1_odd`) |
| Lemma 4, fixed size | replaced | `exists_size`, `sampleMean_mono_size`, `sampleMean_le_bern`, `noise_dom` |
| Lemma 5, (13) | proved for the fixed size and `p > 2` | `restrict_real`, by `master_fixed` and `layer_cake` |
| Lemma 5, (14), colors and decoupling | replaced | The first-return expansion `return_rec` and `master_bern` |
| Lemma 5, `p = 2` | replaced | `mean_sq_sample` is the exact identity for the squared entries of a sample. `sample_dist` is the upper bound for the difference of two matrices |

### Section 4: necessity, and reduction to bounded matrices

| Step in `proof.md` | In Lean | Theorems |
|---|---|---|
| (R), (E), (F) in the units of `X` | proved | `Conds`, `conds_iff` |
| Transfer of the three conditions | proved | `Conds.close`, with `cut_transfer`, `rowE_transfer`, `ent_transfer`, `spec_transfer` |
| Transfer of the weak limit | proved | `fun_transfer`, for every bounded continuous function, in mean |
| Lemma 6, (15) | proved | `mean_trace_four`, before division by `k q²`, for all `n` and `k ≤ n` |
| Lemma 6, the limits `1, 2, 1` | proved | In `fourth_forces`, from `incP_ratio`, with `three_zero` |
| Lemma 7, clipping | proved | `clipS`, `clip_mean_lim`, `back_close` |
| Lemma 7, (16) | proved | `back_bounds` |
| Lemma 7, the fourth moment and (17) | proved | `mean_four_lim`, `fourth_forces`, `weakLimit_back` |
| Lemma 7, the three conditions | proved | `IsRedF.conds`, `conds_of_weakLimit` |
| Lemma 8, the matrix `Z` | proved, with a level `t ≥ 1` in place of `1` | `trunc`, `trunc_dist`, `Conds.trunc_close`, `Conds.trunc_isRedF`. Rows of energy above `t² q` in the units of `X` are removed in the same step |
| (18) | proved | `trunc_eq`, with the diagonal of the spectral part as a separate term |

### Section 5: the semicircle limit for the reduced matrix

| Step in `proof.md` | In Lean | Theorems |
|---|---|---|
| (19) | proved as a hypothesis list | `IsRed`, `IsRedF.toRed`. The probability is `(1 + k^(-1/4)) q` |
| Bounded moments of all orders | proved | `IsRed.trace_bound`, `IsRed.diag_bdd` |
| Lemma 9, row sums | proved | `IsRed.ker`, `IsRed.kerK` |
| Lemma 9, sums over trees | replaced | One leaf at a time: `Bdd.kap` and `Null.kap` apply a kernel to a bounded or null function. The three trees that occur are in `trees_null` |
| (20) | proved without the factor `1 - q` | `bern_var`, `bern_var_one`, `bern_var_two` |
| Lemma 10, the change by a deletion | replaced | The last visit `visit` in place of inclusion–exclusion, with the bound `del_sq_le` |
| Lemma 10, (21) | proved | `diag_var` for the diagonal. For the other entries `trees_null` bounds the three sums that dominate the variances, and `off_step` uses it |
| Lemma 11, (22) | proved | `power_recursion`, with `diag_step`, `mean_step`, `off_step` |
| Lemma 11, (23) | proved | `visit_self`. The walks without return are `phi` |
| Lemma 11, (24) | proved | `mean_identity` |
| Lemma 11, limits of the means | proved | `Fb_lim`, `mean_step`, `mean_four` |
| Lemma 12, moments of `σ_s` | proved | `smom_even`, `smom_odd`, `smom_rec`, by the Catalan recursion in Mathlib in place of the generating function |
| Lemma 12, independent selectors | proved | `bern_trace_lim` |
| Lemma 12, polynomial approximation | proved | `exists_poly_near`, for continuous functions of polynomial growth |
| Lemma 12, fixed size | replaced | `size_step`, `IsRedF.trace_lim`, by nested samples and entry energies |
| Lemma 12, weak limit and absolute moments | proved | `IsRedF.fun_lim`, `IsRedF.moment_lim` |
| Theorem 1, the semicircle criterion | proved | `weakLimit_of_conds`, `conds_of_weakLimit`, `weakLimit_iff`, and `semicircle_criterion` |

### Section 6: separation of the two exceptional parts

| Step in `proof.md` | In Lean | Theorems |
|---|---|---|
| (25), the slow level `T` | proved | `Sep`, `exists_level`, `exists_sep` |
| Lemma 13, entries between the levels | proved | `mid_lim`, `low_lim` |
| Lemma 13, (26) | proved | `mean_hub`, `hub_lim`. The number of removed indices bounds the rank |
| Lemma 13, moments of the number of neighbors | proved | `bern_count_moment`, `pair_count_moment` |
| Lemma 13, (27) | replaced | `mean_niso`, `Np_niso_le`, `two_iso_sub_le`, `lo_niso`. The retained edges are those up to a cutoff `U`, which is the only choice of `𝒜` that is used |
| Lemma 13, (28) | proved | `Np_le_degree` |
| Lemma 14, ranks | proved | `rank_le`, `rank_B0_le` |
| Lemma 14, the diagonal of `H` | proved | `dgn_lim` |
| Lemma 14, `τ D^p = H_p + o(1)` | proved | `pw_lim`, `pw_le` |
| Lemma 14, the Gram matrices | replaced | `sm_noise`, `sm_kept`, `sm_removed` |
| Lemma 14, the spectrum of `B_j` | proved | `spec_pad` |
| Lemma 14, (29) for `j = 0` | proved | `sm_power`, `lo_B0` |
| Lemma 14, (29), the difference `B_1 - B_0` | proved | `sm_drop` |
| Lemma 14, (29) for `j = 1` | replaced | Not stated. It follows from the two rows above, and only `B_0` is used |
| (30) | replaced | `Np_add_eps` |
| Lemma 15, orthogonal subspaces | replaced | `B0` and the isolated part act on different indices, and `Pert.add_rank` adds the bounded part |
| Lemma 15, (31), first and second line | replaced | `low_eq` writes the cut matrix as a sum of five parts, and `point` bounds the error for one sample |
| Lemma 15, (31), third line | proved for the cutoffs `U` | `main` for stable functions, `Sep.power` for `\|x\|^p` |
| Lemma 15, `Q_0 Y Q_0` | replaced | `rest` and `B0_le` bound `B_0` by the sample and a remainder of bounded mean |
| Theorem 1, (2) | proved | `decomposition`, and `moment_decomposition` |

### Section 7: the expected moment without a row bound

| Step in `proof.md` | In Lean | Theorems |
|---|---|---|
| Clipping in the `p`-th power | proved | `clip_mean_rpow` |
| The three powers of `X - Z` | proved | `back_powers` |
| The powers of a bounded matrix vanish | proved | `Conds.pow_zero` |
| Convergence of the row energies | proved | `row_transfer`, in `moment_forward`, without square roots |
| The converse: (1) gives (R), (E), (F) | proved | `conds_of_moment` |
| The converse: the moment | replaced | `moment_backward` compares the sample with that of the truncated matrix `Z` by `restrict_real` and `trunc_powers`. It does not use formula (2) |
| Theorem 1, (1) | proved | `moment_iff`, and `moment_criterion` |

### Section 8: transforms

| Step in `proof.md` | In Lean | Theorems |
|---|---|---|
| Lemma 16 | replaced | `bern_keepProd`, `size_sandwich`, `edges_up`, `edges_lo`: products of factors `1 - z_e`, which are the conditional probabilities of no marked edge |
| (32) | proved | `entry_lim`, and `entry_lim_seq` for rates that change with `j` and stay bounded |
| Large `H_p` | proved | `spectral_large` |
| Large `Λ` | proved | `je_ge`, in `moment` |
| Both bounded | proved | `low_or`, `low_mass`, `cut_power`, `compare` |
| Theorem 1, (3) | proved | `laplace`, `laplace_iff`, and `moment_laplace` |
| Theorem 1, (4) | proved | `inProb`, `inProb_iff`, and `moment_in_probability` |

### Section 9: erased frames

| Step in `proof.md` | In Lean | Theorems |
|---|---|---|
| `r_i = a - a²`, `‖A‖_∞ ≤ 1`, (R) and (F) | proved | `rowEnergy_frameArray`, `abs_le_one_of_mem_roots`, `IsFrame.rowCondition`, `IsFrame.spectralCondition` |
| `H_p → 0` | proved | `frame_spec` |
| Lemma 17, (33) | proved | `sample_err`, from `frame_sum` and `top_cut`. The mean over samples is `mean_err`, with `1 + D_{2m}` as error scale and the factor `ρ` absorbed |
| Lemma 17, lower powers | replaced | `low_powers`, for functionals with bounded top power |
| `L_uv` against `\|C_uv\|^(2m)` | proved | `samplePair_bounds`, `meanPair_bounds` |
| `d ≥ k` for large sizes | proved | `k_le_d` |
| (34), the residual | proved | `recovery_eq`, `exitError_eq` |
| (34), the block of `P` and `d - k` zeros | proved | `gram_block`, `sampleLoss_eq`, `sharedLoss_eq` |
| Attainment | proved | `fin_attained` for a finite weighted sum of squared products, `attained`, and `optima_attained` |
| Lemma 18, roots and steps | replaced | `prod_sz`, `exists_shape`. The limits of the steps are stated, and the roots follow in `Shape.roots` |
| Lemma 18, the bound for the top power | proved along a subsequence | `bounded_top`, and `near_top` for one functional |
| The limiting form is positive | proved | `semi_sq_pos`. For the convergence see `sample_near`, `mean_near` |
| Theorem 2, `J_q = O(1)` | proved | `shared_bounded`, and `sharedOptimum_bounded_iff` |
| (35) | replaced | `all_powers`, `weighted_lim`, for roots that converge |
| (36) | proved | `exit_sq`, in squared form with one step split off |
| (37), upper bound | proved | `upper_loss`, with first step `1` |
| (37), a minimum exists | proved | `limit_attained`, by moving the roots into the support of `σ_s`, and `limitOptimum_attained` |
| (37), lower bound | proved along a subsequence | `lower_loss`, and `near_opt` for one functional |
| Theorem 2, (5), shared | proved | `shared_expansion`, and `sharedOptimum_expansion` |
| Theorem 2, (5), one sample | proved | `jumps_of_bounded` and `expansion_of_tight`, and `sampleOptimum_expansion` |

### Section 10: Proposition 3

| Step in `proof.md` | In Lean | Theorems |
|---|---|---|
| Tightness by transforms | proved | `isTight_iff`, `smallJumps_iff`, `Seq.jump_of_tight`, `Seq.tight_of_jump` |
| The transform for isolated edges | replaced | `entry_le_pp`, `mass_contra`, `mass_bdd`, `tight_of_po` |
| `J_q(S)` tight gives `Z_p(S)` tight | proved | `tight_opt`, first direction, with `near_top` |
| The expansion under tightness | proved | `top_tight`, `sample_expansion` |
| Proposition 3 | proved | `tightness`, `expansion_of_tight`, and `tightness_criterion`, `sampleOptimum_expansion_of_tight` |

### Section 11: Frames with rare large pairs (Example 4 in `proof.md`; rare-pair regime from "Finite checks and the rare-pair regime" in the paper)

| Step in `proof.md` | In Lean | Theorems |
|---|---|---|
| The frames | replaced | `rareFrame`, `rare_isFrame`, with one pair and `k = j + 1` |
| (E) | proved | `rare_entryCondition` |
| `Z_6(S) → 0` in probability | proved | `rare_power`, `rare_pair_prob`, `rare_small` |
| `B_3 = 1/4` | proved | `limitOptimum_quarter` |
| `J_q(S) → 1/4` | proved | `rare_sample` |
| A sample with a pair has a fixed error | proved | `kept_error` |
| `J_q → ∞` | proved | `rare_shared`, `rare_infinite` |
| Example 4 (rare-pair regime; Proposition 14 in the paper) | proved | `rare_pairs` |

`sparse_restrictions_and_erased_frames` combines the general theorems, that is, all but the example.

## Modules that no step of `proof.md` needs

`White.lean` shows that the squared errors are integrable and that a white law exists. `Semicircle.lean` and
`Spectral.lean` compute integrals against `σ_s` and connect spectral sums with traces. `Quantiles.lean`, `Walsh.lean` and
`Examples.lean` have the matrices and frames for the tests in `Sanity.lean`. The frame of `Walsh.lean` is also the large
block of the example.

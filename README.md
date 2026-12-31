# When sparse principal submatrices obey the semicircle law (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

From a large deterministic symmetric matrix a small random set of rows and the same columns is kept. This
package determines when the spectrum of such a sample has the semicircle law as its limit, and how the higher
moments of the spectrum behave. For a Parseval frame with constant diagonal, a vanishing fraction of erased coordinates and
condition (E) below, the result gives the smallest possible loss of a recovery iteration that reports after several
steps, up to `o(1)`. For shared steps this needs a bounded entry power `D_(2m)`. For steps chosen per sample it holds in
probability, and it is enough that this loss is tight.

The notation is as follows.

- `n` and `k` are sequences of integers with `1 ≤ k ≤ n`, `k → ∞` and `q = k/n → 0`. `S` is a uniform `k`-subset of
  the `n` indices.
- `A` is a deterministic real symmetric matrix of order `n` with zero diagonal and `n⁻¹ tr A² → s > 0`. Its row energies
  are `r_i = Σ_j A_ij²`. `X = √q A` and `C = A/√q`.
- `Y = C[S,S]` is the principal submatrix on `S`, `μ` is the empirical measure of its `k` eigenvalues, and `σ_s` is the
  semicircle law of variance `s`.
- (R) is `n⁻¹ Σ_i |r_i - s| → 0`. (E) is `n⁻¹ Σ_(i,j) A_ij² 1{|A_ij| > ε √q} → 0` for every `ε > 0`. (F) is
  `n⁻¹ Σ_j λ_j(A)² 1{|λ_j(A)| > ε/√q} → 0` for every `ε > 0`, with the eigenvalues `λ_j(A)`.
- `M_p = ∫ |x|^p dμ`, `b_p = ∫ |x|^p dσ_s`, `D_p = (q²/k) Σ_(i,j) |C_ij|^p`, `H_p = k⁻¹ tr |X|^p` and
  `Z_p(S) = k⁻¹ Σ_(i,j ∈ S) |C_ij|^p`.
- A frame is a real `n × d` matrix `E` with `1 ≤ d < n` and `Eᵀ E = I` for which `P = E Eᵀ` has the constant diagonal
  `a = d/n`, and `a → α` with `0 < α < 1`. Then `A = P - a I` and `s = α (1 - α)`.
- The input `x` is a random vector in `ℝ^d` with mean `0` and covariance `I`, independent of `S`. The coordinates in `S` are
  erased by the diagonal matrix `M`. The iteration is `z_0 = 0` and `z_(j+1) = z_j + θ_j Eᵀ M (M E x - E z_j)`.
- The loss is `Σ_(j=2)^(m+1) w_j q^(1-j) E ‖z_j - x‖² / k`, with `m ≥ 2` and fixed weights `w_j ≥ 0`, `w_(m+1) > 0`. `J_q` is
  its infimum over real steps `θ_0, …, θ_m` that are the same for all samples and inputs. `J_q(S)` is the infimum for a
  fixed `S`, with the mean over `x` only.
- `Q_i(y) = (y - t_1) ⋯ (y - t_i)`, and `B_m` is the minimum over real `t_1, …, t_m` of
  `Σ_(i=1)^m w_(i+1) α² (1-α)^(-2i) ∫ Q_i² dσ_s`.
- `c = w_(m+1) (1-α)^(-2m)` and `L_uv = |C_uv|^(2m) (α² + |P_uv|²)`.

## Scope and Verified Claims

The source audit covers 16 of 16 claims. Two pairs share declarations. The target list in
`comparator.json` names only theorems; `Challenge.lean` states 46 definitions and structures, and
the kernel check reports 56 definition comparisons between `Challenge.lean` and the library.
All **14 of 14** compared theorems, listed in `comparator.json`, are proved without an external
hypothesis. The proofs contain no `sorry` and no `native_decide`.
`SemicircleCriterionSparseRandomPrincipalSubmatrices/Verify.lean` prints 1166
explicitly listed declarations of the library with their axioms, and each uses at most `propext`,
`Classical.choice` and `Quot.sound`. In `Challenge.lean` the statements stand with `sorry` in place of their proofs.

1. `semicircle_criterion`. **The semicircle criterion.** The empirical spectral measure μ of Y
   converges to σ_s weakly in probability if and only if (R), (E) and (F) hold.
2. `moment_criterion`. **The expected moment.** For each fixed real p > 2, the weak limit μ ⇒ σ_s in
   probability together with E M_p → b_p is equivalent to (1/n) Σ_i |r_i − s|^(p/2) → 0 and D_p +
   H_p → 0.
3. `moment_decomposition`. **The moment decomposition.** For each fixed real p > 2, under (R), (E),
   (F) and uniformly bounded row energies, E|M_p − b_p − H_p − Z_p(S)| = o(1 + D_p + H_p). D_p and
   H_p may be unbounded.
4. `moment_laplace`. **The Laplace transform.** Under the same hypotheses, for each fixed real t >
   0, E exp(−t(M_p − b_p)) = exp(−t H_p − q² Σ_{i<j} (1 − exp(−2t|C_ij|^p/k))) + o(1). D_p and H_p
   may be unbounded.
5. `moment_in_probability`. **The moment in probability.** Under the same hypotheses, M_p → b_p in
   probability if and only if H_p → 0 and q² Σ_{i<j} min(1, |C_ij|^p/k) → 0.
6. `optima_attained`. **Both optima are attained.** Let E be a real n × d matrix with EᵀE = I, let
   the input law be white, and let the weights w_2, …, w_{m+1} be nonnegative. For 1 ≤ k ≤ n the
   shared loss attains its infimum J_q over the steps, and for each sample S with |S| = k the loss of
   S attains its infimum J_q(S). The Lean theorem says the same of the formulas of both losses for all
   natural numbers n, d, k, m and all sets S. The shared formula is a mean over samples for
   1 ≤ k ≤ n. The formula for a fixed S uses the given k, and it is the loss of a sample only if
   1 ≤ k ≤ n and |S| = k. For k = 0 both formulas give 0, and for k > n the shared one gives 0.
7. `limitOptimum_attained`. **The limit constant is a minimum.** For 0 < α < 1, m ≥ 2, w_2, …,
   w_{m+1} ≥ 0 and w_{m+1} > 0, the infimum B_m is attained.
8. `sharedOptimum_bounded_iff`. **Bounded shared loss.** For frames under (E), J_q stays bounded if
   and only if D_{2m} stays bounded.
9. `sharedOptimum_expansion`. **The shared optimum.** For frames under (E) with bounded D_{2m}, J_q
   = B_m + c (q²/k) Σ_{u≠v} L_uv + o(1).
10. `sampleOptimum_expansion`. **The optimum of one sample.** For frames under (E) with bounded
    D_{2m}, J_q(S) = B_m + c (1/k) Σ_{u,v∈S, u≠v} L_uv + o(1) in probability.
11. `tightness_criterion`. **Tightness.** For frames under (E) and p = 2m, three conditions are
    equivalent: J_q(S) is tight, Z_p(S) is tight, and lim_{t↓0} limsup q² Σ_{i<j} (1 −
    exp(−2t|C_ij|^p/k)) = 0.
12. `sampleOptimum_expansion_of_tight`. **The optimum of one sample under tightness.** For frames
    under (E), any one of the three conditions of `tightness_criterion` gives J_q(S) = B_m + c (1/k)
    Σ_{u,v∈S, u≠v} L_uv + o(1) in probability. D_{2m} may be unbounded.
13. `rare_pairs`. **Rare large pairs.** There are frames with α = 1/2 under (E) for which, with m =
    3, w_2 = w_3 = 0 and w_4 = 1, J_q(S) → 1/4 in probability while J_q → ∞. The same frames serve
    every choice of white input laws.
14. `sparse_restrictions_and_erased_frames`. **The complete result.** For one pair of sequences n, k
    this theorem states theorems 1 to 5 for every admissible sequence of matrices, and theorems 6 to
    12 for the frames, inputs and weights of every admissible sequence under (E), with the further
    hypotheses of each theorem inside its part.

Theorems 1 to 5 assume the conditions on `n`, `k` and `A` above. Theorems 8 to 12 assume those on `n`, `k`, `E`, `x`, `m`
and the weights. For frames (R), (F) and the bound on the row energies hold by themselves, so only (E) is assumed.
All limit statements are along the sequence of sizes, for fixed `p`, `t`, `m` and weights. They give no rate of
convergence.

## Layout

- `Challenge.lean`, `Solution.lean`, `comparator.json`: the compared statements, the library that
  proves them, and the comparator configuration.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Defs.lean`: the definitions, the same as in
  `Challenge.lean`.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Spectral.lean`: spectral sums as sums over
  eigenvalues, and integrals against the empirical measure.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Semicircle.lean`: integrals against the
  semicircle law, its mass, mean and variance.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Semimom.lean`: the moments of the semicircle
  law and their recursion.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Trace.lean`: eigenbases, trace inequalities
  from convexity, and the coupling of two spectra.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Powers.lean`: sums of absolute powers of
  eigenvalues and their perturbation bounds.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Psd.lean`: trace powers of positive
  semidefinite matrices, square roots, and matrices of small rank.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Pad.lean`: principal submatrices with zero
  padding, bounds for rows and entries.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Bern.lean`: independent selectors and the
  variance bound by deletions.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Fixed.lean`: averages over subsets of a fixed
  size, and the comparison with independent selectors.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Rosenthal.lean`: trace powers of random sums
  of rank-one matrices.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Master.lean`: even trace powers of a random
  principal submatrix.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Layer.lean`: powers as integrals over levels.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/RestrictReal.lean`: the restriction bound at
  one level.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/RestrictMain.lean`: the restriction bound
  (13) for real orders `p > 2`.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Trunc.lean`: truncation of a matrix at a
  level.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Close.lean`: transfer of (R), (E), (F) and of
  spectral averages between close matrices.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Vertex.lean`: averages over sampled vertices,
  bounded and null sequences.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Walk.lean`: the change of a power when one
  sampled vertex is deleted.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Reduced.lean`: matrices with bounded scales,
  and the moments of their samples.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Fluct.lean`: variances of the diagonal
  entries of a power, and sums for the other entries.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Means.lean`: conditional means of the entries
  of a power.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Limits.lean`: the recursion for the diagonal
  entries of all powers.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Bulk.lean`: the semicircle limit of the power
  traces for independent selectors.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Size.lean`: the semicircle limit for the
  fixed sample size.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Suff.lean`: the conditions (R), (E), (F) give
  the semicircle limit.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Inverse.lean`: the averages of the samples as
  an inverse of the restriction.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Fourth.lean`: the exact mean fourth power
  trace of a sample.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Necc.lean`: the semicircle limit gives (R),
  (E), (F), and the criterion.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/MomentFwd.lean`: convergence of the expected
  moment, passed back to the matrix.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/MomentCrit.lean`: the criterion for the
  expected moment.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/PertAdd.lean`: spectral sums after adding a
  matrix of small rank.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Graph.lean`: sparse graphs of large entries
  and their sampled degrees.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Match.lean`: matrices with at most one
  nonzero entry in each row, and isolated edges.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/SpecPart.lean`: the large part of the
  spectrum in a sample, written with a Gram matrix.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/SpecNoise.lean`: the sampled Gram matrix is
  close to its mean.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/SpecMain.lean`: removal of rare indices from
  the sampled large part.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Order.lean`: relations between sequences used
  for error terms.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/SepSpec.lean`: the large spectral part along
  a sequence.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/SepEntry.lean`: the entries along a sequence.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Separate.lean`: the sample as a sum of a
  bounded part and exceptional parts.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/SepMain.lean`: the error of the separation
  for one sample.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/SepMean.lean`: the separation in the mean.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Decomp.lean`: the moment decomposition (2).
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Edges.lean`: the probability that no marked
  edge is sampled.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/EdgeSum.lean`: the probability that a sample
  of fixed size contains no marked pair.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/EntryLap.lean`: the Laplace transform of the
  sampled entry power.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Laplace.lean`: comparison of the transforms
  of the moment and of the entry power.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/LapMain.lean`: the Laplace transform of the
  moment and convergence in probability, for `√q A`.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/ProbMain.lean`: the same two results in the
  notation of the statement.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/White.lean`: white input laws, and
  integrability of the squared errors.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Residual.lean`: the exit errors as spectral
  sums, and attainment of the optima.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Frames.lean`: the matrix `P - a I` of a
  frame, and (R) and (F) for it.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Coef.lean`: limits of polynomials through
  their coefficients, and the minimum `B_m`.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Det.lean`: losses of positive functionals,
  and the product of the normalized factors.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Shape.lean`: the limits of the steps for
  schedules of bounded loss.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Expand.lean`: upper and lower bounds for the
  loss along a sequence.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Near.lean`: the minimum of the loss for one
  functional close to the limit.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/FrameBase.lean`: the losses of a frame as
  losses of positive functionals.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Likely.lean`: events with probability tending
  to one.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/FrameNear.lean`: the functionals of a frame
  are close to the semicircle law.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/PosPow.lean`: powers of the positive part,
  and odd powers.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/FrameMain.lean`: spectral sums of the samples
  of a frame.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/FrameTop.lean`: the weighted top power of a
  sample with cut entries.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/FrameExp.lean`: the shared optimum of a
  frame.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Tight.lean`: tightness of the entry power
  through its Laplace transform.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/TightPos.lean`: the positive eigenvalues
  control the entries.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/FrameSample.lean`: the optimum of one sample,
  and the tightness criterion.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Examples.lean`: small examples for the tests.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Walsh.lean`: a frame family with small
  entries from Hadamard matrices.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Quantiles.lean`: matrices with quantiles of
  the semicircle law as eigenvalues, for the tests.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/RareFrame.lean`: the frames with one large
  pair.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/RareValue.lean`: the limit constant `1/4` of
  the example.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/RareMain.lean`: the two limits of the
  example.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Main.lean`: the fourteen compared theorems.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Sanity.lean`: tests of the definitions, and
  examples for the hypotheses of the compared theorems.
- `SemicircleCriterionSparseRandomPrincipalSubmatrices/Verify.lean`: the axiom report.
- `sources/`: the written statement and proof, and notes on how the Lean follows them.

## Relation to known results

The semicircle limit was known for random subsets of some structured families, such as incoherent dictionaries and binary
linear codes. These results give one direction for one family. The criterion here is for arbitrary
deterministic matrices with a vanishing share of sampled indices, and it has both directions. Writing the error of an iteration
as a spectral sum of a squared polynomial is standard, and so are norm bounds for random sums of matrices. The second moment
of a randomly erased tight frame and the passage from the error operator to the erased block were known too.
The package has its own proofs of the forms that it uses. The other works below treat other questions, among them
concentration of the spectrum of random principal submatrices, matrices with random entries, frames with a fixed share
or a small number of erasures, sums of free variables, and iterations with a growing number of steps. This package makes no claim that the
theorems are new. The paper by Hanke was not read, and of the paper by Girko, Kirsch and
Kutzelnigg and the book by Girko only the zbMATH summary or review was read.

## Prior Work and Antecedents

- Tyler B. Hughes, *The repeated-basis exception to the moment criterion for shared residual
  decoding*, finding "The repeated-basis exception to the moment criterion for shared residual decoding" (not published) of the same
  author. The same recovery iteration when the size-biased number of erased coordinates converges in
  law. Here this number tends to infinity and its share of all coordinates tends to zero. Its
  spectral formula writes the loss through the spectrum of the erased block. The supporting theorems
  `exitError_eq` and `gram_block` prove this identity for one erased set and every white input law.
- Tyler B. Hughes, *A universal correction for rare erasures in shared early-exit reconstruction*,
  finding "A universal correction for rare erasures in shared early-exit reconstruction" (not published) of the same author. The same
  recovery iteration with four steps and n = 2d. It characterizes bounded loss through the third
  moment of the size-biased number of erased coordinates. Here this number tends to infinity. Its
  spectral formula writes the loss through the spectrum of the erased block. The supporting theorems
  `exitError_eq` and `gram_block` prove this identity for one erased set and every white input law.
- Shamgar Gurevich, Ronny Hadani, *The Statistical Restricted Isometry Property and the Wigner
  Semicircle Distribution of Incoherent Dictionaries*,
  [arXiv:0903.3627](https://arxiv.org/abs/0903.3627). For a disjoint union of incoherent orthonormal bases in complex prime dimension r, with coherence at most a fixed multiple of 1/√r and the number of bases tending to infinity, Gurevich and Hadani obtain the standard semicircle limit in probability for √(r/k)(G[S,S]−I). Here G is the Gram matrix and S is a uniform subset of size k on the scale r^(1−ε), with fixed 0<ε<1. The
  theorem `semicircle_criterion` extends the real case of this limit to arbitrary symmetric matrices
  with zero diagonal and adds the converse. The Lean files do not show that these dictionaries
  satisfy the conditions (R), (E) and (F).
- Chin Hei Chan, Maosheng Xiong, *Random Matrices from Linear Codes and the Convergence to Wigner's
  Semicircle Law*, [arXiv:1907.00323](https://arxiv.org/abs/1907.00323). Chan and Xiong obtain the standard semicircle limit in probability for √(r/k)(G[S,S]−I) for linear codes of length r and dual distance at least five. Here G is the Gram matrix of unit character vectors and S consists of k distinct uniformly sampled words, with k and r/k both tending to infinity. The
  theorem `semicircle_criterion` extends the case of binary codes to arbitrary symmetric matrices
  with zero diagonal and adds the converse. The Lean files do not show that these codes satisfy the
  conditions (R), (E) and (F).
- Sourav Chatterjee, Michel Ledoux, *An observation about submatrices*,
  [arXiv:0808.2521](https://arxiv.org/abs/0808.2521). This work shows that the spectral distribution
  of a random principal submatrix concentrates around its mean. It does not identify the mean.
- Ashish Khetan, Sewoong Oh, *Spectrum Estimation from a Few Entries*,
  [arXiv:1703.06327](https://arxiv.org/abs/1703.06327). Estimates Schatten norms of a matrix from
  sampled entries. No limiting spectral law of a principal submatrix is stated.
- Calvin Wooyoung Chin, *Necessary and Sufficient Conditions for Convergence to the Semicircle
  Distribution*, [arXiv:2105.09519](https://arxiv.org/abs/2105.09519). This work is a criterion
  with row variances for symmetric random matrices with independent entries. Here the matrix is
  deterministic and only the index set is random.
- T. Krajewski, A. Tanasa, D. L. Vu, *Wigner law for matrices with dependent entries - a
  perturbative approach*, [arXiv:1609.01873](https://arxiv.org/abs/1609.01873). A semicircle law for
  random matrices with dependent entries under conditions on their joint cumulants.
- Riccardo Catalano, Michael Fleermann, Werner Kirsch, *Random Band and Block Matrices with
  Correlated Entries*, [arXiv:2202.04707](https://arxiv.org/abs/2202.04707). Semicircle laws for
  random band and block matrices with correlated entries.
- V. Girko, W. Kirsch, A. Kutzelnigg, *A necessary and sufficient condition for the semicircle law*,
  [doi:10.1515/rose.1994.2.2.195](https://doi.org/10.1515/rose.1994.2.2.195). Connects a semicircle
  law with the Lindeberg condition. Only the zbMATH summary was read.
- V. L. Girko, *Theory of random determinants*,
  [doi:10.1007/978-94-009-1858-0](https://doi.org/10.1007/978-94-009-1858-0). A book with limit
  theorems for random matrices with independent elements. Only the zbMATH review was read.
- Hari Bercovici, Vittorino Pata, *Stable laws and domains of attraction in free probability
  theory*, [arXiv:math/9905206](https://arxiv.org/abs/math/9905206). Limit laws of sums of free
  random variables, with the semicircle law among them. The paper has an appendix by Philippe Biane.
- Makoto Maejima, Noriyoshi Sakuma, *Rates of convergence in the free central limit theorem*,
  [arXiv:2210.05516](https://arxiv.org/abs/2210.05516). Speed of convergence of free sums to the
  semicircle law.
- Bhaswar B. Bhattacharya, Somabha Mukherjee, Sumit Mukherjee, *Asymptotic Distribution of Bernoulli
  Quadratic Forms*, [arXiv:1912.12276](https://arxiv.org/abs/1912.12276). Sparse limit laws for the
  number of edges of a graph between independently selected vertices. One corollary
  characterizes Poisson limits. The Lean files state no limit law of this kind.
- Marius Junge, Quanhua Xu, *Noncommutative Burkholder/Rosenthal inequalities II: applications*,
  [arXiv:0705.1952](https://arxiv.org/abs/0705.1952). This work bounds the norms of centered sums
  of independent noncommutative random variables for finite orders p ≥ 2. The supporting theorem
  `rosenthal_centered` is a case of such a bound, for even integer powers and rank-one matrices with
  independent selectors of probability at most 1/2. It has a proof of its own.
- Marina Haikin, Ram Zamir, Matan Gavish, *Frame Moments and Welch Bound with Erasures*,
  [arXiv:1801.04548](https://arxiv.org/abs/1801.04548). This work bounds the moments of randomly
  erased frames through order four, with equality at order two for uniform tight frames. The
  supporting theorems `mean_sq_sample` and `rowEnergy_frameArray` compute the centered second moment
  for these frames at a fixed number of erased coordinates, with a proof of their own.
- Marina Haikin, *Analog Coding Frame-work*, [arXiv:1809.07315](https://arxiv.org/abs/1809.07315).
  This work bounds the moments of randomly erased frames through order four, with equality at
  order two for uniform tight frames. The supporting theorems `mean_sq_sample` and
  `rowEnergy_frameArray` compute the centered second moment for these frames at a fixed number of
  erased coordinates, with a proof of their own.
- Marina Haikin, Ram Zamir, *Moments of Subsets of General Equiangular Tight Frames*,
  [arXiv:2107.00888](https://arxiv.org/abs/2107.00888). Expands the moments of random subsets of
  equiangular tight frames by the number of distinct indices. It lists the second moment among the
  first ones. The supporting theorems `mean_sq_sample` and `rowEnergy_frameArray` compute the
  centered second moment for these frames at a fixed number of erased coordinates, with a proof of
  their own.
- Marina Haikin, Ram Zamir, Matan Gavish, *Random Subsets of Structured Deterministic Frames have
  MANOVA Spectra*, [doi:10.1073/pnas.1700203114](https://doi.org/10.1073/pnas.1700203114). Numerical
  evidence for a common limiting spectrum of random subsets of structured frames, when a fixed share
  of the vectors is kept. The arXiv version is arXiv:1701.01211.
- Marina Haikin, Matan Gavish, Dustin G. Mixon, Ram Zamir, *Asymptotic Frame Theory for Analog
  Coding*, [arXiv:2108.12618](https://arxiv.org/abs/2108.12618). A survey of frames for coding with
  erasures and of the spectra of their random subsets. It computes the expected second moment of a
  random subset of a unit norm tight frame. Its Theorem 10.1 bounds the moments of orders two, three
  and four of a random subset of a unit norm frame from below, with equality at order two exactly
  for tight frames. The supporting theorems `mean_sq_sample` and `rowEnergy_frameArray` compute the
  centered second moment for real tight frames of this kind at a fixed number of erased coordinates,
  with a proof of their own.
- Dmitriy Kunisky, *Generic MANOVA limit theorems for products of projections*,
  [arXiv:2301.09543](https://arxiv.org/abs/2301.09543). Limit theorems for the spectrum of a product
  of two projections, one of them random with a fixed density. Here the density tends to zero.
- Mark Magsino, Dustin G. Mixon, Hans Parshall, *Kesten-McKay law for random subensembles of Paley
  equiangular tight frames*, [arXiv:1905.04360](https://arxiv.org/abs/1905.04360). The limiting
  spectral law of random subensembles of Paley frames for a fixed selection probability.
- Yitzchak Shmalo, *Sharp erasure Welch bounds of orders five and six*,
  [doi:10.5281/zenodo.25690762](https://doi.org/10.5281/zenodo.25690762). Exact formulas for the
  fifth and sixth moments of randomly erased unit norm tight frames, and lower bounds.
- Yitzchak Shmalo, *Which tight frames have random subframes with the MANOVA spectrum*,
  [doi:10.5281/zenodo.25690616](https://doi.org/10.5281/zenodo.25690616). For unit norm tight frames of n vectors in dimension d with n→∞ and d/n→γ in (0,1), keep vectors independently at a fixed Bernoulli rate in (0,1). Shmalo proves that the spectral distribution of Y = (d/n) times the kept frame operator converges in probability to the corresponding MANOVA law if and only if n⁻¹ times the sum of |⟨vᵢ,vⱼ⟩|⁴ over distinct ordered pairs tends to zero. Here the sampled share tends to zero, the limit is the semicircle
  law, and `semicircle_criterion` is for arbitrary symmetric matrices with zero diagonal.
- Luca Blanchi, *Optimality and Rigidity of the MANOVA Law for Random Subframes*, [Hexagon
  2612.09655](https://hexagonmath.org/abs/2612.09655). Extremal properties of the MANOVA law among
  the limiting spectra of random subframes of a fixed share.
- Bernhard G. Bodmann, Vern I. Paulsen, *Frames, Graphs and Erasures*,
  [arXiv:math/0406134](https://arxiv.org/abs/math/0406134). Compares frames by the largest operator
  norm of the error for a few erasures. It finds this norm as the largest eigenvalue of the erased
  block of the projection. The supporting theorem `gram_block` is an identity of this kind for every
  spectral sum, with a proof of its own.
- Dor Bank, Raja Giryes, *An ETF view of Dropout regularization*,
  [arXiv:1810.06049](https://arxiv.org/abs/1810.06049). Connects dropout in autoencoders with
  equiangular tight frames.
- Fabian Pedregosa, Damien Scieur, *Average-Case Acceleration Through Spectral Density Estimation*,
  [arXiv:2002.04756](https://arxiv.org/abs/2002.04756). This work writes the expected squared error of a
  gradient method on random quadratic problems as an integral of the squared residual polynomial
  against the expected spectral distribution. The supporting theorem `exitError_eq` is an identity
  of this kind for one erased set and a white input, with a proof of its own. The methods of the
  paper minimize one final error, not several exits with common steps.
- Leonardo Cunha, Gauthier Gidel, Fabian Pedregosa, Damien Scieur, Courtney Paquette, *Only Tails
  Matter: Average-Case Universality and Robustness in the Convex Regime*,
  [arXiv:2206.09901](https://arxiv.org/abs/2206.09901). This work writes the expected squared error
  of a first-order method on random quadratic problems as an integral of the squared residual
  polynomial against the expected spectral distribution. There the initial error is independent of
  the matrix, and its second moment matrix is a multiple of the identity. The supporting theorem
  `exitError_eq` is an identity of this kind for one erased set and every white input law, with a
  proof of its own. The work also gives average-case rates as the number of steps grows, for a
  prescribed tail of the spectrum. Here the number of steps is fixed.
- Martin Hanke, *Accelerated Landweber iterations for the solution of ill-posed equations*,
  [doi:10.1007/BF01385727](https://doi.org/10.1007/BF01385727). Convergence orders of iterations
  with polynomial residuals for ill-posed equations. The paper was not read. It is described from
  its citation in the paper by Wolfgang Erb.
- Wolfgang Erb, *Accelerated Landweber methods based on co-dilated orthogonal polynomials*,
  [doi:10.1007/s11075-014-9842-z](https://doi.org/10.1007/s11075-014-9842-z). The introduction
  writes the error of the Landweber iteration with a constant step as a residual polynomial of the
  operator applied to the solution. The supporting theorem `recovery_eq` is an identity of this kind
  for the recovery iteration with arbitrary steps, with a proof of its own. The paper changes a
  recurrence of residual polynomials to improve the decay of the error for ill-posed equations as
  the number of steps grows. The arXiv version, arXiv:1206.1950, was read.
- Fabian Pedregosa, *On the Link Between Optimization and Polynomials, Part 4*, [web
  page](https://fa.bianp.net/blog/2021/no-momentum/). This page shows that gradient steps with
  chosen step sizes multiply the first error by a product of linear factors in the matrix, one for
  each step. The supporting theorem `recovery_eq` is an identity of this kind for the recovery
  iteration, with a proof of its own. The page matches these factors with a Chebyshev polynomial.
  This controls the last error on an interval and not several exits under one random spectrum.
- Chin-Hei Chan, Mao-Sheng Xiong, *[Spectral distribution of random matrices from mutually unbiased bases](https://arxiv.org/abs/1912.10031)*. The abstract describes a Marchenko–Pastur law for samples from mutually unbiased bases. Only the abstract was read.
- Luca Blanchi, *[The Log-Determinant Deficit of Random Subframes](https://hexagonmath.org/abs/2612.09656)*. The abstract compares expected log determinants for uniform subframes. Only the abstract was read.

Two related Lean packages share no code with this one. *Formalizing the Semicircle Law in Lean* by Haoyan Jiang, Richard Oh,
Fred Rajasekaran, Kiran Sun and Paul Yoon ([repository](https://github.com/FredRaj3/SemicircleLaw)) aims at Wigner's
semicircle law for random matrices with independent entries. *FramesLean: machine-checked results on frames* by Ethan Hendren
([doi:10.5281/zenodo.24987008](https://doi.org/10.5281/zenodo.24987008)) treats the least minors of Parseval frames.

## Verification

```sh
lake build SemicircleCriterionSparseRandomPrincipalSubmatrices Solution
lake env lean SemicircleCriterionSparseRandomPrincipalSubmatrices/Verify.lean
```

Companion archive page:
https://mathdiscoveries.org/results/when-sparse-principal-submatrices-obey-semicircle-law

## Reading the archived notes

These notes clarify the numbered restatements and comparisons in the original search log.

- Restatement A (Free probability & random matrix compressions) uses the squared normalized Hilbert–Schmidt norm n⁻¹ tr(A²).
- Restatement B (Numerical linear algebra, polynomial optimization & erased Parseval frames) requires m+1 updates with m≥2. The white input has mean zero and identity covariance and is independent of the erased set.
- C10 (The Statistical Restricted Isometry Property and the Wigner Semicircle Distribution of Incoherent Dictionaries) and C11 also clarify the Incoherent dictionaries and Binary codes entries in sources/litsearch.md. For a disjoint union of incoherent orthonormal bases in complex prime dimension r, with coherence at most a fixed multiple of 1/√r and the number of bases tending to infinity, Gurevich and Hadani obtain the standard semicircle limit in probability for √(r/k)(G[S,S]−I). Here G is the Gram matrix and S is a uniform subset of size k on the scale r^(1−ε), with fixed 0<ε<1. Chan and Xiong obtain the standard semicircle limit in probability for √(r/k)(G[S,S]−I) for linear codes of length r and dual distance at least five. Here G is the Gram matrix of unit character vectors and S consists of k distinct uniformly sampled words, with k and r/k both tending to infinity.
- C13, Generic MANOVA limit theorems for products of projections. For the tight frame specialization of the MANOVA limit, Kunisky requires condition (10) of Theorem 1.9 and independent Bernoulli selectors at a fixed rate in (0,1). In particular the frame hypothesis includes control of all fixed orders of the centered Gram entries, with one constant C>0 in (10).
- C15, Sharp erasure Welch bounds of orders five and six, uses Theorems 1.1, 1.3 and 6.3. The sharp sixth-order bound of Theorem 1.3 assumes d≥2 and n≥2d.

Page references for the copies used here follow the printed numbering unless otherwise indicated.

| Search entry | Location |
| --- | --- |
| C2, Spectrum Estimation from a Few Entries | Theorem 1, p. 11 |
| C3, Asymptotic Distribution of Bernoulli Quadratic Forms | Theorems 1.1 and 1.2, pp. 4 and 6 |
| C8, Random Band and Block Matrices with Correlated Entries | Theorems 1 and 16, pp. 4 and 19 |
| C13, Generic MANOVA limit theorems for products of projections | Theorems 1.7 and 1.9, pp. 3–4 |
| C14, Kesten-McKay law for random subensembles of Paley equiangular tight frames | Theorem 1, p. 3 |
| C17, Optimality and Rigidity of the MANOVA Law for Random Subframes | Theorems 1 and 2, p. 2, and Theorem 5, p. 8 |
| C22, Asymptotic Frame Theory for Analog Coding | Proposition 1, printed p. 31 (PDF p. 35), and formula (7.13) for the second moment, printed p. 57 (PDF p. 61) |
| C23, Analog Coding Frame-work | Theorem 4.1, statement p. 51 and proof beginning on p. 52 |
| C25, Only Tails Matter: Average-Case Universality and Robustness in the Convex Regime | Theorem 2.5 for the squared error, p. 3, and Theorems 4.2 and 4.6, pp. 5–6 |
| C30, Frames, Graphs and Erasures | Proposition 3.4, p. 5, and Theorem 5.3 for the worst-case application |

In sources/lean-proof.md the comparison in `exists_size` concerns nonnegative observables. For `noise_dom` the Gram matrix on k columns is the mean of the smaller Gram sums **multiplied by k/l** over subsets of l columns, 0<l≤k. In `size_sandwich` the Bernoulli selector rates are near q and the bounds on the fixed-size expectation have additive errors that tend to zero. The estimate `entry_le_pp` gives Po ≥ |Cᵢₗ|ᵖ/k for a sampled entry, and the error scale in `mean_err` is 1+D₂ₘ. In the Walsh example in sources/proof.md only the nonzero entries of C in the two Walsh rectangles have square 1/(4hq). Both diagonal subblocks vanish.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.

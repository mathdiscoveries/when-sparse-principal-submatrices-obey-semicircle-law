# Prior work

What earlier work gives, and where the search looked. No theorem of any of these works is assumed in the
Lean. The searches ran on December 31, 2026 in arXiv, Hexagon, DataCite, OEIS, zbMATH, Google Scholar and
CORE. OpenAlex was not searched.

## Special cases of the weak limit

- **Incoherent dictionaries.** Gurevich and Hadani, "The Statistical Restricted Isometry Property and the
  Wigner Semicircle Distribution of Incoherent Dictionaries" (arXiv:0903.3627), Theorem 0.5: `√(r/k) (G - I)`
  has the semicircle limit in probability, where `G` is the Gram matrix of `k = r^(1-ε)` vectors, with a fixed
  `0 < ε < 1`, chosen uniformly at random from a disjoint union of orthonormal bases in dimension `r`, for
  primes `r → ∞`. The inner products of distinct vectors are at most a fixed multiple of `1/√r`, and the number
  of bases has to tend to infinity. Its real case is a family with (R), (E) and (F).
- **Binary codes.** Chan and Xiong, "Random Matrices from Linear Codes and the Convergence to Wigner's
  Semicircle Law" (arXiv:1907.00323), Theorem 1: `√(r/p) (G - I)` has the semicircle limit in
  probability, where `G` is the normalized Gram matrix of `p` distinct words chosen uniformly at random from a
  linear code of length `r` with dual distance at least five, and `p` and `r/p` tend to infinity. For binary
  codes this is again a family with (R), (E) and (F).

Both give the direction from the conditions to the limit for one family. Neither has the converse for
arbitrary matrices, or the contributions of large entries and large eigenvalues to the moments.

## Random submatrices and semicircle laws

- "An Observation About Submatrices" (arXiv:0808.2521), Theorem 1: the spectral distribution of a random
  principal submatrix concentrates around its mean. It does not identify the mean.
- "Spectrum Estimation from a Few Entries" (arXiv:1703.06327): estimates of Schatten norms from sampled
  entries.
- "Necessary and Sufficient Conditions for Convergence to the Semicircle Distribution" (arXiv:2105.09519),
  Theorem 1.6: a criterion with row variances for matrices with independent entries.
- "Wigner law for matrices with dependent entries - a perturbative approach" (arXiv:1609.01873) and "Random
  Band and Block Matrices with Correlated Entries" (arXiv:2202.04707): semicircle laws under conditions on
  cumulants or correlations.
- "A necessary and sufficient condition for the semicircle law" (doi:10.1515/rose.1994.2.2.195) and "Theory
  of random determinants" (doi:10.1007/978-94-009-1858-0): only the zbMATH summary of the first and the
  zbMATH review of the second were read. The first connects a semicircle law with the Lindeberg condition,
  and the review of the second describes limits for matrices with independent elements.
- "Stable laws and domains of attraction in free probability theory" (arXiv:math/9905206) and "Rates of
  convergence in the free central limit theorem" (arXiv:2210.05516): the semicircle law as a limit of free
  sums.

## Tools for sums and counts

- "Asymptotic Distribution of Bernoulli Quadratic Forms" (arXiv:1912.12276): sparse limits for the number of
  sampled edges of a graph with independent vertex selectors.
- "Noncommutative Burkholder/Rosenthal inequalities II: applications" (arXiv:0705.1952): norm bounds for sums
  of independent random variables in noncommutative `L_p` spaces.

## Random subsets of frames

These works treat samples that are a fixed share of the frame, where the limit is not a semicircle law, or
finite moment identities: "Frame Moments and Welch Bound with Erasures" (arXiv:1801.04548), "Generic MANOVA
limit theorems for products of projections" (arXiv:2301.09543), "Kesten-McKay law for random subensembles of
Paley equiangular tight frames" (arXiv:1905.04360), "Moments of Subsets of General Equiangular Tight Frames"
(arXiv:2107.00888), "Random Subsets of Structured Deterministic Frames have MANOVA Spectra"
(arXiv:1701.01211), "Asymptotic Frame Theory for Analog Coding" (arXiv:2108.12618), "Analog Coding
Frame-work" (arXiv:1809.07315), "Sharp erasure Welch bounds of orders five and six"
(doi:10.5281/zenodo.25690762), "Which tight frames have random subframes with the MANOVA spectrum"
(doi:10.5281/zenodo.25690616) and "Optimality and Rigidity of the MANOVA Law for Random Subframes" (Hexagon
2612.09655). Theorem 1.1 of "Which tight frames have random subframes with the MANOVA spectrum" is a criterion in
both directions for unit norm tight frames of `n` vectors in dimension `d` with `d/n → γ` in `(0,1)`, when every
vector is kept independently with a fixed probability in `(0,1)`. "Frames, Graphs and
Erasures" (arXiv:math/0406134) bounds the worst error for a few erasures. The proof of its Theorem 5.3 finds the
norm of the error as the largest eigenvalue of the erased block of the projection, and `gram_block` proves such an
identity for every spectral sum. The second moment of a random subset of a unit norm tight frame is computed in "Frame
Moments and Welch Bound with Erasures", "Analog Coding Frame-work" and "Asymptotic Frame Theory for Analog Coding"
(formula (7.13)), and "Moments of Subsets of General Equiangular Tight Frames" lists it for equiangular tight frames
(p. 3). `mean_sq_sample` and `rowEnergy_frameArray` prove its centered form for a fixed number of erased
coordinates. "An ETF view of Dropout regularization"
(arXiv:1810.06049) connects dropout in autoencoders with such frames.

## Step sizes and polynomials

- "Average-Case Acceleration Through Spectral Density Estimation" (arXiv:2002.04756) and "Only Tails Matter:
  Average-Case Universality and Robustness in the Convex Regime" (arXiv:2206.09901): the expected
  squared error of one final iterate as an integral of the squared residual polynomial (Theorem 2.1 of the first
  and Theorem 2.5 of the second). `exitError_eq` proves an identity of this kind for one erased set.
- "Accelerated Landweber methods based on co-dilated orthogonal polynomials" (arXiv:1206.1950), which also
  describes "Accelerated Landweber iterations for the solution of ill-posed equations"
  (doi:10.1007/BF01385727). The latter was not read itself. Formula (4) of the first writes the error of the
  Landweber iteration with a constant step as a residual polynomial of the operator applied to the solution.
- "On the Link Between Optimization and Polynomials, Part 4" (https://fa.bianp.net/blog/2021/no-momentum/):
  the error after gradient steps as a product of linear factors in the matrix applied to the first error, and step
  sizes from the roots of a shifted Chebyshev polynomial. `recovery_eq` proves such a factorization for the
  recovery iteration.

None of these optimizes one list of steps for several exits under random erasures.

## Earlier results of the same author

Two results of December 27, 2026 treat the same recovery iteration, with one list of steps for several exits:
"The repeated-basis exception to the moment criterion for shared residual decoding" and "A universal correction
for rare erasures in shared early-exit reconstruction". There the size-biased number of erased coordinates has a
limit law or bounded moments. Here the number of erased coordinates tends to infinity and their share tends to
zero. The formula that writes the loss through the spectrum of the erased block is the same.

## What the searches did not find

The searches found no criterion for arbitrary deterministic matrices with a vanishing sampling fraction, no
decomposition of the higher moments into the parts `H_p` and `Z_p(S)`, and no expansion of the optimal loss
with several exits for erased frames.

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Sparse principal submatrices and erased frames: definitions

The definitions of `Challenge.lean`, word for word.
-/

@[expose] public section

noncomputable section

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open MeasureTheory Filter Topology Matrix
open scoped ENNReal BoundedContinuousFunction

/-! ## Averages over the uniform `k`-subset

The definitions accept all natural numbers `k` and `n` and all sets `S`. The mean and the probability over
the uniform `k`-subset have this meaning for `0 ≤ k ≤ n`, and for `k > n` both formulas give `0`. The
normalized losses have their sampling meaning for `1 ≤ k ≤ n`, and the loss of a fixed set `S` if also
`|S| = k`. Division by zero in `ℝ` gives `0`. `IsSampling` contains `1 ≤ k ≤ n`. -/

/-- `q = k / n`, the fraction of the indices that is sampled. -/
def frac (k n : ℕ) : ℝ := (k : ℝ) / n

/-- The expectation of `f S` for a uniformly random subset `S` of `{1, …, n}` with exactly `k`
elements, `k ≤ n`: the plain average over all such subsets. For `k > n` there are none, and the value is
`0`. -/
def sampleMean {n : ℕ} (k : ℕ) (f : Finset (Fin n) → ℝ) : ℝ :=
  (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, f S) / n.choose k

/-- The probability that a uniformly random subset with exactly `k` elements, `k ≤ n`, belongs to `B`. For
`k > n` the value is `0`. -/
def sampleProb {n : ℕ} (k : ℕ) (B : Set (Finset (Fin n))) : ℝ := sampleMean k (B.indicator 1)

/-! ## The sampled matrix and its spectrum -/

/-- The row energy `r_i = ∑_l A_il²`. -/
def rowEnergy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ := ∑ l, A i l ^ 2

/-- `C = A / √q` for `q > 0`. For `q = 0` the value is `0`. -/
def scaled {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (√(frac k n))⁻¹ • A

/-- `X = √q A`. -/
def shrunk {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  √(frac k n) • A

/-- `Y = C[S, S]`, the principal submatrix of `C = A / √q` on the index set `S`. -/
def sampleMatrix {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :
    Matrix S S ℝ :=
  (scaled k A).submatrix Subtype.val Subtype.val

/-- The sum of `f λ` over the real eigenvalues `λ` of `T`, with multiplicity. They are the roots of the
characteristic polynomial. A real symmetric matrix of order `n` has exactly `n` of them, and then this
is the trace of `f(T)`. -/
def spectralSum {ι : Type} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℝ) (f : ℝ → ℝ) : ℝ :=
  (T.charpoly.roots.map f).sum

/-- `μ = k⁻¹ ∑_j δ_{λ_j(Y)}`, the empirical measure of the eigenvalues of `Y = C[S, S]`, with
multiplicity. For symmetric `A` and a set `S` with exactly `k ≥ 1` elements its total mass is `1`. -/
def empirical {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) : Measure ℝ :=
  (k : ℝ≥0∞)⁻¹ • ((sampleMatrix k A S).charpoly.roots.map Measure.dirac).sum

/-- The semicircle law `σ_s` with variance `s > 0`, given by the density `√((4 s - x²)₊) / (2 π s)`. The
square root of a negative number is `0` in Lean. For `s ≤ 0` this is the zero measure. -/
def semicircle (s : ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (√(4 * s - x ^ 2) / (2 * Real.pi * s))

/-! ## Powers of order `p` -/

/-- `M_p = ∫ |x|^p dμ`, for the sample `S`. -/
def sampleMoment {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ) (S : Finset (Fin n)) : ℝ :=
  ∫ x, |x| ^ p ∂empirical k A S

/-- `b_p = ∫ |x|^p dσ_s`. -/
def bulkMoment (s p : ℝ) : ℝ := ∫ x, |x| ^ p ∂semicircle s

/-- `D_p = (q² / k) ∑_{i, l} |C_il|^p`. -/
def entryPower {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ) : ℝ :=
  frac k n ^ 2 / k * ∑ i, ∑ l, |scaled k A i l| ^ p

/-- `H_p = k⁻¹ tr |X|^p`, the sum of `|λ|^p` over the eigenvalues `λ` of the symmetric matrix `X = √q A`,
divided by `k`. -/
def spectralPower {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ) : ℝ :=
  spectralSum (shrunk k A) (fun x => |x| ^ p) / k

/-- `Z_p(S) = k⁻¹ ∑_{i, l ∈ S} |C_il|^p`. -/
def sampleEntryPower {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ) (S : Finset (Fin n)) :
    ℝ :=
  (∑ i ∈ S, ∑ l ∈ S, |scaled k A i l| ^ p) / k

/-- `q² ∑_{i < l} (1 - exp (-2 t |C_il|^p / k))`. -/
def jumpExponent {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (p t : ℝ) : ℝ :=
  frac k n ^ 2 * ∑ i, ∑ l, if i < l then 1 - Real.exp (-2 * t * |scaled k A i l| ^ p / k) else 0

/-- `q² ∑_{i < l} min (1, |C_il|^p / k)`. -/
def truncatedMass {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ) : ℝ :=
  frac k n ^ 2 * ∑ i, ∑ l, if i < l then min 1 (|scaled k A i l| ^ p / k) else 0

/-! ## Sequences of matrices

The sizes `n j` and `k j` are sequences indexed by `j = 0, 1, 2, …`, and all limits are for `j → ∞`. -/

/-- The sample sizes: `1 ≤ k ≤ n`, `k → ∞` and `q = k / n → 0`. -/
structure IsSampling (n k : ℕ → ℕ) : Prop where
  one_le : ∀ j, 1 ≤ k j
  le : ∀ j, k j ≤ n j
  size : Tendsto k atTop atTop
  sparse : Tendsto (fun j => frac (k j) (n j)) atTop (𝓝 0)

/-- The matrices: each `A j` is symmetric with zero diagonal, and `n⁻¹ tr A² → s` with `s > 0`. -/
structure IsArray (n : ℕ → ℕ) (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (s : ℝ) : Prop where
  symm : ∀ j, (A j).IsSymm
  diag : ∀ j i, A j i i = 0
  pos : 0 < s
  trace : Tendsto (fun j => (A j * A j).trace / n j) atTop (𝓝 s)

/-- Condition (R): `n⁻¹ ∑_i |r_i - s| → 0`. -/
def RowCondition (n : ℕ → ℕ) (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (s : ℝ) : Prop :=
  Tendsto (fun j => (∑ i, |rowEnergy (A j) i - s|) / n j) atTop (𝓝 0)

/-- Condition (E): `n⁻¹ ∑_{i, l} A_il² 1{|A_il| > ε √q} → 0` for every `ε > 0`. -/
def EntryCondition (n k : ℕ → ℕ) (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun j =>
    (∑ i, ∑ l, if ε * √(frac (k j) (n j)) < |A j i l| then A j i l ^ 2 else 0) / n j) atTop (𝓝 0)

/-- Condition (F): `n⁻¹ ∑_i λ_i(A)² 1{|λ_i(A)| > ε / √q} → 0` for every `ε > 0`. -/
def SpectralCondition (n k : ℕ → ℕ) (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun j =>
    spectralSum (A j) (fun x => if ε / √(frac (k j) (n j)) < |x| then x ^ 2 else 0) / n j)
    atTop (𝓝 0)

/-- The row energies are uniformly bounded: `sup_{n, i} r_i < ∞`. -/
def RowsBounded (n : ℕ → ℕ) (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) : Prop :=
  ∃ K : ℝ, ∀ j i, rowEnergy (A j) i ≤ K

/-- A real sequence is `O(1)`. -/
def IsBoundedSeq (u : ℕ → ℝ) : Prop := ∃ K : ℝ, ∀ j, |u j| ≤ K

/-- `W j S` tends to the number `c` in probability, for `S` uniform among the `k j`-subsets. -/
def ConvergesInProb {n : ℕ → ℕ} (k : ℕ → ℕ) (W : ∀ j, Finset (Fin (n j)) → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun j => sampleProb (k j) {S | ε < |W j S - c|}) atTop (𝓝 0)

/-- `W j S` is tight, for `S` uniform among the `k j`-subsets:
`lim_{R → ∞} limsup_j P(W j S > R) = 0`. It is used for nonnegative `W`. -/
def IsTight {n : ℕ → ℕ} (k : ℕ → ℕ) (W : ∀ j, Finset (Fin (n j)) → ℝ) : Prop :=
  Tendsto (fun R : ℝ => limsup (fun j => sampleProb (k j) {S | R < W j S}) atTop) atTop (𝓝 0)

/-- `μ ⇒ σ_s` weakly in probability: for each bounded continuous real function `f` the integral
`∫ f dμ` tends to `∫ f dσ_s` in probability. -/
def WeakLimit (n k : ℕ → ℕ) (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (s : ℝ) : Prop :=
  ∀ f : ℝ →ᵇ ℝ, ConvergesInProb k (fun j S => ∫ x, f x ∂empirical (k j) (A j) S)
    (∫ x, f x ∂semicircle s)

/-- `lim_{t ↓ 0} limsup_j q² ∑_{i < l} (1 - exp (-2 t |C_il|^p / k)) = 0`. The inner upper limit is taken
in `[0, ∞]`. -/
def SmallJumps (n k : ℕ → ℕ) (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (p : ℝ) : Prop :=
  Tendsto (fun t : ℝ => limsup (fun j => ENNReal.ofReal (jumpExponent (k j) (A j) p t)) atTop)
    (𝓝[>] 0) (𝓝 0)

/-! ## Erased frames -/

/-- The frames: `E j` is a real `n × d` matrix with `1 ≤ d < n` and `Eᵀ E = I`, the projection
`P = E Eᵀ` has every diagonal entry equal to `a = d / n`, and `a → α` with `0 < α < 1`. -/
structure IsFrame (n d : ℕ → ℕ) (E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ) (α : ℝ) : Prop where
  one_le : ∀ j, 1 ≤ d j
  lt : ∀ j, d j < n j
  orthonormal : ∀ j, (E j)ᵀ * E j = 1
  diag : ∀ j i, (E j * (E j)ᵀ) i i = (d j : ℝ) / n j
  ratio : Tendsto (fun j => (d j : ℝ) / n j) atTop (𝓝 α)
  mem : α ∈ Set.Ioo (0 : ℝ) 1

/-- `A = P - a I` for `P = E Eᵀ` and `a = d / n`. -/
def frameArray {n d : ℕ} (E : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  E * Eᵀ - ((d : ℝ) / n) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- `ν` is the law of a centered random vector in `ℝ^d` with covariance `I_d`. -/
structure IsWhite {d : ℕ} (ν : Measure (Fin d → ℝ)) : Prop where
  prob : IsProbabilityMeasure ν
  sq : ∀ i, MemLp (fun x : Fin d → ℝ => x i) 2 ν
  mean : ∀ i, ∫ x, x i ∂ν = 0
  cov : ∀ i l, ∫ x, x i * x l ∂ν = if i = l then 1 else 0

/-- `M = diag (1{i ∉ S})`: the coordinates in `S` are erased. -/
def mask {n : ℕ} (S : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => if i ∈ S then 0 else 1

/-- The iterates `z_0 = 0` and `z_{i+1} = z_i + θ_i Eᵀ M (M E x - E z_i)`. -/
def recovery {n d : ℕ} (E : Matrix (Fin n) (Fin d) ℝ) (S : Finset (Fin n)) (θ : ℕ → ℝ)
    (x : Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => 0
  | i + 1 => recovery E S θ x i +
      θ i • (Eᵀ *ᵥ (mask S *ᵥ (mask S *ᵥ (E *ᵥ x) - E *ᵥ recovery E S θ x i)))

/-- `E_x ‖z_i - x‖²`, the mean squared Euclidean distance over the input `x` with law `ν`, for the fixed
sample `S`. -/
def exitError {n d : ℕ} (E : Matrix (Fin n) (Fin d) ℝ) (ν : Measure (Fin d → ℝ))
    (S : Finset (Fin n)) (θ : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∫ x, ∑ l, (recovery E S θ x i l - x l) ^ 2 ∂ν

/-- The loss of the fixed sample `S`: `∑_{i=2}^{m+1} w_i q^(1-i) E_x ‖z_i - x‖² / k`. Only the steps
`θ 0, …, θ m` enter. A sample has `|S| = k` with `1 ≤ k ≤ n`. The formula uses the given
`k` for every set `S`, also if `|S| ≠ k`, and it is `0` for `k = 0`. -/
def sampleLoss {n d : ℕ} (k : ℕ) (E : Matrix (Fin n) (Fin d) ℝ) (ν : Measure (Fin d → ℝ)) (m : ℕ)
    (w : ℕ → ℝ) (S : Finset (Fin n)) (θ : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 2 (m + 1), w i * frac k n ^ (1 - (i : ℤ)) * (exitError E ν S θ i / k)

/-- The shared loss `∑_{i=2}^{m+1} w_i q^(1-i) E ‖z_i - x‖² / k`, where the mean is over the uniform
`k`-subset `S` and an input `x` with law `ν` that is independent of `S`. Only the steps `θ 0, …, θ m`
enter, and they are the same for all samples. This is a mean loss for `1 ≤ k ≤ n`. For
`k = 0` and for `k > n` the formula is `0`. -/
def sharedLoss {n d : ℕ} (k : ℕ) (E : Matrix (Fin n) (Fin d) ℝ) (ν : Measure (Fin d → ℝ)) (m : ℕ)
    (w : ℕ → ℝ) (θ : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 2 (m + 1), w i * frac k n ^ (1 - (i : ℤ)) *
    (sampleMean k (fun S => exitError E ν S θ i) / k)

/-- `J_q(S)`: the infimum of the loss of the sample `S` over the steps, which may depend on `S`. As in
`sampleLoss`, `S` is a sample if `|S| = k` with `1 ≤ k ≤ n`. -/
def sampleOptimum {n d : ℕ} (k : ℕ) (E : Matrix (Fin n) (Fin d) ℝ) (ν : Measure (Fin d → ℝ)) (m : ℕ)
    (w : ℕ → ℝ) (S : Finset (Fin n)) : ℝ :=
  ⨅ θ : ℕ → ℝ, sampleLoss k E ν m w S θ

/-- `J_q`: the infimum of the shared loss over the steps. -/
def sharedOptimum {n d : ℕ} (k : ℕ) (E : Matrix (Fin n) (Fin d) ℝ) (ν : Measure (Fin d → ℝ)) (m : ℕ)
    (w : ℕ → ℝ) : ℝ :=
  ⨅ θ : ℕ → ℝ, sharedLoss k E ν m w θ

/-- `Q_i(y) = ∏_{b=1}^{i} (y - t_b)`. -/
def rootProduct (t : ℕ → ℝ) (i : ℕ) (y : ℝ) : ℝ := ∏ b ∈ Finset.Icc 1 i, (y - t b)

/-- `∑_{i=1}^{m} w_{i+1} α² (1 - α)^(-2i) ∫ Q_i² dσ_s` with `s = α (1 - α)`. Only `t 1, …, t m`
enter. -/
def limitLoss (α : ℝ) (m : ℕ) (w : ℕ → ℝ) (t : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 m, w (i + 1) * α ^ 2 / (1 - α) ^ (2 * i) *
    ∫ y, rootProduct t i y ^ 2 ∂semicircle (α * (1 - α))

/-- `B_m`: the infimum of `limitLoss` over the real numbers `t 1, …, t m`. -/
def limitOptimum (α : ℝ) (m : ℕ) (w : ℕ → ℝ) : ℝ := ⨅ t : ℕ → ℝ, limitLoss α m w t

/-- `L_uv = |C_uv|^(2m) (α² + |P_uv|²)` for `A = P - a I` and `C = A / √q`. -/
def pairLoss {n d : ℕ} (k : ℕ) (E : Matrix (Fin n) (Fin d) ℝ) (α : ℝ) (m : ℕ) (u v : Fin n) : ℝ :=
  |scaled k (frameArray E) u v| ^ (2 * m) * (α ^ 2 + |(E * Eᵀ) u v| ^ 2)

/-- `(q² / k) ∑_{u ≠ v} L_uv`, a sum over ordered pairs of distinct indices. -/
def meanPairLoss {n d : ℕ} (k : ℕ) (E : Matrix (Fin n) (Fin d) ℝ) (α : ℝ) (m : ℕ) : ℝ :=
  frac k n ^ 2 / k * ∑ u, ∑ v, if u = v then 0 else pairLoss k E α m u v

/-- `k⁻¹ ∑_{u, v ∈ S, u ≠ v} L_uv`, a sum over ordered pairs of distinct sampled indices. -/
def samplePairLoss {n d : ℕ} (k : ℕ) (E : Matrix (Fin n) (Fin d) ℝ) (α : ℝ) (m : ℕ)
    (S : Finset (Fin n)) : ℝ :=
  (∑ u ∈ S, ∑ v ∈ S, if u = v then 0 else pairLoss k E α m u v) / k

/-- The weights: `w_2, …, w_{m+1} ≥ 0` and `w_{m+1} > 0`, with `m ≥ 2`. -/
structure IsWeight (m : ℕ) (w : ℕ → ℝ) : Prop where
  two_le : 2 ≤ m
  nonneg : ∀ i ∈ Finset.Icc 2 (m + 1), 0 ≤ w i
  pos : 0 < w (m + 1)

/-- `c = w_{m+1} (1 - α)^(-2m)`. -/
def topFactor (α : ℝ) (m : ℕ) (w : ℕ → ℝ) : ℝ := w (m + 1) / (1 - α) ^ (2 * m)

end SemicircleCriterionSparseRandomPrincipalSubmatrices

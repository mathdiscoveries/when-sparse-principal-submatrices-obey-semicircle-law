/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Quantiles
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Walsh
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.White

/-!
# Small examples

The swap matrix of order two, and the frame of two equal vectors in dimension one. All quantities of the
definitions can be computed for them. They are used in the tests of `Sanity.lean`.
-/

@[expose] public section

noncomputable section

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open MeasureTheory ProbabilityTheory Filter Topology Matrix

/-- The matrix with zero diagonal and the two entries `1` off the diagonal. -/
def swap : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- The frame of the two vectors `1/√2, 1/√2` in dimension one. -/
def pairFrame : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ => (√2)⁻¹

theorem pairFrame_apply (i : Fin 2) (l : Fin 1) : pairFrame i l = (√2)⁻¹ := rfl

theorem swap_isHermitian : swap.IsHermitian := by
  ext i l; fin_cases i <;> fin_cases l <;> simp [swap]

theorem scaled_swap : scaled 2 swap = swap := scaled_self two_ne_zero _

theorem shrunk_swap : shrunk 2 swap = swap := by simp [shrunk, frac_self]

/-- The eigenvalues of `c` times the swap matrix are `c` and `-c`. -/
theorem spectralSum_smul_swap (c : ℝ) (f : ℝ → ℝ) : spectralSum (c • swap) f = f c + f (-c) := by
  have h : (c • swap).charpoly =
      (Polynomial.X - Polynomial.C c) * (Polynomial.X - Polynomial.C (-c)) := by
    rw [Matrix.charpoly_fin_two]
    simp only [swap, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, mul_zero, mul_one, add_zero, Polynomial.C_0, zero_mul, zero_sub, Polynomial.C_neg,
      Polynomial.C_mul]
    ring
  rw [spectralSum, h, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
    (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp

theorem spectralSum_swap (f : ℝ → ℝ) : spectralSum swap f = f 1 + f (-1) := by
  simpa using spectralSum_smul_swap 1 f

theorem sampleMean_one (f : Finset (Fin 2) → ℝ) : sampleMean 1 f = (f {0} + f {1}) / 2 := by
  have h : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
  have h1 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  rw [sampleMean, h, Finset.sum_pair h1]
  simp

/-- The full sample of the swap matrix. -/
theorem integral_empirical_swap (f : ℝ → ℝ) :
    ∫ x, f x ∂empirical 2 swap Finset.univ = (f 1 + f (-1)) / 2 := by
  rw [integral_empirical, spectralSum_sample_univ, scaled_swap, spectralSum_swap]
  norm_num

theorem empirical_zero : empirical 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) Finset.univ = Measure.dirac 0 := by
  have h : sampleMatrix 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) Finset.univ = 0 := by
    ext i l; simp [sampleMatrix, scaled]
  rw [empirical, h, Matrix.charpoly_zero]
  simp

/-- A bounded continuous function that vanishes at `0`. -/
def bump : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min 1 (x ^ 2)) (by fun_prop) 1 fun x => by
    rw [Real.norm_of_nonneg (by positivity)]; exact min_le_left _ _

theorem integral_bump_pos : 0 < ∫ x, bump x ∂semicircle 1 := by
  rw [integral_semicircle one_pos]
  refine mul_pos (div_pos two_pos Real.pi_pos) (intervalIntegral.integral_pos (by norm_num)
    ?_ (fun u _ => ?_) ⟨1 / 2, by norm_num, ?_⟩)
  · exact (Continuous.mul (by fun_prop) (bump.continuous.comp (by fun_prop))).continuousOn
  · exact mul_nonneg (Real.sqrt_nonneg _) (le_min zero_le_one (sq_nonneg _))
  · refine mul_pos (Real.sqrt_pos.2 (by norm_num)) (lt_min one_pos ?_)
    norm_num

/-! ## The iteration on the pair frame -/

/-- The part of the frame operator that is left after the erasure of `S`. -/
def kept (S : Finset (Fin 2)) : ℝ := ((if 0 ∈ S then 0 else 1) + if 1 ∈ S then 0 else 1) / 2

theorem kept_zero : kept {0} = 1 / 2 := by simp [kept]
theorem kept_one : kept {1} = 1 / 2 := by simp [kept]
theorem kept_univ : kept Finset.univ = 0 := by simp [kept]

/-- The error `z_i - x` after `i` steps is `-x` times the product of the factors `1 - θ_b c`, with `c = kept S`. -/
theorem recovery_pair (S : Finset (Fin 2)) (θ : ℕ → ℝ) (x : Fin 1 → ℝ) (i : ℕ) :
    recovery pairFrame S θ x i 0 - x 0 = -(∏ b ∈ Finset.range i, (1 - θ b * kept S)) * x 0 := by
  induction i with
  | zero => simp [recovery]
  | succ i ih =>
    have h : recovery pairFrame S θ x (i + 1) 0 = recovery pairFrame S θ x i 0 +
        θ i * (kept S * (x 0 - recovery pairFrame S θ x i 0)) := by
      have h2 := two_inv
      simp only [recovery, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_one, Matrix.transpose_apply, pairFrame_apply, mask,
        Matrix.diagonal_apply, Pi.sub_apply, kept]
      by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S <;>
        simp [h0, h1, -mul_eq_mul_left_iff]
      · linear_combination (θ i * (x 0 - recovery pairFrame S θ x i 0)) * h2
      · linear_combination (θ i * (x 0 - recovery pairFrame S θ x i 0)) * h2
      · linear_combination (2 * θ i * (x 0 - recovery pairFrame S θ x i 0)) * h2
    rw [Finset.prod_range_succ, h]
    linear_combination (1 - θ i * kept S) * ih

/-- The standard normal law in dimension one. -/
def gauss : Measure (Fin 1 → ℝ) := Measure.pi fun _ => gaussianReal 0 1

theorem gauss_isWhite : IsWhite gauss := isWhite_gaussian 1

theorem exitError_pair (S : Finset (Fin 2)) (θ : ℕ → ℝ) (i : ℕ) :
    exitError pairFrame gauss S θ i = (∏ b ∈ Finset.range i, (1 - θ b * kept S)) ^ 2 := by
  have h := gauss_isWhite.cov 0 0
  rw [ite_eq_left rfl] at h
  rw [exitError]
  simp only [Fin.sum_univ_one, recovery_pair]
  have h1 : ∀ x : Fin 1 → ℝ, (-(∏ b ∈ Finset.range i, (1 - θ b * kept S)) * x 0) ^ 2 =
      (∏ b ∈ Finset.range i, (1 - θ b * kept S)) ^ 2 * (x 0 * x 0) := fun x => by ring
  simp only [h1]
  rw [integral_const_mul, h, mul_one]

/-- Only the exit after two steps is paid. -/
theorem sampleLoss_pair (k : ℕ) (S : Finset (Fin 2)) (θ : ℕ → ℝ) :
    sampleLoss k pairFrame gauss 1 1 S θ =
      (frac k 2)⁻¹ * (((1 - θ 0 * kept S) * (1 - θ 1 * kept S)) ^ 2 / k) := by
  rw [sampleLoss]
  simp only [exitError_pair, Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton, Pi.one_apply,
    one_mul, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [_root_.zpow_neg]

theorem sharedLoss_pair (k : ℕ) (θ : ℕ → ℝ) : sharedLoss k pairFrame gauss 1 1 θ =
    (frac k 2)⁻¹ * (sampleMean k (fun S => ((1 - θ 0 * kept S) * (1 - θ 1 * kept S)) ^ 2) / k) := by
  rw [sharedLoss]
  simp only [exitError_pair, Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton, Pi.one_apply,
    one_mul, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [_root_.zpow_neg]

theorem frac_one_two : frac 1 2 = 1 / 2 := by norm_num [frac]

theorem frameArray_pair : frameArray pairFrame = (1 / 2 : ℝ) • swap := by
  have h2 := two_inv
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [frameArray, pairFrame, Matrix.mul_apply, swap, ← mul_inv]

theorem proj_pair (u v : Fin 2) : (pairFrame * pairFrameᵀ) u v = 1 / 2 := by
  simpa [pairFrame, Matrix.mul_apply] using two_inv

theorem pairLoss_pair : pairLoss 1 pairFrame (1 / 2) 1 0 1 = 1 / 4 ∧
    pairLoss 1 pairFrame (1 / 2) 1 1 0 = 1 / 4 := by
  have h : ∀ x : ℝ, |(√(1 / 2))⁻¹ * x| ^ (2 * 1) = 2 * x ^ 2 := fun x => by
    rw [mul_one, sq_abs, mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  constructor <;>
  · rw [pairLoss, proj_pair, scaled, frac_one_two, frameArray_pair, Matrix.smul_apply, smul_eq_mul, h]
    norm_num [swap, sq_abs]

end SemicircleCriterionSparseRandomPrincipalSubmatrices

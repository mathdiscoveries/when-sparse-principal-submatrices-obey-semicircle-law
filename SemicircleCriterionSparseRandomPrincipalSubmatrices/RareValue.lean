/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Residual
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Coef
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Spectral
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Semimom

/-!
# The limit constant at three roots

For `α = 1/2` and `m = 3` with weight `1` on the last exit and `0` on the others, the limit constant is `16` times the
least squared norm of a monic cubic polynomial under the semicircle law with variance `1/4`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Finset MeasureTheory Polynomial

/-- The squared norm of a monic cubic polynomial. -/
theorem cubic_norm (a b c : ℝ) : ∫ y, (y ^ 3 + a * y ^ 2 + b * y + c) ^ 2 ∂semicircle (1 / 4) =
    1 / 64 + ((b + 1 / 2) ^ 2 / 4 + (a / 4 + c) ^ 2 + a ^ 2 / 16) := by
  have hs : (0 : ℝ) < 1 / 4 := by norm_num
  set P : ℝ[X] := X ^ 6 + C (2 * a) * X ^ 5 + C (a ^ 2 + 2 * b) * X ^ 4 + C (2 * c + 2 * a * b) * X ^ 3 +
    C (b ^ 2 + 2 * a * c) * X ^ 2 + C (2 * b * c) * X + C (c ^ 2) with hP
  have h1 : ∀ y : ℝ, (y ^ 3 + a * y ^ 2 + b * y + c) ^ 2 = P.eval y := fun y => by
    simp only [hP, eval_add, eval_mul, eval_C, eval_pow, eval_X]; ring
  have h2 : P.natDegree < 7 := by
    have : P.natDegree ≤ 6 := by rw [hP]; compute_degree
    omega
  simp only [h1]
  rw [semi_poly' hs P h2]
  have m0 : smom (1 / 4) 0 = 1 := smom_zero hs
  have m1 : smom (1 / 4) 1 = 0 := smom_odd hs 0
  have m2 : smom (1 / 4) 2 = 1 / 4 := (smom_even hs 1).trans (by rw [catalan_one]; norm_num)
  have m3 : smom (1 / 4) 3 = 0 := smom_odd hs 1
  have m4 : smom (1 / 4) 4 = 1 / 8 := (smom_even hs 2).trans (by rw [catalan_two]; norm_num)
  have m5 : smom (1 / 4) 5 = 0 := smom_odd hs 2
  have m6 : smom (1 / 4) 6 = 5 / 64 := (smom_even hs 3).trans (by rw [catalan_three]; norm_num)
  simp only [sum_range_succ, sum_range_zero, m0, m1, m2, m3, m4, m5, m6, hP, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X,
    coeff_C]
  norm_num
  ring

theorem root_three (t : ℕ → ℝ) (y : ℝ) : rootProduct t 3 y = y ^ 3 + (-(t 1 + t 2 + t 3)) * y ^ 2 +
    (t 1 * t 2 + t 1 * t 3 + t 2 * t 3) * y + (-(t 1 * t 2 * t 3)) := by
  have h : Icc 1 3 = {1, 2, 3} := rfl
  rw [rootProduct, h, prod_insert (by simp), prod_insert (by simp), prod_singleton]
  ring

/-- **The limit constant is one quarter.** -/
theorem limitOptimum_quarter : limitOptimum (1 / 2) 3 (fun i => if i = 4 then 1 else 0) = 1 / 4 := by
  have h1 : ∀ t, limitLoss (1 / 2) 3 (fun i => if i = 4 then 1 else 0) t = 16 * ∫ y, rootProduct t 3 y ^ 2 ∂semicircle (1 / 4) := fun t => by
    have h : Icc 1 3 = {1, 2, 3} := rfl
    rw [limitLoss, h, sum_insert (by simp), sum_insert (by simp), sum_singleton]
    norm_num
  simp only [root_three, cubic_norm] at h1
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (1 : ℝ) / 2 := by rw [← mul_inv, Real.mul_self_sqrt zero_le_two, one_div]
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, limitLoss (1 / 2) 3 (fun i => if i = 4 then 1 else 0) t₀ = 1 / 4 :=
    ⟨fun i => if i = 1 then 0 else if i = 2 then (√2)⁻¹ else -(√2)⁻¹, by rw [h1]; norm_num [h2]⟩
  have h3 : ∀ t, 1 / 4 ≤ limitLoss (1 / 2) 3 (fun i => if i = 4 then 1 else 0) t := fun t => by
    rw [h1]
    have : 0 ≤ (t 1 * t 2 + t 1 * t 3 + t 2 * t 3 + 1 / 2) ^ 2 / 4 + (-(t 1 + t 2 + t 3) / 4 + -(t 1 * t 2 * t 3)) ^ 2 +
      (-(t 1 + t 2 + t 3)) ^ 2 / 16 := by positivity
    linarith
  exact (isLeast_of_attained ⟨t₀, fun t => ht₀.trans_le (h3 t)⟩).unique ⟨⟨t₀, ht₀⟩, Set.forall_mem_range.2 h3⟩

end SemicircleCriterionSparseRandomPrincipalSubmatrices

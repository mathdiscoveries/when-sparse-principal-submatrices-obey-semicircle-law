/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The semicircle law

Integrals against `σ_s` as integrals over `[-1, 1]` and over angles, the total mass, the mean and the
variance.
-/

@[expose] public section

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open MeasureTheory Filter Topology Set intervalIntegral

theorem integral_density {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) :
    ∫ x, √(4 * s - x ^ 2) / (2 * Real.pi * s) * f x =
      2 / Real.pi * ∫ u in (-1 : ℝ)..1, √(1 - u ^ 2) * f (2 * √s * u) := by
  have hc : 0 < 2 * √s := by positivity
  have h1 := Measure.integral_comp_mul_left
    (fun x => √(4 * s - x ^ 2) / (2 * Real.pi * s) * f x) (2 * √s)
  have h2 : ∀ u : ℝ, √(4 * s - (2 * √s * u) ^ 2) = 2 * √s * √(1 - u ^ 2) := fun u => by
    rw [show 4 * s - (2 * √s * u) ^ 2 = (2 * √s) ^ 2 * (1 - u ^ 2) by
      rw [mul_pow, mul_pow, Real.sq_sqrt hs.le]; ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hc.le]
  have h3 : ∫ u in (-1 : ℝ)..1, √(1 - u ^ 2) * f (2 * √s * u) =
      ∫ u, √(1 - u ^ 2) * f (2 * √s * u) := by
    rw [integral_of_le (by norm_num)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
    rw [Real.sqrt_eq_zero_of_nonpos, zero_mul]
    by_contra h
    have h4 : u ^ 2 < 1 := by linarith
    have h5 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one u).1 h4)
    exact hu ⟨h5.1, h5.2.le⟩
  rw [abs_of_pos (inv_pos.2 hc), smul_eq_mul] at h1
  have h4 : ∫ x, √(4 * s - x ^ 2) / (2 * Real.pi * s) * f x =
      2 * √s * ∫ u, √(4 * s - (2 * √s * u) ^ 2) / (2 * Real.pi * s) * f (2 * √s * u) := by
    rw [h1, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [h4, h3, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [h2]
  have h5 : √s * √s = s := Real.mul_self_sqrt hs.le
  have := Real.pi_pos
  field_simp
  linear_combination (√(1 - u ^ 2) * f (2 * √s * u)) * h5

/-- Integrals against `σ_s` in the variable `u = x / (2 √s)`. -/
theorem integral_semicircle {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) :
    ∫ x, f x ∂semicircle s =
      2 / Real.pi * ∫ u in (-1 : ℝ)..1, √(1 - u ^ 2) * f (2 * √s * u) := by
  rw [← integral_density hs, semicircle, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have := Real.pi_pos
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- The density has total mass one. -/
theorem isProbabilityMeasure_semicircle {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (semicircle s) := by
  have hpi := Real.pi_pos
  have h1 : Integrable fun x : ℝ => √(4 * s - x ^ 2) / (2 * Real.pi * s) := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.intro (isCompact_Icc (a := -(2 * √s)) (b := 2 * √s)) fun x hx => ?_)
    rw [Real.sqrt_eq_zero_of_nonpos, zero_div]
    by_contra h
    have h2 : x ^ 2 < (2 * √s) ^ 2 := by rw [mul_pow, Real.sq_sqrt hs.le]; linarith
    have h3 := abs_lt.1 (abs_lt_of_sq_lt_sq h2 (by positivity))
    exact hx ⟨h3.1.le, h3.2.le⟩
  constructor
  rw [semicircle, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun x => by positivity)]
  have h2 := integral_density hs fun _ => 1
  simp only [mul_one, integral_sqrt_one_sub_sq] at h2
  rw [h2]
  field_simp
  simp

/-- Integrals over `[-1, 1]` in the angle `θ` with `u = sin θ`. -/
theorem integral_sqrt_mul (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ u in (-1 : ℝ)..1, √(1 - u ^ 2) * f u =
      ∫ x in (-(Real.pi / 2))..(Real.pi / 2), Real.cos x ^ 2 * f (Real.sin x) := by
  have h := integral_comp_mul_deriv (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (g := fun u => √(1 - u ^ 2) * f u) (fun x _ => Real.hasDerivAt_sin x) Real.continuousOn_cos
    (by fun_prop)
  rw [Real.sin_neg, Real.sin_pi_div_two] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (by linarith [Real.pi_pos])] at hx
  have h1 := Real.cos_nonneg_of_mem_Icc hx
  simp only [Function.comp]
  rw [← Real.cos_sq', Real.sqrt_sq h1]
  ring

theorem integral_sqrt_mul_id : ∫ u in (-1 : ℝ)..1, √(1 - u ^ 2) * u = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -1) (b := 1) fun u : ℝ => √(1 - u ^ 2) * u
  simp only [neg_sq, mul_neg, neg_neg, intervalIntegral.integral_neg] at h
  linarith

theorem integral_sqrt_mul_sq : ∫ u in (-1 : ℝ)..1, √(1 - u ^ 2) * u ^ 2 = Real.pi / 8 := by
  rw [integral_sqrt_mul (fun u => u ^ 2) (by fun_prop)]
  have h := integral_sin_sq_mul_cos_sq (a := -(Real.pi / 2)) (b := Real.pi / 2)
  rw [show 4 * (Real.pi / 2) = (2 : ℕ) * Real.pi by push_cast; ring,
    show 4 * -(Real.pi / 2) = -((2 : ℕ) * Real.pi) by push_cast; ring, Real.sin_neg,
    Real.sin_nat_mul_pi] at h
  rw [intervalIntegral.integral_congr fun x _ => mul_comm (Real.cos x ^ 2) (Real.sin x ^ 2), h]
  ring

/-- `∫ (x - t)² dσ_s = s + t²`: the law `σ_s` has mean `0` and variance `s`. -/
theorem integral_sq_sub {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ∫ x, (x - t) ^ 2 ∂semicircle s = s + t ^ 2 := by
  rw [integral_semicircle hs]
  have hi : ∀ g : ℝ → ℝ, Continuous g → IntervalIntegrable g volume (-1) 1 :=
    fun g hg => hg.intervalIntegrable _ _
  have h1 : ∀ u : ℝ, √(1 - u ^ 2) * (2 * √s * u - t) ^ 2 =
      4 * s * (√(1 - u ^ 2) * u ^ 2) - 4 * √s * t * (√(1 - u ^ 2) * u) + t ^ 2 * √(1 - u ^ 2) :=
    fun u => by linear_combination (4 * √(1 - u ^ 2) * u ^ 2) * Real.sq_sqrt hs.le
  simp only [h1]
  rw [intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_sub (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sqrt_mul_sq, integral_sqrt_mul_id,
    integral_sqrt_one_sub_sq]
  have := Real.pi_pos
  field_simp
  ring

theorem bulkMoment_two {s : ℝ} (hs : 0 < s) : bulkMoment s 2 = s := by
  have h := integral_sq_sub hs 0
  rw [bulkMoment]
  simpa using h

end SemicircleCriterionSparseRandomPrincipalSubmatrices

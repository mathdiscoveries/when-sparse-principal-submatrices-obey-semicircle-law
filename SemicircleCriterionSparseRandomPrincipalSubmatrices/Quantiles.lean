/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Semicircle
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Spectral
public import Mathlib.Order.Hom.Set
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Matrices with the quantiles of the semicircle law as eigenvalues

Diagonal matrices whose entries are equally spaced quantiles of `σ_1`, sampled in full, have empirical
measures that converge to `σ_1`. This is an example for the definition `WeakLimit` that does not use the
semicircle criterion.
-/

@[expose] public section

noncomputable section

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open MeasureTheory Filter Topology Set intervalIntegral Matrix

/-! ## Averages over samples -/

theorem sampleMean_full {n : ℕ} (f : Finset (Fin n) → ℝ) : sampleMean n f = f Finset.univ := by
  have h : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    have := Finset.powersetCard_self (Finset.univ : Finset (Fin n))
    rwa [Finset.card_univ, Fintype.card_fin] at this
  rw [sampleMean, h]; simp

theorem sampleProb_full {n : ℕ} (B : Set (Finset (Fin n))) :
    sampleProb n B = B.indicator 1 Finset.univ := sampleMean_full _

theorem spectralSum_sample_univ {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (f : ℝ → ℝ) :
    spectralSum (sampleMatrix k A Finset.univ) f = spectralSum (scaled k A) f := by
  have h : sampleMatrix k A Finset.univ =
      Matrix.reindex (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
        (Equiv.subtypeUnivEquiv Finset.mem_univ).symm (scaled k A) := by
    ext i l; rfl
  rw [spectralSum, h, Matrix.charpoly_reindex, spectralSum]

theorem spectralSum_diagonal {n : ℕ} (a : Fin n → ℝ) (f : ℝ → ℝ) :
    spectralSum (Matrix.diagonal a) f = ∑ i, f (a i) := by
  rw [spectralSum, Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.X_sub_C_ne_zero _)]
  simp [Finset.sum, Function.comp_def]

theorem frac_self {n : ℕ} (hn : n ≠ 0) : frac n n = 1 := div_self (by exact_mod_cast hn)

theorem scaled_self {n : ℕ} (hn : n ≠ 0) (A : Matrix (Fin n) (Fin n) ℝ) : scaled n A = A := by
  simp [scaled, frac_self hn]

/-! ## The distribution function in the angle -/

/-- The mass that `σ_1` gives to `(-∞, 2 sin x]`, for an angle `x` between `-π/2` and `π/2`. -/
def angleMass (x : ℝ) : ℝ := (x + Real.sin x * Real.cos x) / Real.pi + 1 / 2

theorem angleMass_strictMono : StrictMono angleMass := by
  intro a b hab
  have h1 : Real.sin b * Real.cos b - Real.sin a * Real.cos a =
      Real.sin (b - a) * Real.cos (a + b) := by
    rw [Real.sin_sub, Real.cos_add]
    linear_combination (Real.sin a * Real.cos a) * Real.sin_sq_add_cos_sq b -
      (Real.sin b * Real.cos b) * Real.sin_sq_add_cos_sq a
  have h2 : |Real.sin (b - a)| < b - a := by
    rw [abs_lt]
    refine ⟨?_, Real.sin_lt (by linarith)⟩
    rcases lt_or_ge (b - a) Real.pi with h | h
    · linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith) h]
    · linarith [Real.neg_one_le_sin (b - a), Real.two_le_pi]
  have h3 : |Real.sin (b - a) * Real.cos (a + b)| ≤ |Real.sin (b - a)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have h4 := (abs_lt.1 (h3.trans_lt h2)).1
  unfold angleMass
  have h5 : a + Real.sin a * Real.cos a < b + Real.sin b * Real.cos b := by linarith
  have h6 := (div_lt_div_iff_of_pos_right Real.pi_pos).2 h5
  linarith

theorem angleMass_continuous : Continuous angleMass := by unfold angleMass; fun_prop

theorem angleMass_surjective : Function.Surjective angleMass := by
  have h : ∀ x : ℝ, |Real.sin x * Real.cos x| ≤ 1 := fun x => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one x)).trans (Real.abs_sin_le_one x)
  refine angleMass_continuous.surjective ?_ ?_
  · refine tendsto_atTop_add_const_right _ _ (Tendsto.atTop_div_const Real.pi_pos ?_)
    refine tendsto_atTop_mono (fun x => ?_) (tendsto_atTop_add_const_right _ (-1 : ℝ) tendsto_id)
    have := (abs_le.1 (h x)).1
    simp only [id]; linarith
  · refine tendsto_atBot_add_const_right _ _ (Tendsto.atBot_div_const Real.pi_pos ?_)
    refine tendsto_atBot_mono (fun x => ?_) (tendsto_atBot_add_const_right _ (1 : ℝ) tendsto_id)
    have := (abs_le.1 (h x)).2
    simp only [id]; linarith

/-- The angle at which the mass is `v`. -/
def massAngle : ℝ → ℝ :=
  (angleMass_strictMono.orderIsoOfSurjective angleMass angleMass_surjective).symm

theorem massAngle_continuous : Continuous massAngle := OrderIso.continuous _

theorem massAngle_angleMass (x : ℝ) : massAngle (angleMass x) = x :=
  (angleMass_strictMono.orderIsoOfSurjective angleMass angleMass_surjective).symm_apply_apply x

/-- The quantile of `σ_1` at level `v`. -/
def quantile (v : ℝ) : ℝ := 2 * Real.sin (massAngle v)

theorem quantile_continuous : Continuous quantile := by
  have := massAngle_continuous
  unfold quantile; fun_prop

theorem integral_quantile (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ x, f x ∂semicircle 1 = ∫ v in (0 : ℝ)..1, f (quantile v) := by
  have hd : ∀ x : ℝ, HasDerivAt angleMass (2 / Real.pi * Real.cos x ^ 2) x := fun x => by
    have h := (((hasDerivAt_id x).add ((Real.hasDerivAt_sin x).mul
      (Real.hasDerivAt_cos x))).div_const Real.pi).add_const (1 / 2)
    refine h.congr_deriv ?_
    have := Real.pi_pos
    field_simp
    linear_combination -Real.sin_sq_add_cos_sq x
  have h := integral_comp_mul_deriv (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (g := fun v => f (quantile v)) (fun x _ => hd x) (by fun_prop)
    (hf.comp quantile_continuous)
  have h0 : angleMass (-(Real.pi / 2)) = 0 := by
    have := Real.pi_pos
    simp only [angleMass, Real.cos_neg, Real.cos_pi_div_two]; field_simp; norm_num
  have h1 : angleMass (Real.pi / 2) = 1 := by
    have := Real.pi_pos
    simp only [angleMass, Real.cos_pi_div_two]; field_simp; ring
  rw [h0, h1] at h
  rw [← h, integral_semicircle one_pos, Real.sqrt_one, mul_one,
    integral_sqrt_mul (fun u => f (2 * u)) (by fun_prop), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [Function.comp, quantile, massAngle_angleMass]
  ring

/-- Averages of a continuous function over equally spaced points tend to its integral. -/
theorem tendsto_average (g : ℝ → ℝ) (hg : Continuous g) :
    Tendsto (fun j : ℕ => (∑ i ∈ Finset.range (j + 1), g (i / ((j + 1 : ℕ) : ℝ))) / ((j + 1 : ℕ) : ℝ))
      atTop (𝓝 (∫ v in (0 : ℝ)..1, g v)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (hg.continuousOn (s := Icc (0 : ℝ) 1)))
    (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun j hj => ?_⟩
  set K : ℝ := ((j + 1 : ℕ) : ℝ) with hK
  have hK0 : 0 < K := by positivity
  have hKδ : 1 / K < δ := by
    rw [div_lt_iff₀ hK0, ← div_lt_iff₀' hδ]
    refine hN.trans ?_
    rw [hK]; exact_mod_cast Nat.lt_succ_of_le hj
  have hs : ∫ v in (0 : ℝ)..1, g v =
      ∑ i ∈ Finset.range (j + 1), ∫ v in ((i : ℝ) / K)..((i + 1 : ℕ) : ℝ) / K, g v := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => (i : ℝ) / K)
      fun i _ => hg.intervalIntegrable _ _]
    simp [← hK, hK0.ne']
  have ht : ∀ i ∈ Finset.range (j + 1),
      |g (i / K) / K - ∫ v in ((i : ℝ) / K)..((i + 1 : ℕ) : ℝ) / K, g v| ≤ ε / 2 / K := by
    intro i hi
    have hi1 : ((i + 1 : ℕ) : ℝ) ≤ K := by rw [hK]; exact_mod_cast Finset.mem_range.1 hi
    have hle : (i : ℝ) / K ≤ ((i + 1 : ℕ) : ℝ) / K := by gcongr; exact Nat.le_succ i
    have hlen : ((i + 1 : ℕ) : ℝ) / K - i / K = 1 / K := by push_cast; ring
    have h1 : g (i / K) / K - ∫ v in ((i : ℝ) / K)..((i + 1 : ℕ) : ℝ) / K, g v =
        ∫ v in ((i : ℝ) / K)..((i + 1 : ℕ) : ℝ) / K, (g (i / K) - g v) := by
      rw [intervalIntegral.integral_sub (by simp) (hg.intervalIntegrable _ _),
        intervalIntegral.integral_const, hlen, smul_eq_mul]
      ring
    have h0 : 0 ≤ (i : ℝ) / K := by positivity
    have h2 : ((i + 1 : ℕ) : ℝ) / K ≤ 1 := (div_le_one hK0).2 hi1
    rw [h1, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun v hv => ?_).trans ?_
    · rw [uIoc_of_le hle] at hv
      rw [← dist_eq_norm]
      refine (h _ ⟨h0, hle.trans h2⟩ v ⟨h0.trans hv.1.le, hv.2.trans h2⟩ ?_).le
      rw [dist_comm, Real.dist_eq, abs_of_nonneg (by linarith [hv.1])]
      linarith [hv.2]
    · rw [hlen, abs_of_pos (by positivity)]
      exact (by ring : ε / 2 * (1 / K) = ε / 2 / K).le
  rw [Real.dist_eq, hs, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum ht).trans_lt ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hK]
  have : K * (ε / 2 / K) = ε / 2 := by field_simp
  linarith

/-- The diagonal matrix of order `j + 1` with the quantiles at `0, 1/(j+1), …, j/(j+1)`. -/
def quantileArray (j : ℕ) : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ :=
  Matrix.diagonal fun i => quantile ((i : ℕ) / ((j + 1 : ℕ) : ℝ))

/-- Sampled in full, the quantile matrices have the weak limit `σ_1`. -/
theorem weakLimit_quantile : WeakLimit (fun j => j + 1) (fun j => j + 1) quantileArray 1 := by
  intro f ε hε
  have h1 : ∀ j : ℕ, ∫ x, f x ∂empirical (j + 1) (quantileArray j) Finset.univ =
      (∑ i ∈ Finset.range (j + 1), f (quantile (i / ((j + 1 : ℕ) : ℝ)))) / ((j + 1 : ℕ) : ℝ) :=
    fun j => by
      rw [integral_empirical, spectralSum_sample_univ, scaled_self (Nat.succ_ne_zero j),
        quantileArray, spectralSum_diagonal,
        Fin.sum_univ_eq_sum_range fun i => f (quantile (i / ((j + 1 : ℕ) : ℝ)))]
  have h2 := tendsto_average (fun v => f (quantile v)) (f.continuous.comp quantile_continuous)
  rw [← integral_quantile f f.continuous] at h2
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(Metric.tendsto_nhds.1 h2) ε hε] with j hj
  rw [sampleProb_full, Set.indicator_of_notMem]
  rw [Real.dist_eq] at hj
  simp only [Set.mem_ofPred_eq, not_lt, h1]
  exact hj.le

end SemicircleCriterionSparseRandomPrincipalSubmatrices

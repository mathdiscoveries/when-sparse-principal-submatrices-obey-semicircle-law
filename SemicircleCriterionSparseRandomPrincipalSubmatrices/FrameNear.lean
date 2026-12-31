/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.FrameBase
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Likely

/-!
# The functionals of a frame are close to the semicircle law

For frames with small entries the functional of one sample is close to the limit with probability tending to one, and
the mean functional is close to it for all large sizes.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology MeasureTheory

theorem chi_smom {s : ℝ} (hs : 0 < s) (u : ℕ) : ∫ y, chi s y * y ^ u ∂semicircle s = smom s u := by
  have h1 : Continuous fun y => chi s y * y ^ u := (chi_cont s).mul (continuous_pow u)
  refine le_antisymm (semi_mono hs h1 (continuous_pow u) fun y hy => ?_) (semi_mono hs (continuous_pow u) h1 fun y hy => ?_) <;>
    rw [chi_one hy, one_mul]

theorem chi_bdd (s : ℝ) (u : ℕ) (y : ℝ) : |chi s y * y ^ u| ≤ (2 * √s + 1) ^ u := by
  rcases le_total (2 * √s + 1) |y| with h | h
  · rw [chi_zero h, zero_mul, abs_zero]; positivity
  · rw [abs_mul, abs_pow, abs_of_nonneg (chi_nonneg s y)]
    exact (mul_le_of_le_one_left (by positivity) (chi_le_one s y)).trans (pow_le_pow_left₀ (abs_nonneg _) h u)

variable {n k d : ℕ → ℕ} {E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ} {α : ℝ} (h : IsSampling n k) (hF : IsFrame n d E α)
  (hE : EntryCondition n k fun j => frameArray (E j))
include h hF

/-- The size conditions of the loss hold for large sizes. -/
theorem k_le_d : ∀ᶠ j in atTop, k j ≤ d j := by
  have h1 := (h.sparse.eventually_lt_const (half_pos hF.mem.1)).and
    (hF.ratio.eventually_const_lt (half_lt_self hF.mem.1))
  filter_upwards [h1] with j hj
  have hn := hF.pos_size j
  have h2 := hj.1.trans hj.2
  rw [frac, div_lt_div_iff_of_pos_right hn] at h2
  exact_mod_cast h2.le

theorem kappa_lim : Tendsto (fun j => ((d j : ℝ) - k j) / k j * frac (k j) (n j)) atTop (𝓝 α) := by
  have h1 := hF.ratio.sub h.sparse
  rw [sub_zero] at h1
  refine h1.congr fun j => ?_
  have hn := (hF.pos_size j).ne'
  have hk : (k j : ℝ) ≠ 0 := by have := h.one_le j; positivity
  rw [frac]; field_simp

include hE

theorem frame_conds : Conds n k (fun j => shrunk (k j) (frameArray (E j))) (α * (1 - α)) :=
  (conds_iff h hF.isArray.symm).2 ⟨hF.rowCondition, hE, hF.spectralCondition h⟩

theorem test_lim (u : ℕ) : Tendsto (fun j => sampleMean (k j) fun S =>
    |sN (k j) (E j) S (fun y => chi (α * (1 - α)) y * y ^ u) - smom (α * (1 - α)) u|) atTop (𝓝 0) := by
  have h1 := (frame_conds h hF hE).mean_lim h hF.isArray.pos hF.isArray.diag
    (f := fun y => chi (α * (1 - α)) y * y ^ u) ((chi_cont (α * (1 - α))).mul (continuous_pow u)) (chi_bdd _ u)
  rw [chi_smom hF.isArray.pos] at h1
  refine h1.congr fun j => sampleMean_congr fun S _ => ?_
  rw [integral_empirical]; rfl

/-- **One sample is close to the limit** with probability tending to one. -/
theorem sample_near {δ : ℝ} (hδ : 0 < δ) : Likely k fun j S => (sD (k j) (E j) S).Near α δ := by
  have h1 := Likely.ball (fun u => Likely.of_mean (fun _ _ => abs_nonneg _) (test_lim h hF hE u) hδ) (⌈δ⁻¹⌉₊ + 1)
  refine h1.imp ?_
  filter_upwards [k_le_d h hF, h.sparse.eventually_le_const hδ, hF.ratio.eventually (Metric.closedBall_mem_nhds _ hδ),
    (kappa_lim h hF).eventually (Metric.closedBall_mem_nhds _ hδ)] with j h2 h3 h4 h5 S hS h6
  refine ⟨sD_ok (hF.orthonormal j) (h.one_le j) h2 (hF.lt j) hS, h3, h4, h5, fun u hu => h6 u ?_⟩
  have h7 : (u : ℝ) ≤ δ⁻¹ := by rwa [← one_div, le_div_iff₀ hδ]
  have h8 : (u : ℝ) ≤ ⌈δ⁻¹⌉₊ := h7.trans (Nat.le_ceil _)
  have h9 : u ≤ ⌈δ⁻¹⌉₊ := by exact_mod_cast h8
  omega

/-- **The mean functional is close to the limit** for large sizes. -/
theorem mean_near {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ j in atTop, (mD (k j) (E j)).Near α δ := by
  have h1 : ∀ᶠ j in atTop, ∀ u ∈ range (⌈δ⁻¹⌉₊ + 1), sampleMean (k j) (fun S =>
      |sN (k j) (E j) S (fun y => chi (α * (1 - α)) y * y ^ u) - smom (α * (1 - α)) u|) ≤ δ :=
    (eventually_all_finset _).2 fun u _ => (test_lim h hF hE u).eventually_le_const hδ
  filter_upwards [k_le_d h hF, h.sparse.eventually_le_const hδ, hF.ratio.eventually (Metric.closedBall_mem_nhds _ hδ),
    (kappa_lim h hF).eventually (Metric.closedBall_mem_nhds _ hδ), h1] with j h2 h3 h4 h5 h6
  refine ⟨mD_ok (hF.orthonormal j) (h.one_le j) h2 (hF.lt j), h3, h4, h5, fun u hu => ?_⟩
  have h7 : (u : ℝ) ≤ δ⁻¹ := by rwa [← one_div, le_div_iff₀ hδ]
  have h8 : (u : ℝ) ≤ ⌈δ⁻¹⌉₊ := h7.trans (Nat.le_ceil _)
  have h9 : u ≤ ⌈δ⁻¹⌉₊ := by exact_mod_cast h8
  refine le_trans ?_ (h6 u (mem_range.2 (by omega)))
  have h10 := abs_sampleMean_le (k j) fun S => sN (k j) (E j) S (fun y => chi (α * (1 - α)) y * y ^ u) - smom (α * (1 - α)) u
  rwa [sampleMean_sub, sampleMean_const (h.le j)] at h10

end SemicircleCriterionSparseRandomPrincipalSubmatrices

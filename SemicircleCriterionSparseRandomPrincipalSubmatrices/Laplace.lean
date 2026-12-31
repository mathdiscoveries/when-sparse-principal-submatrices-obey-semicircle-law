/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.EntryLap
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Decomp

/-!
# The Laplace transform of the moment of a sample

The transform of the moment is compared with that of the sampled entry power. If the spectral power is large, the
kept large spectral part alone forces a large moment. If the entry part is large, the entry power does. In the
remaining case all but the largest entries are separated, and a deleted entry makes both transforms small.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Finset Filter Topology Matrix

variable {n k : ℕ → ℕ}

/-- The moment, the entry power, the spectral power and the truncated entry mass in the units of the sample. -/
def Mo (k : ℕ → ℕ) (p : ℝ) (X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (j : ℕ) (S : Finset (Fin (n j))) : ℝ :=
  Np p (pad S ((frac (k j) (n j))⁻¹ • X j)) / k j

def Ze (k : ℕ → ℕ) (p : ℝ) (X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (j : ℕ) (S : Finset (Fin (n j))) : ℝ :=
  (∑ i ∈ S, ∑ l ∈ S, |((frac (k j) (n j))⁻¹ • X j) i l| ^ p) / k j

def La (k : ℕ → ℕ) (p : ℝ) (X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (j : ℕ) : ℝ :=
  frac (k j) (n j) ^ 2 * ∑ e ∈ upper (n j), min 1 (|((frac (k j) (n j))⁻¹ • X j) e.1 e.2| ^ p / k j)

section
variable {p : ℝ} {X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} (hX : ∀ j, (X j).IsSymm)
include hX

theorem Mo_nonneg (j : ℕ) (S : Finset (Fin (n j))) : 0 ≤ Mo k p X j S :=
  div_nonneg (Np_nonneg (pad_symm ((hX j).smul _) S) p) (Nat.cast_nonneg _)

omit hX in
theorem Ze_nonneg (j : ℕ) (S : Finset (Fin (n j))) : 0 ≤ Ze k p X j S := by rw [Ze]; positivity

omit hX in
theorem La_nonneg (j : ℕ) : 0 ≤ La k p X j := by
  refine mul_nonneg (sq_nonneg _) (sum_nonneg fun e _ => le_min zero_le_one (by positivity))

theorem Ze_le_Mo (hp : 2 ≤ p) (j : ℕ) (S : Finset (Fin (n j))) : Ze k p X j S ≤ Mo k p X j S := by
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← sum_pad_entry S _ (by linarith)]
  exact sum_entry_le_Np (pad_symm ((hX j).smul _) S) hp

/-- Removing the large entries changes a sample only if one of its entries has a normalized power above the level. -/
theorem low_or (hp : 0 < p) (hk : ∀ j, 1 ≤ k j) {L : ℝ} (hL : 0 ≤ L) (j : ℕ) (S : Finset (Fin (n j))) :
    pad S (low ((L * k j) ^ (1 / p)) ((frac (k j) (n j))⁻¹ • X j)) = pad S ((frac (k j) (n j))⁻¹ • X j) ∨
      ∃ i ∈ S, ∃ l ∈ S, L < |((frac (k j) (n j))⁻¹ • X j) i l| ^ p / k j := by
  have hk0 : (0 : ℝ) < k j := by exact_mod_cast hk j
  by_cases h : ∃ i ∈ S, ∃ l ∈ S, L < |((frac (k j) (n j))⁻¹ • X j) i l| ^ p / k j
  · exact Or.inr h
  · left
    push Not at h
    ext i l
    rw [pad_apply, pad_apply]
    split_ifs with h1
    · rw [low, of_apply, ite_eq_left]
      have h2 := h i h1.1 l h1.2
      rw [div_le_iff₀ hk0] at h2
      have h3 := Real.rpow_le_rpow (by positivity) h2 (by positivity : 0 ≤ 1 / p)
      rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one] at h3
    · rfl

/-- The retained entry power is at most a multiple of the truncated mass. -/
theorem low_mass (hd : ∀ j i, X j i i = 0) (hp : 0 < p) (hk : ∀ j, 1 ≤ k j) {L : ℝ} (hL : 1 ≤ L) (j : ℕ) :
    frac (k j) (n j) ^ 2 * (∑ i, ∑ l, |low ((L * k j) ^ (1 / p)) ((frac (k j) (n j))⁻¹ • X j) i l| ^ p) ≤
      2 * L * La k p X j * k j := by
  have hk0 : (0 : ℝ) < k j := by exact_mod_cast hk j
  have hs : ((frac (k j) (n j))⁻¹ • X j).IsSymm := (hX j).smul _
  have hl := low_symm (U := (L * k j) ^ (1 / p)) hs
  rw [sum_symm_upper (f := fun i l => |low ((L * k j) ^ (1 / p)) ((frac (k j) (n j))⁻¹ • X j) i l| ^ p)
    (fun i l => by rw [hl.apply]) (fun i => by
      rw [low, of_apply, Matrix.smul_apply, hd, smul_zero, ite_self, abs_zero_rpow hp]), La]
  have h1 : ∀ e ∈ upper (n j), |low ((L * k j) ^ (1 / p)) ((frac (k j) (n j))⁻¹ • X j) e.1 e.2| ^ p ≤
      L * min 1 (|((frac (k j) (n j))⁻¹ • X j) e.1 e.2| ^ p / k j) * k j := by
    intro e _
    rw [low, of_apply]
    generalize ((frac (k j) (n j))⁻¹ • X j) e.1 e.2 = x
    split_ifs with h
    · have h2 := Real.rpow_le_rpow (abs_nonneg _) h hp.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one] at h2
      rcases min_cases (1 : ℝ) (|x| ^ p / k j) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h3]
      · linarith
      · have : L * (|x| ^ p / k j) * k j = L * |x| ^ p := by field_simp
        rw [this]
        exact le_mul_of_one_le_left (by positivity) hL
    · rw [abs_zero_rpow hp]
      have : 0 ≤ min 1 (|x| ^ p / k j) := le_min zero_le_one (by positivity)
      positivity
  have h2 := mul_le_mul_of_nonneg_left (sum_le_sum h1) (sq_nonneg (frac (k j) (n j)))
  rw [← sum_mul, ← mul_sum] at h2
  linarith

theorem cutoff_lim (hp : 0 < p) (h : IsSampling n k) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun j => (L * k j) ^ (1 / p)) atTop atTop :=
  (tendsto_rpow_atTop (by positivity)).comp
    ((tendsto_natCast_atTop_atTop.comp h.size).const_mul_atTop hL)
end

namespace Sep
variable {X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s K t p : ℝ} {T U : ℕ → ℝ}
variable (H : Sep n k X s K t p T U)
include H

/-- The part of a sample besides the large spectral part and the large entries. -/
def rest (j : ℕ) (S : Finset (Fin (n j))) : ℝ :=
  Np p (pad S (H.Br j)) + Np p (pad S (H.dgn j)) + Np p (pad S (band t (T j) (H.C j)))

theorem rest_nonneg (j : ℕ) (S : Finset (Fin (n j))) : 0 ≤ H.rest j S :=
  add_nonneg (add_nonneg (Np_nonneg (pad_symm (H.Br_symm j) S) p) (Np_nonneg (pad_symm (H.dgn_symm j) S) p))
    (Np_nonneg (H.band_symm' _ _ j S) p)

/-- The large spectral part is bounded by the sample and the rest. -/
theorem B0_le (j : ℕ) (h1 : t ≤ T j) (h2 : T j ≤ U j) (hU : low (U j) (H.C j) = H.C j) (S : Finset (Fin (n j))) :
    Np p (H.B0 j S) ≤ 8 ^ p * (Np p (pad S (H.C j)) + H.rest j S) := by
  have hp1 : 1 ≤ p := by linarith [H.two_lt]
  set S' := S \ hub (T j) (H.C j) S with hS'
  have hsub : S' ⊆ S := sdiff_subset
  have hband : pad S' (band (T j) (U j) (H.C j)) = 0 := by
    ext i l
    rw [pad_apply]
    split_ifs with h
    · by_contra h0
      have h3 := (mem_filter.1 (band_mem h0)).2
      exact (mem_sdiff.1 h.1).2 (mem_hub.2 ⟨hsub h.1, l, hsub h.2, h3⟩)
    · rfl
  have e : H.B0 j S = pad S' (H.C j) - pad S' (H.Br j) + pad S' (H.dgn j) + -pad S' (band t (T j) (H.C j)) := by
    have h3 := H.low_eq j h1 h2
    rw [hU] at h3
    nth_rewrite 1 [h3]
    rw [pad_add, pad_add, pad_sub, pad_add, hband, B0]
    abel
  have sC := H.C_symm j
  have sm := H.band_symm' t (T j) j S'
  rw [e]
  refine (Np_four_le hp1 (pad_symm sC S') (pad_symm (H.Br_symm j) S') (pad_symm (H.dgn_symm j) S') sm.neg).trans ?_
  rw [Np_neg sm]
  have a1 := Np_pad_mono sC hsub hp1
  have a2 := Np_pad_mono (H.Br_symm j) hsub hp1
  have a3 := Np_pad_mono (H.dgn_symm j) hsub hp1
  have a4 := Np_pad_mono (band_symm (T := t) (U := T j) sC) hsub hp1
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [rest]; linarith

theorem rest_bdd : ∃ W : ℝ, 0 ≤ W ∧ ∀ᶠ j in atTop, sampleMean (k j) (fun S => H.rest j S / k j) ≤ W := by
  have hp : 0 < p := by linarith [H.two_lt]
  have h1 := (mean_of_abs H.samp (H.Br_red.moment_lim H.pos hp))
  have h2 := (h1.add H.dgn_lim).add H.mid_lim
  refine ⟨|bulkMoment s p| + 1, by positivity, ?_⟩
  filter_upwards [h2.eventually_le_const (show bulkMoment s p + 0 + 0 < |bulkMoment s p| + 1 by
    linarith [le_abs_self (bulkMoment s p)])] with j hj
  refine le_trans (le_of_eq ?_) hj
  unfold rest
  simp only [add_div]
  rw [sampleMean_add, sampleMean_add, sampleMean_div _ _ fun S => Np p (pad S (H.dgn j)),
    sampleMean_div _ _ fun S => Np p (pad S (band t (T j) (H.C j)))]

/-- **A large spectral power makes the moment large.** -/
theorem spectral_large (hU : ∀ j, low (U j) (H.C j) = H.C j) {r : ℝ} (hr : 0 < r) (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ᶠ j in atTop, R < Np p (X j) / k j →
      sampleMean (k j) (fun S => Real.exp (-(r * (Mo k p X j S - b)))) ≤ ε := by
  obtain ⟨W, hW, HW⟩ := H.rest_bdd
  set c : ℝ := 8 ^ p with hc
  have hc0 : 0 < c := by positivity
  set E := Real.exp (r * b) with hE
  have hE0 : 0 < E := Real.exp_pos _
  obtain ⟨y, hy0, hy⟩ : ∃ y : ℝ, 0 < y ∧ E * Real.exp (-(r * y)) ≤ ε / 3 := by
    have h1 : Tendsto (fun y : ℝ => E * Real.exp (-(r * y))) atTop (𝓝 (E * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)).const_mul E
    rw [mul_zero] at h1
    obtain ⟨y, h2, h3⟩ := ((h1.eventually_le_const (by linarith : (0 : ℝ) < ε / 3)).and
      (eventually_gt_atTop 0)).exists
    exact ⟨y, h3, h2⟩
  set y' : ℝ := 3 * E * (W + 1) / ε with hy'
  have hy'0 : 0 < y' := by positivity
  set δ : ℝ := ε / (12 * E) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨max (2 * c * (y + y')) 1, ?_⟩
  filter_upwards [HW, H.lo_B0 δ hδ0, H.Tlim.eventually_ge_atTop t, H.TU] with j j1 j2 j3 j4 hR
  have hk := H.k_pos j
  set h := Np p (X j) / k j with hh
  have hR1 := (le_max_left _ _).trans_lt hR
  have hR2 := (le_max_right _ _).trans_lt hR
  have hpt : ∀ S : Finset (Fin (n j)), Real.exp (-(r * (Mo k p X j S - b))) ≤
      E * Real.exp (-(r * y)) + (E / y' * (H.rest j S / k j) + 2 * E / (h * k j) * |Np p (H.B0 j S) - Np p (X j)|) := by
    intro S
    have m0 := Mo_nonneg (k := k) (p := p) H.conds.symm j S
    have e1 : Real.exp (-(r * (Mo k p X j S - b))) = E * Real.exp (-(r * Mo k p X j S)) := by
      rw [hE, ← Real.exp_add]; congr 1; ring
    have n1 : 0 ≤ H.rest j S / k j := div_nonneg (H.rest_nonneg j S) hk.le
    have n2 : 0 ≤ E / y' * (H.rest j S / k j) := by positivity
    have n3 : 0 ≤ 2 * E / (h * k j) * |Np p (H.B0 j S) - Np p (X j)| := by positivity
    rw [e1]
    rcases le_or_gt y (Mo k p X j S) with h1 | h1
    · have : Real.exp (-(r * Mo k p X j S)) ≤ Real.exp (-(r * y)) :=
        Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left h1 hr.le])
      have := mul_le_mul_of_nonneg_left this hE0.le
      linarith
    · have h2 : Real.exp (-(r * Mo k p X j S)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [mul_nonneg hr.le m0])
      have h3 := mul_le_mul_of_nonneg_left h2 hE0.le
      have n4 : 0 ≤ E * Real.exp (-(r * y)) := by positivity
      suffices E ≤ E / y' * (H.rest j S / k j) + 2 * E / (h * k j) * |Np p (H.B0 j S) - Np p (X j)| by linarith
      rcases le_or_gt y' (H.rest j S / k j) with h4 | h4
      · have : E ≤ E / y' * (H.rest j S / k j) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hy'0]; exact mul_le_mul_of_nonneg_left h4 hE0.le
        linarith
      · have h5 := H.B0_le j j3 j4 (hU j) S
        have h6 : Np p (H.B0 j S) ≤ c * (y + y') * k j := by
          refine h5.trans ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hc0.le
          have t1 : Np p (pad S (H.C j)) = Mo k p X j S * k j := (div_mul_cancel₀ _ hk.ne').symm
          have t2 : H.rest j S = H.rest j S / k j * k j := (div_mul_cancel₀ _ hk.ne').symm
          rw [t1, t2]
          have := mul_le_mul_of_nonneg_right (add_le_add h1.le h4.le) hk.le
          linarith
        have h7 : Np p (X j) = h * k j := (div_mul_cancel₀ _ hk.ne').symm
        have h8 : h * k j / 2 ≤ |Np p (H.B0 j S) - Np p (X j)| := by
          rw [abs_sub_comm]
          refine le_trans ?_ (le_abs_self _)
          rw [h7]
          have := mul_le_mul_of_nonneg_right hR1.le hk.le
          linarith
        have h9 : E ≤ 2 * E / (h * k j) * |Np p (H.B0 j S) - Np p (X j)| := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 2 * E)
          linarith
        linarith
  refine (sampleMean_mono fun S _ => hpt S).trans ?_
  rw [sampleMean_add, sampleMean_add, sampleMean_const (H.samp.le j), sampleMean_mul_left, sampleMean_mul_left]
  have b1 : E / y' * sampleMean (k j) (fun S => H.rest j S / k j) ≤ ε / 3 := by
    refine (mul_le_mul_of_nonneg_left j1 (by positivity)).trans ?_
    rw [hy', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : ε / 3 * (3 * E * (W + 1) / ε) = E * (W + 1) := by field_simp
    rw [this]; linarith
  have b2 : 2 * E / (h * k j) * sampleMean (k j) (fun S => |Np p (H.B0 j S) - Np p (X j)|) ≤ ε / 3 := by
    refine (mul_le_mul_of_nonneg_left j2 (by positivity)).trans ?_
    have h7 : Np p (X j) = h * k j := (div_mul_cancel₀ _ hk.ne').symm
    rw [h7, hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h8 : 2 * E * (ε / (12 * E) * (k j + h * k j)) = ε / 6 * (k j + h * k j) := by field_simp; norm_num
    rw [h8]
    have := mul_le_mul_of_nonneg_right hR2.le (mul_pos hε hk).le
    linarith
  linarith

end Sep

end SemicircleCriterionSparseRandomPrincipalSubmatrices

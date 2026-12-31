/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Det

/-!
# Schedules of bounded loss

Along a subsequence one step of the schedule tends to `1` very fast and all other steps tend to `1 / (1 - α)`,
with roots that converge.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Finset Filter Topology Polynomial

/-- The numbering of the steps other than step `b`. -/
def skip (b c : ℕ) : ℕ := if c ≤ b then c - 1 else c

theorem skip_ne {b c : ℕ} (hc : 1 ≤ c) : skip b c ≠ b := by unfold skip; split_ifs <;> omega
theorem skip_le {b c i : ℕ} (hc : c ≤ i) : skip b c ≤ i := by unfold skip; split_ifs <;> omega

/-- One factor is split off a product. -/
theorem prod_skip {b i : ℕ} (hb : b < i) (g : ℕ → ℝ) :
    ∏ a ∈ range i, g a = g b * ∏ c ∈ Icc 1 (i - 1), g (skip b c) := by
  rw [← mul_prod_erase _ _ (mem_range.2 hb)]
  congr 1
  refine (prod_nbij' (skip b) (fun a => if a < b then a + 1 else a) ?_ ?_ ?_ ?_ fun _ _ => rfl).symm
  · intro c hc
    have := mem_Icc.1 hc
    simp only [mem_erase, mem_range, skip]; split_ifs <;> omega
  · intro a ha
    have := mem_erase.1 ha
    have h2 := mem_range.1 this.2
    simp only [mem_Icc]; split_ifs <;> omega
  · intro c hc
    have := mem_Icc.1 hc
    simp only [skip]; split_ifs <;> omega
  · intro a ha
    have := (mem_erase.1 ha).1
    simp only [skip]; split_ifs <;> omega

theorem tendsto_subseq_box {u : ℕ → ℕ → ℝ} {M : ℝ} (h : ∀ᶠ j in atTop, ∀ b, |u j b| ≤ M) :
    ∃ (u0 : ℕ → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ b, Tendsto (fun j => u (φ j) b) atTop (𝓝 (u0 b)) := by
  have hK : IsCompact (Set.pi Set.univ fun _ : ℕ => Set.Icc (-M) M) := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨u0, _, φ, hφ, hl⟩ := hK.tendsto_subseq' (x := u) (h.mono fun j hj b _ => abs_le.1 (hj b)).frequently
  exact ⟨u0, φ, hφ, fun b => (tendsto_pi_nhds.1 hl) b⟩

theorem res_zero_lim {θ : ℕ → ℕ → ℝ} {θ0 : ℕ → ℝ} {i : ℕ} (h : ∀ b < i, Tendsto (fun j => θ j b) atTop (𝓝 (θ0 b))) :
    Tendsto (fun j => res (θ j) i 0) atTop (𝓝 (∏ b ∈ range i, (1 - θ0 b))) := by
  simp only [res, sub_zero, mul_one]
  exact tendsto_finsetProd _ fun b hb => (h b (mem_range.1 hb)).const_sub 1

section
variable {D : ℕ → Dat} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (L : Lim D α) {m : ℕ} (hm : 1 ≤ m) {w : ℕ → ℝ}
  (hw : ∀ i ∈ Icc 2 (m + 1), 0 ≤ w i) {θ : ℕ → ℕ → ℝ} {K : ℝ}
  (hK : ∀ j, (D j).loss m w (θ j) ≤ K)
include hα L hw hK

/-- An exit with positive weight has no error at the eigenvalue zero in the limit. -/
theorem prod_eq_zero' {θ0 : ℕ → ℝ} {i : ℕ} (hi : i ∈ Icc 2 (m + 1)) (hwi : 0 < w i)
    (h : ∀ b < i, Tendsto (fun j => θ j b) atTop (𝓝 (θ0 b))) : ∏ b ∈ range i, (1 - θ0 b) = 0 := by
  have h1 : Tendsto (fun j => (D j).κ * (D j).q * res (θ j) i 0 ^ 2) atTop (𝓝 (α * (∏ b ∈ range i, (1 - θ0 b)) ^ 2)) :=
    L.κ.mul ((res_zero_lim h).pow 2)
  have h2 : Tendsto (fun j => K / w i * (D j).q ^ i) atTop (𝓝 (K / w i * 0 ^ i)) := (L.q.pow i).const_mul _
  have h3 := le_of_tendsto_of_tendsto' h1 h2 fun j => ((L.ok j).parts hw hi hwi (hK j)).1
  have hi2 := (mem_Icc.1 hi).1
  rw [zero_pow (by omega), mul_zero] at h3
  have h4 : (∏ b ∈ range i, (1 - θ0 b)) ^ 2 ≤ 0 := by
    by_contra h5
    push Not at h5
    exact absurd h3 (not_le.2 (mul_pos hα.1 h5))
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _))
end

/-- The limit shape of a sequence of schedules: step `b` tends to `1`, the others to `1 / (1 - α)`, and the
sizes of the other factors are of the order `√q`. -/
structure Shape (D : ℕ → Dat) (α : ℝ) (m : ℕ) (w : ℕ → ℝ) (θ : ℕ → ℕ → ℝ) (b : ℕ) (C : ℝ) : Prop where
  b_le : b ≤ m
  b_lt : ∀ i ∈ Icc 2 (m + 1), 0 < w i → b < i
  lim_b : Tendsto (fun j => θ j b) atTop (𝓝 1)
  lim : ∀ c ≤ m, c ≠ b → Tendsto (fun j => θ j c) atTop (𝓝 (1 / (1 - α)))
  C_pos : 0 < C
  size : ∀ᶠ j in atTop, ∀ c ≤ m, c ≠ b → sz (D j) (θ j c) ≤ C * √(D j).q
  fast : ∀ᶠ j in atTop, (1 - θ j b) ^ 2 ≤ C * (D j).q ^ (m + 1)

/-- **Schedules of bounded loss have the limit shape** along a subsequence. -/
theorem exists_shape {D : ℕ → Dat} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (L : Lim D α) {m : ℕ} (hm : 1 ≤ m) {w : ℕ → ℝ}
    (hw : ∀ i ∈ Icc 2 (m + 1), 0 ≤ w i) (hw1 : 0 < w (m + 1)) {θ : ℕ → ℕ → ℝ} {K : ℝ} (hK : ∀ j, (D j).loss m w (θ j) ≤ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ b C, Shape (fun j => D (φ j)) α m w (fun j => θ (φ j)) b C := by
  obtain ⟨φ1, hφ1, C1, hC1, h1⟩ := prod_sz hα L hm hw hw1 hK
  have L1 := L.comp hφ1
  have hα1 : 0 < 1 - α := by linarith [hα.2]
  -- one factor
  have h2 : ∀ᶠ j in atTop, ∀ b ≤ m, sz (D (φ1 j)) (θ (φ1 j) b) ≤ C1 * 2 ^ m := by
    filter_upwards [h1] with j hj b hb
    have hok := L1.ok j
    have hr := hok.r_pos
    rw [← mul_prod_erase _ _ (mem_range.2 (Nat.lt_succ_of_le hb))] at hj
    have h3 : (√(D (φ1 j)).q / 2) ^ m ≤ ∏ c ∈ (range (m + 1)).erase b, sz (D (φ1 j)) (θ (φ1 j) c) := by
      have := prod_le_prod₀ (s := (range (m + 1)).erase b) (f := fun _ => √(D (φ1 j)).q / 2)
        (g := fun c => sz (D (φ1 j)) (θ (φ1 j) c)) (fun _ _ => by positivity) fun c _ => sz_ge hok _
      rwa [prod_const, card_erase_of_mem (mem_range.2 (Nat.lt_succ_of_le hb)), card_range, Nat.succ_sub_one] at this
    have h4 := (mul_le_mul_of_nonneg_left h3 (sz_pos hok (θ (φ1 j) b)).le).trans hj
    have h5 : 0 < √(D (φ1 j)).q ^ m := pow_pos hr _
    rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)] at h4
    exact le_of_mul_le_mul_right (by linarith) h5
  -- two factors
  have h2' : ∀ᶠ j in atTop, ∀ b ≤ m, ∀ c ≤ m, c ≠ b →
      sz (D (φ1 j)) (θ (φ1 j) b) * sz (D (φ1 j)) (θ (φ1 j) c) ≤ C1 * 2 ^ (m - 1) * √(D (φ1 j)).q := by
    filter_upwards [h1] with j hj b hb c hc hcb
    have hok := L1.ok j
    have hr := hok.r_pos
    have hc' : c ∈ (range (m + 1)).erase b := mem_erase.2 ⟨hcb, mem_range.2 (Nat.lt_succ_of_le hc)⟩
    rw [← mul_prod_erase _ _ (mem_range.2 (Nat.lt_succ_of_le hb)), ← mul_prod_erase _ _ hc', ← mul_assoc] at hj
    have h3 : (√(D (φ1 j)).q / 2) ^ (m - 1) ≤ ∏ c ∈ ((range (m + 1)).erase b).erase c, sz (D (φ1 j)) (θ (φ1 j) c) := by
      have := prod_le_prod₀ (s := ((range (m + 1)).erase b).erase c) (f := fun _ => √(D (φ1 j)).q / 2)
        (g := fun c => sz (D (φ1 j)) (θ (φ1 j) c)) (fun _ _ => by positivity) fun c _ => sz_ge hok _
      rwa [prod_const, card_erase_of_mem hc', card_erase_of_mem (mem_range.2 (Nat.lt_succ_of_le hb)), card_range,
        Nat.succ_sub_one] at this
    have h4 := (mul_le_mul_of_nonneg_left h3 (mul_pos (sz_pos hok (θ (φ1 j) b)) (sz_pos hok (θ (φ1 j) c))).le).trans hj
    have h5 : 0 < √(D (φ1 j)).q ^ (m - 1) := pow_pos hr _
    have h6 : √(D (φ1 j)).q ^ m = √(D (φ1 j)).q ^ (m - 1) * √(D (φ1 j)).q := by rw [← pow_succ]; congr 1; omega
    rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity), h6] at h4
    exact le_of_mul_le_mul_right (by linarith) h5
  -- the steps are bounded
  have h3 : ∀ᶠ j in atTop, ∀ b, |(if b ≤ m then θ (φ1 j) b else 0)| ≤ (1 + C1 * 2 ^ m) / ((1 - α) / 2) := by
    filter_upwards [h2, (L1.a.const_sub 1).eventually_const_le (by linarith : (1 - α) / 2 < 1 - α)] with j hj ha b
    have hM : 0 ≤ (1 + C1 * 2 ^ m) / ((1 - α) / 2) := by positivity
    split_ifs with hb
    · have h4 := (le_max_left _ _).trans (hj b hb)
      rw [le_div_iff₀ (by linarith)]
      have h5 : |θ (φ1 j) b * (1 - (D (φ1 j)).a)| ≤ 1 + C1 * 2 ^ m := by
        have := abs_sub 1 (1 - θ (φ1 j) b * (1 - (D (φ1 j)).a))
        rw [sub_sub_cancel, abs_one] at this
        linarith
      rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - (D (φ1 j)).a)] at h5
      exact (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans h5
    · rwa [abs_zero]
  obtain ⟨θ0, φ2, hφ2, h4⟩ := tendsto_subseq_box h3
  have hφ : StrictMono fun j => φ1 (φ2 j) := hφ1.comp hφ2
  have L2 := L.comp hφ
  have h5 : ∀ b ≤ m, Tendsto (fun j => θ (φ1 (φ2 j)) b) atTop (𝓝 (θ0 b)) := fun b hb => by
    have := h4 b
    simpa only [ite_eq_left hb] using this
  have hK2 : ∀ j, (D (φ1 (φ2 j))).loss m w (θ (φ1 (φ2 j))) ≤ K := fun j => hK _
  have h6 := prod_eq_zero' hα L2 hw hK2 (mem_Icc.2 ⟨by omega, le_rfl⟩ : m + 1 ∈ Icc 2 (m + 1)) hw1
    fun b hb => h5 b (Nat.le_of_lt_succ hb)
  obtain ⟨b, hb, hb1⟩ := prod_eq_zero_iff.1 h6
  have hbm : b ≤ m := Nat.le_of_lt_succ (mem_range.1 hb)
  have hb2 : θ0 b = 1 := by linarith
  have h7 : ∀ᶠ j in atTop, α / 2 ≤ sz (D (φ1 (φ2 j))) (θ (φ1 (φ2 j)) b) := by
    have h8 : Tendsto (fun j => 1 - θ (φ1 (φ2 j)) b * (1 - (D (φ1 (φ2 j))).a)) atTop (𝓝 (1 - 1 * (1 - α))) :=
      ((hb2 ▸ h5 b hbm).mul (L2.a.const_sub 1)).const_sub 1
    filter_upwards [h8.eventually_const_le (by linarith [hα.1] : α / 2 < 1 - 1 * (1 - α))] with j hj
    exact hj.trans ((le_abs_self _).trans (le_max_left _ _))
  have hα0 := hα.1
  set C2 := C1 * 2 ^ (m - 1) * (2 / α) with hC2
  have hC2p : 0 < C2 := by positivity
  have h8 : ∀ᶠ j in atTop, ∀ c ≤ m, c ≠ b → sz (D (φ1 (φ2 j))) (θ (φ1 (φ2 j)) c) ≤ C2 * √(D (φ1 (φ2 j))).q := by
    filter_upwards [h7, hφ2.tendsto_atTop.eventually h2'] with j hj hj2 c hc hcb
    have h9 := hj2 b hbm c hc hcb
    have h10 := mul_le_mul_of_nonneg_right hj (sz_pos (L2.ok j) (θ (φ1 (φ2 j)) c)).le
    have h11 := h10.trans h9
    calc sz (D (φ1 (φ2 j))) (θ (φ1 (φ2 j)) c) = (α / 2 * sz (D (φ1 (φ2 j))) (θ (φ1 (φ2 j)) c)) * (2 / α) := by field_simp
      _ ≤ (C1 * 2 ^ (m - 1) * √(D (φ1 (φ2 j))).q) * (2 / α) := mul_le_mul_of_nonneg_right h11 (by positivity)
      _ = _ := by rw [hC2]; ring
  have h9 : ∀ c ≤ m, c ≠ b → θ0 c = 1 / (1 - α) := fun c hc hcb => by
    have h10 : Tendsto (fun j => |1 - θ (φ1 (φ2 j)) c * (1 - (D (φ1 (φ2 j))).a)|) atTop (𝓝 |1 - θ0 c * (1 - α)|) :=
      (((h5 c hc).mul (L2.a.const_sub 1)).const_sub 1).abs
    have h11 : Tendsto (fun j => C2 * √(D (φ1 (φ2 j))).q) atTop (𝓝 (C2 * 0)) := L2.r.const_mul _
    have h12 := le_of_tendsto_of_tendsto h10 h11 (h8.mono fun j hj => (le_max_left _ _).trans (hj c hc hcb))
    rw [mul_zero] at h12
    have h13 := abs_nonpos_iff.1 h12
    rw [eq_div_iff hα1.ne']; linarith
  have h9' : ∀ c ≤ m, c ≠ b → 1 - θ0 c ≠ 0 := fun c hc hcb => by
    rw [h9 c hc hcb, sub_ne_zero, ne_eq, eq_div_iff hα1.ne']; linarith
  have h10 : ∀ i ∈ Icc 2 (m + 1), 0 < w i → b < i := fun i hi hwi => by
    by_contra hbi
    have h11 := prod_eq_zero' hα L2 hw hK2 hi hwi fun c hc => h5 c (by omega)
    obtain ⟨c, hc, hc1⟩ := prod_eq_zero_iff.1 h11
    have := mem_range.1 hc
    exact h9' c (by omega) (by omega) hc1
  set p := ∏ c ∈ (range (m + 1)).erase b, (1 - θ0 c) with hp
  have hp0 : p ≠ 0 := prod_ne_zero_iff.2 fun c hc =>
    h9' c (Nat.le_of_lt_succ (mem_range.1 (mem_erase.1 hc).2)) (mem_erase.1 hc).1
  have h11 : Tendsto (fun j => (D (φ1 (φ2 j))).κ * (D (φ1 (φ2 j))).q *
      (∏ c ∈ (range (m + 1)).erase b, (1 - θ (φ1 (φ2 j)) c)) ^ 2) atTop (𝓝 (α * p ^ 2)) :=
    L2.κ.mul ((tendsto_finsetProd _ fun c hc =>
      (h5 c (Nat.le_of_lt_succ (mem_range.1 (mem_erase.1 hc).2))).const_sub 1).pow 2)
  have hp1 : 0 < α * p ^ 2 := by positivity
  have hK0 : 0 ≤ K := ((L.ok 0).loss_nonneg hw _).trans (hK 0)
  have h12 : ∀ᶠ j in atTop, (1 - θ (φ1 (φ2 j)) b) ^ 2 ≤ K / w (m + 1) * (2 / (α * p ^ 2)) * (D (φ1 (φ2 j))).q ^ (m + 1) := by
    filter_upwards [h11.eventually_const_le (by linarith : α * p ^ 2 / 2 < α * p ^ 2)] with j hj
    have h13 := ((L2.ok j).parts hw (mem_Icc.2 ⟨by omega, le_rfl⟩ : m + 1 ∈ Icc 2 (m + 1)) hw1 (hK2 j)).1
    have h14 : res (θ (φ1 (φ2 j))) (m + 1) 0 = (1 - θ (φ1 (φ2 j)) b) *
        ∏ c ∈ (range (m + 1)).erase b, (1 - θ (φ1 (φ2 j)) c) := by
      rw [res, ← mul_prod_erase _ _ hb]; simp only [sub_zero, mul_one]
    rw [h14] at h13
    have h15 := mul_le_mul_of_nonneg_left hj (sq_nonneg (1 - θ (φ1 (φ2 j)) b))
    calc (1 - θ (φ1 (φ2 j)) b) ^ 2 = (1 - θ (φ1 (φ2 j)) b) ^ 2 * (α * p ^ 2 / 2) * (2 / (α * p ^ 2)) := by field_simp
      _ ≤ K / w (m + 1) * (D (φ1 (φ2 j))).q ^ (m + 1) * (2 / (α * p ^ 2)) := by
          refine mul_le_mul_of_nonneg_right (h15.trans (le_trans (le_of_eq ?_) h13)) (by positivity)
          ring
      _ = _ := by ring
  refine ⟨_, hφ, b, max C2 (K / w (m + 1) * (2 / (α * p ^ 2))), hbm, h10, hb2 ▸ h5 b hbm,
    fun c hc hcb => h9 c hc hcb ▸ h5 c hc, lt_max_of_lt_left hC2p, ?_, ?_⟩
  · filter_upwards [h8] with j hj c hc hcb
    exact (hj c hc hcb).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · filter_upwards [h12] with j hj
    exact hj.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (L2.ok j).q_pos.le _))

end SemicircleCriterionSparseRandomPrincipalSubmatrices

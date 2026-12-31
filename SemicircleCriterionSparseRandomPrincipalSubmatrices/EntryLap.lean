/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.EdgeSum

/-!
# The Laplace transform of the sampled entry power

The marked edge estimate along a sequence, for the entries above the slow level, and the vanishing contribution
of the other entries.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Finset Filter Topology Matrix

theorem sum_symm_upper {n : ℕ} {f : Fin n → Fin n → ℝ} (hs : ∀ i l, f i l = f l i) (hd : ∀ i, f i i = 0) :
    ∑ i, ∑ l, f i l = 2 * ∑ e ∈ upper n, f e.1 e.2 := by
  have h1 : ∀ i l : Fin n, f i l = (if i < l then f i l else 0) + if l < i then f l i else 0 := fun i l => by
    rcases lt_trichotomy i l with h | h | h
    · simp [h, h.not_gt]
    · subst h; simp [hd]
    · simp [h, h.not_gt, hs i l]
  rw [sum_upper]
  calc ∑ i, ∑ l, f i l = ∑ i, ∑ l, ((if i < l then f i l else 0) + if l < i then f l i else 0) :=
        sum_congr rfl fun i _ => sum_congr rfl fun l _ => h1 i l
    _ = ∑ i, ∑ l, (if i < l then f i l else 0) + ∑ i, ∑ l, (if l < i then f l i else 0) := by
        simp only [sum_add_distrib]
    _ = _ := by rw [sum_comm (f := fun i l : Fin n => if l < i then f l i else 0)]; ring

theorem abs_exp_neg_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := fun a b ha hab => by
    have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    have h2 := Real.add_one_le_exp (a - b)
    have h3 : Real.exp (-b) = Real.exp (a - b) * Real.exp (-a) := by rw [← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h5 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-a)).le
    have h6 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ b - a)
    rw [h3]; linarith
  rcases le_total x y with h | h
  · exact key x y hx h
  · rw [abs_sub_comm, abs_sub_comm x]; exact key y x hy h

namespace Sep
variable {n k : ℕ → ℕ} {X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s K t p : ℝ} {T U : ℕ → ℝ}
variable (H : Sep n k X s K t p T U)
include H

/-- The cost of an entry. -/
def cost (r : ℝ) (j : ℕ) (i l : Fin (n j)) : ℝ := 2 * r * |H.C j i l| ^ p / k j

/-- The mark probability of an entry above the slow level. -/
def mark (r : ℝ) (j : ℕ) (i l : Fin (n j)) : ℝ :=
  if T j < |H.C j i l| then 1 - Real.exp (-H.cost r j i l) else 0

variable {r : ℝ} (hr : 0 < r)
include hr

theorem cost_nonneg (j : ℕ) (i l : Fin (n j)) : 0 ≤ H.cost r j i l := by rw [cost]; positivity

theorem mark_mem (j : ℕ) (i l : Fin (n j)) : 0 ≤ H.mark r j i l ∧ H.mark r j i l ≤ 1 := by
  have h1 := H.cost_nonneg hr j i l
  have h2 : Real.exp (-H.cost r j i l) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h3 := Real.exp_pos (-H.cost r j i l)
  rw [mark]; split_ifs <;> constructor <;> linarith

omit hr in
theorem mark_rare (j : ℕ) : Rare (2 * frac (k j) (n j)) (4 * (K / T j ^ 2)) (H.mark r j) := by
  intro e he
  have hT := H.Tpos j
  have h0 := (mem_filter.1 he).2
  refine ⟨others (T j) (H.C j) e.1 e.2, ?_, fun e' he' hne hz hor => ?_⟩
  · have := card_others_le hT (H.q_pos j) (H.C_rows j) e.1 e.2
    rw [mul_div_assoc] at this
    linarith
  · have h1 := (mem_filter.1 he').2
    have h2 : T j < |H.C j e'.1 e'.2| := by
      by_contra h; exact hz (by rw [mark, ite_eq_right h])
    have h3 : e'.2 ∈ nb (T j) (H.C j) e'.1 := mem_filter.2 ⟨mem_univ _, h2⟩
    have h4 : e'.1 ∈ nb (T j) (H.C j) e'.2 := mem_filter.2 ⟨mem_univ _, by rwa [(H.C_symm j).apply]⟩
    have hoth : ∀ x a, (a = e.1 ∨ a = e.2) → x ∈ nb (T j) (H.C j) a → x ≠ e.1 → x ≠ e.2 →
        x ∈ others (T j) (H.C j) e.1 e.2 := fun x a ha hx hx1 hx2 => by
      refine mem_sdiff.2 ⟨?_, by simp [hx1, hx2]⟩
      rcases ha with rfl | rfl
      · exact mem_union_left _ hx
      · exact mem_union_right _ hx
    rcases hor with h | h | h | h
    · have a1 : e'.2 ≠ e.1 := by rw [← h]; exact h1.ne'
      have a2 : e'.2 ≠ e.2 := fun h' => hne (Prod.ext h h')
      exact Or.inr ⟨hoth _ _ (Or.inl h) h3 a1 a2, a1, a2⟩
    · have a1 : e'.2 ≠ e.1 := by have : e.1 < e'.2 := h0.trans (h ▸ h1)
                                 exact this.ne'
      have a2 : e'.2 ≠ e.2 := by rw [← h]; exact h1.ne'
      exact Or.inr ⟨hoth _ _ (Or.inr h) h3 a1 a2, a1, a2⟩
    · have a1 : e'.1 ≠ e.1 := by rw [← h]; exact h1.ne
      have a2 : e'.1 ≠ e.2 := by have : e'.1 < e.2 := (h ▸ h1 : e'.1 < e.1).trans h0
                                 exact this.ne
      exact Or.inl ⟨hoth _ _ (Or.inl h) h4 a1 a2, a1, a2⟩
    · have a2 : e'.1 ≠ e.2 := by rw [← h]; exact h1.ne
      have a1 : e'.1 ≠ e.1 := fun h' => hne (Prod.ext h' h)
      exact Or.inl ⟨hoth _ _ (Or.inr h) h4 a1 a2, a1, a2⟩

omit hr in
/-- The no-mark probability for rates that change along the sequence. -/
theorem keep_lim {ρ : ℕ → ℝ} (hρ : ∀ j, 0 < ρ j) : Tendsto (fun j => sampleMean (k j) (keepProd (H.mark (ρ j) j) (upper (n j))) -
    Real.exp (-(frac (k j) (n j) ^ 2 * ∑ e ∈ upper (n j), H.mark (ρ j) j e.1 e.2))) atTop (𝓝 0) := by
  have h1 := exc_lim H.samp.size
  have h2 := H.hub_rate_lim.const_mul 4
  rw [mul_zero] at h2
  have h3 := H.samp.sparse
  have h4 : Tendsto (fun j => 2 / √(k j : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp H.samp.size))
  refine squeeze_zero_norm' (a := fun j => 2 * (3 * exc (k j) + 4 * (K / T j ^ 2) + 32 * frac (k j) (n j) ^ 2) +
    2 / √(k j : ℝ)) ?_ ?_
  · filter_upwards [h1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8),
      h2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8),
      h3.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)] with j j1 j2 j3
    have hz0 := fun i l => (H.mark_mem (hρ j) j i l).1
    have hz1 := fun i l => (H.mark_mem (hρ j) j i l).2
    have hη : 0 ≤ 4 * (K / T j ^ 2) := by have := H.K_nonneg; positivity
    have a1 := edges_up (H.samp.one_le j) (H.samp.le j) hz0 hz1 hη j2 j1 j3 (H.mark_rare j)
    have a2 := edges_lo (H.samp.one_le j) (H.samp.le j) hz0 hz1 hη j2 j1 j3 (H.mark_rare j)
    have a3 := sq_nonneg (frac (k j) (n j))
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h5 := ((((h1.const_mul 3).add h2).add ((h3.pow 2).const_mul 32)).const_mul 2).add h4
    simpa using h5

/-- The cost of the entries up to the slow level. -/
theorem low_cost (j : ℕ) (i l : Fin (n j)) :
    0 ≤ (if T j < |H.C j i l| then 0 else H.cost r j i l) ∧
      (if T j < |H.C j i l| then 0 else H.cost r j i l) = 2 * r / k j * |low (T j) (H.C j) i l| ^ p := by
  have hp := H.two_lt
  refine ⟨by split_ifs; exacts [le_rfl, H.cost_nonneg hr j i l], ?_⟩
  rw [low, of_apply]
  by_cases h : T j < |H.C j i l|
  · rw [ite_eq_left h, ite_eq_right (not_le.2 h), abs_zero_rpow (by linarith), mul_zero]
  · rw [ite_eq_right h, ite_eq_left (not_lt.1 h), cost]; ring

theorem low_symm_sum (j : ℕ) (S : Finset (Fin (n j))) :
    ∑ e ∈ upper (n j), (if e.1 ∈ S ∧ e.2 ∈ S then (if T j < |H.C j e.1 e.2| then 0 else H.cost r j e.1 e.2) else 0) =
      r / k j * ∑ i, ∑ l, |pad S (low (T j) (H.C j)) i l| ^ p := by
  have hp := H.two_lt
  have sP := pad_symm (low_symm (U := T j) (H.C_symm j)) S
  rw [sum_symm_upper (f := fun i l => |pad S (low (T j) (H.C j)) i l| ^ p) (fun i l => by rw [sP.apply])
    (fun i => by rw [pad_apply, low, of_apply, H.C_diag, ite_self, ite_self, abs_zero_rpow (by linarith)]),
    ← mul_assoc, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [pad_apply]
  split_ifs with h1 h2
  · have := (H.low_cost hr j e.1 e.2).2
    rw [ite_eq_left h2] at this
    rw [show r / k j * 2 = 2 * r / k j by ring]; exact this
  · have := (H.low_cost hr j e.1 e.2).2
    rw [ite_eq_right h2] at this
    rw [show r / k j * 2 = 2 * r / k j by ring]; exact this
  · rw [abs_zero_rpow (by linarith), mul_zero]

omit hr in
/-- The Laplace transform of the sampled entry power, at bounded rates that change along the sequence. -/
theorem entry_lim_seq {ρ : ℕ → ℝ} (hρ : ∀ j, 0 < ρ j) {R : ℝ} (hR : ∀ j, ρ j ≤ R) : Tendsto (fun j =>
    sampleMean (k j) (fun S => Real.exp (-(ρ j * ((∑ i ∈ S, ∑ l ∈ S, |H.C j i l| ^ p) / k j)))) -
      Real.exp (-(frac (k j) (n j) ^ 2 * ∑ i, ∑ l, if i < l then 1 - Real.exp (-H.cost (ρ j) j i l) else 0))) atTop (𝓝 0) := by
  have hp := H.two_lt
  have hp0 : 0 < p := by linarith
  have h1 := H.keep_lim hρ
  have h2 := H.low_lim.const_mul (2 * R)
  rw [mul_zero] at h2
  refine squeeze_zero_norm (fun j => ?_) (by simpa using h1.norm.add h2)
  have hk := H.k_pos j
  have hr := hρ j
  have hrR := hR j
  generalize ρ j = r at hr hrR ⊢
  set q := frac (k j) (n j) with hq
  set lo := ∑ i, ∑ l, |low (T j) (H.C j) i l| ^ p with hlo
  -- the samples
  have a1 : ∀ S : Finset (Fin (n j)), |Real.exp (-(r * ((∑ i ∈ S, ∑ l ∈ S, |H.C j i l| ^ p) / k j))) -
      keepProd (H.mark r j) (upper (n j)) S| ≤ r / k j * ∑ i, ∑ l, |pad S (low (T j) (H.C j)) i l| ^ p := by
    intro S
    have e1 : r * ((∑ i ∈ S, ∑ l ∈ S, |H.C j i l| ^ p) / k j) =
        ∑ e ∈ upper (n j), if e.1 ∈ S ∧ e.2 ∈ S then H.cost r j e.1 e.2 else 0 := by
      rw [← sum_pad_entry S _ hp0, sum_symm_upper (f := fun i l => |pad S (H.C j) i l| ^ p)
        (fun i l => by rw [(pad_symm (H.C_symm j) S).apply])
        (fun i => by rw [pad_apply, H.C_diag, ite_self, abs_zero_rpow hp0]), mul_div_assoc', mul_sum, mul_sum, sum_div]
      refine sum_congr rfl fun e _ => ?_
      rw [pad_apply, cost]
      split_ifs
      · ring
      · rw [abs_zero_rpow hp0]; ring
    have e2 : keepProd (H.mark r j) (upper (n j)) S = Real.exp (-∑ e ∈ upper (n j),
        if e.1 ∈ S ∧ e.2 ∈ S then (if T j < |H.C j e.1 e.2| then H.cost r j e.1 e.2 else 0) else 0) := by
      rw [← sum_neg_distrib, Real.exp_sum, keepProd]
      refine prod_congr rfl fun e _ => ?_
      rw [mark]
      split_ifs <;> simp
    rw [e1, e2]
    refine (abs_exp_neg_sub_le (sum_nonneg fun e _ => ?_) (sum_nonneg fun e _ => ?_)).trans (le_of_eq ?_)
    · split_ifs; exacts [H.cost_nonneg hr j _ _, le_rfl]
    · split_ifs; exacts [H.cost_nonneg hr j _ _, le_rfl, le_rfl]
    · rw [← sum_sub_distrib, ← H.low_symm_sum hr j S, abs_of_nonneg]
      · refine sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
      · refine sum_nonneg fun e _ => ?_
        split_ifs
        · simp
        · simpa using H.cost_nonneg hr j _ _
        · simp
  have a2 : |sampleMean (k j) (fun S => Real.exp (-(r * ((∑ i ∈ S, ∑ l ∈ S, |H.C j i l| ^ p) / k j)))) -
      sampleMean (k j) (keepProd (H.mark r j) (upper (n j)))| ≤ r / k j * (q ^ 2 * lo) := by
    rw [← sampleMean_sub]
    refine (abs_sampleMean_le _ _).trans ((sampleMean_mono fun S _ => a1 S).trans ?_)
    rw [sampleMean_mul_left]
    exact mul_le_mul_of_nonneg_left (mean_pad_sum (H.samp.one_le j) (H.samp.le j)
      (fun i => by rw [low, of_apply, H.C_diag, ite_self]) hp0) (by positivity)
  -- the exponents
  have a3 : |Real.exp (-(q ^ 2 * ∑ e ∈ upper (n j), H.mark r j e.1 e.2)) -
      Real.exp (-(q ^ 2 * ∑ i, ∑ l, if i < l then 1 - Real.exp (-H.cost r j i l) else 0))| ≤ r / k j * (q ^ 2 * lo) := by
    rw [← sum_upper fun i l => 1 - Real.exp (-H.cost r j i l)]
    have hc : ∀ e : Fin (n j) × Fin (n j), 0 ≤ 1 - Real.exp (-H.cost r j e.1 e.2) := fun e => by
      have := H.cost_nonneg hr j e.1 e.2
      have h2 : Real.exp (-H.cost r j e.1 e.2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
    refine (abs_exp_neg_sub_le (mul_nonneg (sq_nonneg _) (sum_nonneg fun e _ => (H.mark_mem hr j _ _).1))
      (mul_nonneg (sq_nonneg _) (sum_nonneg fun e _ => hc e))).trans ?_
    rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (sq_nonneg q)]
    have h3 := H.low_symm_sum hr j univ
    simp only [mem_univ, and_self, ite_true, pad_univ] at h3
    have h4 : r / k j * (q ^ 2 * lo) = q ^ 2 * (r / k j * lo) := by ring
    rw [h4, hlo, ← h3]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)) (sq_nonneg q)
    rw [mark]
    split_ifs
    · simp
    · rw [zero_sub, abs_neg, abs_of_nonneg (hc e)]
      linarith [Real.add_one_le_exp (-H.cost r j e.1 e.2)]
  rw [Real.norm_eq_abs]
  have a4 := abs_add_three (sampleMean (k j) (fun S => Real.exp (-(r * ((∑ i ∈ S, ∑ l ∈ S, |H.C j i l| ^ p) / k j)))) -
      sampleMean (k j) (keepProd (H.mark r j) (upper (n j))))
    (sampleMean (k j) (keepProd (H.mark r j) (upper (n j))) - Real.exp (-(q ^ 2 * ∑ e ∈ upper (n j), H.mark r j e.1 e.2)))
    (Real.exp (-(q ^ 2 * ∑ e ∈ upper (n j), H.mark r j e.1 e.2)) -
      Real.exp (-(q ^ 2 * ∑ i, ∑ l, if i < l then 1 - Real.exp (-H.cost r j i l) else 0)))
  rw [sub_add_sub_cancel, sub_add_sub_cancel] at a4
  refine a4.trans ?_
  have h5 : 2 * r * (q ^ 2 * lo / k j) = r / k j * (q ^ 2 * lo) + r / k j * (q ^ 2 * lo) := by ring
  have h6 : 2 * r * (q ^ 2 * lo / k j) ≤ 2 * R * (q ^ 2 * lo / k j) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- **The Laplace transform of the sampled entry power.** -/
theorem entry_lim : Tendsto (fun j =>
    sampleMean (k j) (fun S => Real.exp (-(r * ((∑ i ∈ S, ∑ l ∈ S, |H.C j i l| ^ p) / k j)))) -
      Real.exp (-(frac (k j) (n j) ^ 2 * ∑ i, ∑ l, if i < l then 1 - Real.exp (-H.cost r j i l) else 0))) atTop (𝓝 0) :=
  H.entry_lim_seq (ρ := fun _ => r) (fun _ => hr) fun _ => le_rfl

end Sep

end SemicircleCriterionSparseRandomPrincipalSubmatrices

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Expand

/-!
# The minimum of a loss that is close to its limit

The statements for sequences are turned into statements for one functional: when the truncated moments and the
weighted top power are close to their limits, the minimum of the loss is close to the limit value.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Finset Filter Topology Polynomial

/-- The infimum of the loss. -/
def Dat.opt (D : Dat) (m : ℕ) (w : ℕ → ℝ) : ℝ := ⨅ θ, D.loss m w θ

/-- The weighted top power. -/
def Dat.top (D : Dat) (m : ℕ) : ℝ := D.N fun y => D.lam y ^ 2 * y ^ (2 * m)

/-- The weighted powers below the top one converge when the top one is bounded. -/
theorem low_powers {D : ℕ → Dat} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (L : Lim D α) {m : ℕ} {M : ℝ}
    (hM : ∀ᶠ j in atTop, (D j).top m ≤ M) {l : ℕ} (hl : l < 2 * m) :
    Tendsto (fun j => (D j).N fun y => (D j).lam y ^ 2 * y ^ l) atTop (𝓝 (α ^ 2 * smom (α * (1 - α)) l)) := by
  have hs : 0 < α * (1 - α) := mul_pos hα.1 (by linarith [hα.2])
  set s := α * (1 - α) with hsd
  have h1 : Tendsto (fun j => (D j).N fun y => chi s y * ((D j).lam y ^ 2 * y ^ l)) atTop (𝓝 (α ^ 2 * smom s l)) := by
    have h2 : ∀ j, (D j).N (fun y => chi s y * ((D j).lam y ^ 2 * y ^ l)) =
        (D j).a ^ 2 * (D j).N (fun y => chi s y * y ^ l) +
          (2 * (D j).a * √(D j).q * (D j).N (fun y => chi s y * y ^ (l + 1)) +
            √(D j).q ^ 2 * (D j).N (fun y => chi s y * y ^ (l + 2))) := fun j => by
      rw [← (L.ok j).mul, ← (L.ok j).mul, ← (L.ok j).mul, ← (L.ok j).add, ← (L.ok j).add]
      congr 1; ext y; rw [Dat.lam]; ring
    simp only [h2]
    have h3 := ((L.a.pow 2).mul (L.T l)).add (((((L.a.const_mul 2).mul L.r).mul (L.T (l + 1)))).add
      ((L.r.pow 2).mul (L.T (l + 2))))
    simpa using h3
  have h4 : Tendsto (fun j => (D j).N fun y => 1 - chi s y) atTop (𝓝 0) := by
    have h5 : ∀ j, (D j).N (fun y => 1 - chi s y) = 1 - (D j).N fun y => chi s y * y ^ 0 := fun j => by
      have h6 := (L.ok j).add (fun y => 1 - chi s y) fun y => chi s y * y ^ 0
      simp only [pow_zero, mul_one, sub_add_cancel, (L.ok j).one] at h6 ⊢
      linarith
    simp only [h5]
    have h7 := (L.T 0).const_sub 1
    rwa [smom_zero hs, sub_self] at h7
  have h5 : Tendsto (fun j => (D j).N fun y => (1 - chi s y) * ((D j).lam y ^ 2 * |y| ^ l)) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun x hx => Eventually.of_forall fun j => hx.trans_le ((L.ok j).nonneg fun y _ _ =>
      mul_nonneg (by linarith [chi_le_one s y]) (by positivity)), fun ε hε => ?_⟩
    set R := 2 * (|M| + 1) / ε + 1 with hR
    have hR1 : 1 ≤ R := le_add_of_nonneg_left (by positivity)
    have h6 : Tendsto (fun j => R ^ l * (D j).N fun y => 1 - chi s y) atTop (𝓝 (R ^ l * 0)) := h4.const_mul _
    rw [mul_zero] at h6
    filter_upwards [hM, h6.eventually_lt_const (by linarith : 0 < ε / 2)] with j hj h7
    have hok := L.ok j
    have h8 : (D j).N (fun y => (1 - chi s y) * ((D j).lam y ^ 2 * |y| ^ l)) ≤
        R ^ l * (D j).N (fun y => 1 - chi s y) + 1 / R * (D j).top m := by
      rw [Dat.top, ← hok.mul, ← hok.mul, ← hok.add]
      refine hok.mono _ _ fun y y0 y1 => ?_
      have h9 : 0 ≤ 1 - chi s y := by linarith [chi_le_one s y]
      have h10 : 1 - chi s y ≤ 1 := by linarith [chi_nonneg s y]
      have h11 : (D j).lam y ^ 2 ≤ 1 := pow_le_one₀ y0 y1
      have h12 : y ^ (2 * m) = |y| ^ (2 * m) := by rw [pow_mul, pow_mul, sq_abs]
      rcases le_total |y| R with h13 | h13
      · have h14 : (D j).lam y ^ 2 * |y| ^ l ≤ 1 * R ^ l :=
          mul_le_mul h11 (pow_le_pow_left₀ (abs_nonneg _) h13 _) (by positivity) zero_le_one
        have h15 := mul_le_mul_of_nonneg_left h14 h9
        have h16 : 0 ≤ 1 / R * ((D j).lam y ^ 2 * y ^ (2 * m)) := by rw [h12]; positivity
        linarith
      · have h14 : |y| ^ l ≤ 1 / R * |y| ^ (2 * m) := by
          rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
          calc |y| ^ l * R ≤ |y| ^ l * |y| := mul_le_mul_of_nonneg_left h13 (by positivity)
            _ = |y| ^ (l + 1) := (pow_succ _ _).symm
            _ ≤ _ := pow_le_pow_right₀ (hR1.trans h13) hl
        have h15 := mul_le_mul_of_nonneg_left h14 (sq_nonneg ((D j).lam y))
        have h16 := mul_le_of_le_one_left (by positivity : 0 ≤ (D j).lam y ^ 2 * |y| ^ l) h10
        have h17 : 0 ≤ R ^ l * (1 - chi s y) := mul_nonneg (by positivity) h9
        rw [h12]; linarith
    have h18 : 1 / R * (D j).top m ≤ ε / 2 := by
      have h19 : (D j).top m ≤ |M| + 1 := hj.trans ((le_abs_self M).trans (by linarith))
      rw [one_div, inv_mul_le_iff₀ (by linarith)]
      have h20 : (R - 1) * ε = 2 * (|M| + 1) := by rw [hR]; field_simp; ring
      nlinarith
    linarith
  have h6 : Tendsto (fun j => (D j).N fun y => (1 - chi s y) * ((D j).lam y ^ 2 * y ^ l)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ?_) h5
    rw [Real.norm_eq_abs, abs_le]
    have hok := L.ok j
    have h7 : ∀ y, |(1 - chi s y) * ((D j).lam y ^ 2 * y ^ l)| = (1 - chi s y) * ((D j).lam y ^ 2 * |y| ^ l) := fun y => by
      rw [abs_mul, abs_mul, abs_pow, abs_pow, sq_abs, abs_of_nonneg (by linarith [chi_le_one s y] : 0 ≤ 1 - chi s y)]
    constructor
    · have h8 := hok.mono (fun y => (-1) * ((1 - chi s y) * ((D j).lam y ^ 2 * |y| ^ l)))
        (fun y => (1 - chi s y) * ((D j).lam y ^ 2 * y ^ l)) fun y _ _ => by
          rw [← h7]; linarith [neg_abs_le ((1 - chi s y) * ((D j).lam y ^ 2 * y ^ l))]
      rw [hok.mul] at h8; linarith
    · exact hok.mono _ _ fun y _ _ => by rw [← h7]; exact le_abs_self _
  have h7 := h1.add h6
  rw [add_zero] at h7
  refine h7.congr fun j => ?_
  rw [← (L.ok j).add]
  congr 1; ext y; ring

/-- All convergent weighted powers from the top one. -/
theorem all_powers {D : ℕ → Dat} {α ℓ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (L : Lim D α) {m : ℕ}
    (hM : Tendsto (fun j => (D j).top m) atTop (𝓝 (α ^ 2 * smom (α * (1 - α)) (2 * m) + ℓ))) (l : ℕ) (hl : l ≤ 2 * m) :
    Tendsto (fun j => (D j).N fun y => (D j).lam y ^ 2 * y ^ l) atTop (𝓝 (tau α ℓ m l)) := by
  rcases hl.eq_or_lt with h | h
  · subst h; rw [tau, ite_eq_left rfl]; exact hM
  · rw [tau, ite_eq_right h.ne, add_zero]
    exact low_powers hα L (hM.eventually_le_const (lt_add_one _)) h

/-- The data are close to the limit, up to `δ`. -/
structure Dat.Near (D : Dat) (α δ : ℝ) : Prop where
  ok : D.OK
  q : D.q ≤ δ
  a : |D.a - α| ≤ δ
  κ : |D.κ * D.q - α| ≤ δ
  T : ∀ u : ℕ, u * δ ≤ 1 → |(D.N fun y => chi (α * (1 - α)) y * y ^ u) - smom (α * (1 - α)) u| ≤ δ

theorem rate_pos (j : ℕ) : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity

theorem lim_of_near {D : ℕ → Dat} {α : ℝ} (h : ∀ j : ℕ, (D j).Near α (1 / ((j : ℝ) + 1))) : Lim D α := by
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 : ∀ {f : ℕ → ℝ} {c : ℝ}, (∀ᶠ j : ℕ in atTop, |f j - c| ≤ 1 / ((j : ℝ) + 1)) → Tendsto f atTop (𝓝 c) := fun hf => by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hf h0)
  refine ⟨fun j => (h j).ok, h1 (Eventually.of_forall fun j => ?_), h1 (Eventually.of_forall fun j => (h j).a),
    h1 (Eventually.of_forall fun j => (h j).κ), fun u => h1 ?_⟩
  · rw [sub_zero, abs_of_pos (h j).ok.q_pos]; exact (h j).q
  · filter_upwards [eventually_ge_atTop u] with j hj
    refine (h j).T u ?_
    rw [mul_one_div, div_le_one (by positivity)]
    have : (u : ℝ) ≤ j := by exact_mod_cast hj
    linarith

theorem opt_le {D : Dat} (h : D.OK) {m : ℕ} {w : ℕ → ℝ} (hw : ∀ i ∈ Icc 2 (m + 1), 0 ≤ w i) (θ : ℕ → ℝ) :
    D.opt m w ≤ D.loss m w θ := ciInf_le ⟨0, Set.forall_mem_range.2 fun θ => h.loss_nonneg hw θ⟩ θ

/-- **The minimum of the loss of one functional** that is close to the limit. -/
theorem near_opt {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ} (hm : 1 ≤ m) {w : ℕ → ℝ}
    (hw : ∀ i ∈ Icc 2 (m + 1), 0 ≤ w i) (hw1 : 0 < w (m + 1)) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : Dat, D.Near α δ → ∀ ℓ : ℝ, |ℓ| ≤ M →
      |D.top m - (α ^ 2 * smom (α * (1 - α)) (2 * m) + ℓ)| ≤ δ →
      |D.opt m w - (limitOptimum α m w + topFactor α m w * ℓ)| ≤ ε := by
  by_contra hcon
  push Not at hcon
  choose D hD ℓ hℓ hT hbad using fun j : ℕ => hcon (1 / ((j : ℝ) + 1)) (rate_pos j)
  have L := lim_of_near hD
  obtain ⟨ℓ0, _, φ, hφ, hlim⟩ := (isCompact_Icc (a := -M) (b := M)).tendsto_subseq fun j => abs_le.1 (hℓ j)
  set c := topFactor α m w with hc
  set B := limitOptimum α m w with hB
  have hcl : Tendsto (fun j => B + c * ℓ (φ j)) atTop (𝓝 (B + c * ℓ0)) := (hlim.const_mul c).const_add B
  have L1 := L.comp hφ
  have hT1 : Tendsto (fun j => (D (φ j)).top m) atTop (𝓝 (α ^ 2 * smom (α * (1 - α)) (2 * m) + ℓ0)) := by
    have h1 : Tendsto (fun j => (D j).top m - (α ^ 2 * smom (α * (1 - α)) (2 * m) + ℓ j)) atTop (𝓝 0) :=
      squeeze_zero_norm hT (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h2 := (h1.comp hφ.tendsto_atTop).add ((hlim.const_add (α ^ 2 * smom (α * (1 - α)) (2 * m))))
    rw [zero_add] at h2
    refine h2.congr fun j => ?_
    simp only [Function.comp]; ring
  have hW := all_powers hα L1 hT1
  obtain ⟨t, ht⟩ := limit_attained α hα m w hw
  have hBt : limitLoss α m w t = B := (isLeast_of_attained ⟨t, ht⟩).unique ⟨⟨t, rfl⟩, Set.forall_mem_range.2 ht⟩ |>.symm
  obtain ⟨θ, hθ⟩ := upper_loss hα L1 hW hm w t
  rw [hBt] at hθ
  have h3 : ∀ᶠ j in atTop, (D (φ j)).opt m w < B + c * ℓ0 + ε / 2 := by
    filter_upwards [hθ.eventually_lt_const (by linarith : B + c * ℓ0 < B + c * ℓ0 + ε / 2)] with j hj
    exact (opt_le (L1.ok j) hw _).trans_lt hj
  obtain ⟨J, hJ⟩ := eventually_atTop.1 h3
  have hψ : StrictMono fun j => φ (j + J) := hφ.comp fun a b hab => by simpa using hab
  have L2 := L.comp hψ
  choose η hη using fun j => exists_lt_of_ciInf_lt
    (show (⨅ θ, (D (φ (j + J))).loss m w θ) < (D (φ (j + J))).opt m w + ε / 4 from lt_add_of_pos_right _ (by linarith))
  have h4 : ∀ j, (D (φ (j + J))).loss m w (η j) ≤ B + c * ℓ0 + ε := fun j => by
    linarith [hη j, hJ (j + J) (Nat.le_add_left _ _)]
  have hW2 : ∀ l ≤ 2 * m, Tendsto (fun j => (D (φ (j + J))).N fun y => (D (φ (j + J))).lam y ^ 2 * y ^ l) atTop
      (𝓝 (tau α ℓ0 m l)) := fun l hl => (hW l hl).comp (tendsto_add_atTop_nat J)
  obtain ⟨χ, hχ, h5⟩ := lower_loss hα L2 hm hW2 hw hw1 h4 (by linarith : 0 < ε / 4)
  have h6 := (hcl.comp ((tendsto_add_atTop_nat J).comp hχ.tendsto_atTop)).eventually
    (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 4))
  obtain ⟨j, h7, h8⟩ := (h5.and h6).exists
  rw [Real.dist_eq] at h8
  simp only [Function.comp] at h8
  have h9 := abs_lt.1 h8
  have h10 := hη (χ j)
  have h11 := hJ (χ j + J) (Nat.le_add_left _ _)
  have h12 := hbad (φ (χ j + J))
  rw [lt_abs] at h12
  rcases h12 with h12 | h12 <;> linarith [h9.1, h9.2]

/-- **A bounded minimum bounds the weighted top power.** -/
theorem near_top {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ} (hm : 1 ≤ m) {w : ℕ → ℝ}
    (hw : ∀ i ∈ Icc 2 (m + 1), 0 ≤ w i) (hw1 : 0 < w (m + 1)) (K : ℝ) :
    ∃ δ M : ℝ, 0 < δ ∧ ∀ D : Dat, D.Near α δ → D.opt m w ≤ K → D.top m ≤ M := by
  by_contra hcon
  push Not at hcon
  choose D hD hK hbad using fun j : ℕ => hcon (1 / ((j : ℝ) + 1)) j (rate_pos j)
  have L := lim_of_near hD
  choose η hη using fun j => exists_lt_of_ciInf_lt
    (show (⨅ θ, (D j).loss m w θ) < (D j).opt m w + 1 from lt_add_one _)
  obtain ⟨φ, hφ, M, hM⟩ := bounded_top hα L hm hw hw1 (θ := η) (K := K + 1) fun j => by linarith [hη j, hK j]
  obtain ⟨N, hN⟩ := exists_nat_ge M
  obtain ⟨j, h1, h2⟩ := (hM.and (eventually_ge_atTop N)).exists
  have h3 := hbad (φ j)
  have h4 : (N : ℝ) ≤ φ j := by exact_mod_cast h2.trans (hφ.le_apply)
  exact absurd (h3.trans_le h1) (not_lt.2 (hN.trans h4))

end SemicircleCriterionSparseRandomPrincipalSubmatrices

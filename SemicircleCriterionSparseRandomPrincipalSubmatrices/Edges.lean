/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Size
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Match

/-!
# The probability that no marked edge is sampled

For a graph whose degrees are small against `1/q`, the mean of the product of `1 - z_e` over the sampled edges is
close to `exp (-q² ∑ z_e)`, whatever the size of the sum. The edges are added one at a time: a new edge changes the
mean by the factor `1 - u² z_e` up to the chance that a neighboring index is sampled.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Finset Filter Topology

section bern
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The product of the factors of the sampled edges. -/
def keepProd (z : ι → ι → ℝ) (E : Finset (ι × ι)) (S : Finset ι) : ℝ :=
  ∏ e ∈ E, if e.1 ∈ S ∧ e.2 ∈ S then 1 - z e.1 e.2 else 1

variable {z : ι → ι → ℝ} (hz0 : ∀ i l, 0 ≤ z i l) (hz1 : ∀ i l, z i l ≤ 1)
include hz0 hz1

theorem factor_mem (e : ι × ι) (S : Finset ι) : 0 ≤ (if e.1 ∈ S ∧ e.2 ∈ S then 1 - z e.1 e.2 else 1) ∧
    (if e.1 ∈ S ∧ e.2 ∈ S then 1 - z e.1 e.2 else 1) ≤ 1 := by
  have h1 := hz0 e.1 e.2
  have h2 := hz1 e.1 e.2
  split_ifs <;> constructor <;> linarith

theorem keepProd_nonneg (E : Finset (ι × ι)) (S : Finset ι) : 0 ≤ keepProd z E S :=
  prod_nonneg fun e _ => (factor_mem hz0 hz1 e S).1

theorem keepProd_le_one (E : Finset (ι × ι)) (S : Finset ι) : keepProd z E S ≤ 1 :=
  prod_le_one₀ (fun e _ => (factor_mem hz0 hz1 e S).1) fun e _ => (factor_mem hz0 hz1 e S).2

theorem keepProd_anti (E : Finset (ι × ι)) {S S' : Finset ι} (h : S ⊆ S') : keepProd z E S' ≤ keepProd z E S := by
  refine prod_le_prod₀ (fun e _ => (factor_mem hz0 hz1 e S').1) fun e _ => ?_
  by_cases h1 : e.1 ∈ S ∧ e.2 ∈ S
  · rw [ite_eq_left h1, ite_eq_left ⟨h h1.1, h h1.2⟩]
  · rw [ite_eq_right h1]; exact (factor_mem hz0 hz1 e S').2

/-- Adding the two ends of an edge changes the product only if a neighbor is sampled. -/
theorem keepProd_insert (E : Finset (ι × ι)) (S M : Finset ι) (i l : ι)
    (hM : ∀ e ∈ E, z e.1 e.2 ≠ 0 → (e.1 = i ∨ e.1 = l ∨ e.2 = i ∨ e.2 = l) →
      (e.1 ∈ M ∧ e.1 ≠ i ∧ e.1 ≠ l) ∨ (e.2 ∈ M ∧ e.2 ≠ i ∧ e.2 ≠ l)) :
    keepProd z E S - ∑ v ∈ M, (if v ∈ S then keepProd z E S else 0) ≤
      keepProd z E (insert i (insert l S)) := by
  have h0 := keepProd_nonneg hz0 hz1 E S
  have h1 := keepProd_nonneg hz0 hz1 E (insert i (insert l S))
  by_cases h : ∃ v ∈ M, v ∈ S
  · obtain ⟨v, hv, hvS⟩ := h
    have h2 := single_le_sum (f := fun v => if v ∈ S then keepProd z E S else 0)
      (fun v _ => by split_ifs <;> [exact h0; exact le_rfl]) hv
    rw [ite_eq_left hvS] at h2
    linarith
  · push Not at h
    rw [sum_eq_zero fun v hv => ite_eq_right (h v hv), sub_zero]
    refine le_of_eq (prod_congr rfl fun e he => ?_)
    by_cases hz : z e.1 e.2 = 0
    · rw [hz, sub_zero, ite_self, ite_self]
    by_cases h3 : e.1 ∈ S ∧ e.2 ∈ S
    · rw [ite_eq_left h3, ite_eq_left ⟨mem_insert_of_mem (mem_insert_of_mem h3.1),
        mem_insert_of_mem (mem_insert_of_mem h3.2)⟩]
    · rw [ite_eq_right h3, ite_eq_right]
      rintro ⟨h4, h5⟩
      simp only [mem_insert] at h4 h5
      have h6 := hM e he hz (by tauto)
      rcases h6 with ⟨a, b, c⟩ | ⟨a, b, c⟩
      · exact h _ a (by tauto)
      · exact h _ a (by tauto)

theorem bern_keepProd {u η : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (hη0 : 0 ≤ η) (E : Finset (ι × ι)) (hne : ∀ e ∈ E, e.1 ≠ e.2)
    (hM : ∀ e ∈ E, ∃ M : Finset ι, u * #M ≤ η ∧ ∀ e' ∈ E, e' ≠ e → z e'.1 e'.2 ≠ 0 →
      (e'.1 = e.1 ∨ e'.1 = e.2 ∨ e'.2 = e.1 ∨ e'.2 = e.2) →
      (e'.1 ∈ M ∧ e'.1 ≠ e.1 ∧ e'.1 ≠ e.2) ∨ (e'.2 ∈ M ∧ e'.2 ≠ e.1 ∧ e'.2 ≠ e.2)) (hη : η ≤ 1) :
    ∏ e ∈ E, (1 - u ^ 2 * z e.1 e.2) ≤ bern u (keepProd z E) ∧
      bern u (keepProd z E) ≤ ∏ e ∈ E, (1 - u ^ 2 * (1 - η) * z e.1 e.2) := by
  induction E using Finset.induction_on with
  | empty =>
    have : keepProd z ∅ = fun _ => 1 := by ext S; simp [keepProd]
    rw [this, bern_const, prod_empty, prod_empty]
    exact ⟨le_rfl, le_rfl⟩
  | insert e E he ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun e' h => hne e' (mem_insert_of_mem h)) fun e' h =>
      let ⟨M, hM1, hM2⟩ := hM e' (mem_insert_of_mem h)
      ⟨M, hM1, fun e'' h' => hM2 e'' (mem_insert_of_mem h')⟩
    obtain ⟨M, hM1, hM2⟩ := hM e (mem_insert_self _ _)
    have hz := hz0 e.1 e.2
    have hz' := hz1 e.1 e.2
    have hu2 : u ^ 2 ≤ 1 := pow_le_one₀ h0 h1
    have hF0 : 0 ≤ bern u (keepProd z E) := bern_nonneg h0 h1 (keepProd_nonneg hz0 hz1 E)
    have e1 : bern u (keepProd z (insert e E)) = bern u (keepProd z E) -
        z e.1 e.2 * (u ^ 2 * bern u fun S => keepProd z E (insert e.1 (insert e.2 S))) := by
      rw [← bern_mem_two u (hne e (mem_insert_self _ _)), ← bern_mul_left, ← bern_sub]
      congr 1; ext S
      rw [keepProd, prod_insert he]
      split_ifs
      · rw [keepProd]; ring
      · rw [keepProd]; ring
    have e2 : bern u (fun S => keepProd z E (insert e.1 (insert e.2 S))) ≤ bern u (keepProd z E) :=
      bern_mono h0 h1 fun S => keepProd_anti hz0 hz1 E
        ((subset_insert _ _).trans (subset_insert _ _))
    have e3 : (1 - η) * bern u (keepProd z E) ≤ bern u fun S => keepProd z E (insert e.1 (insert e.2 S)) := by
      refine le_trans ?_ (bern_mono h0 h1 fun S => keepProd_insert hz0 hz1 E S M e.1 e.2 fun e' h' =>
        hM2 e' (mem_insert_of_mem h') (fun h => he (h ▸ h')))
      rw [bern_sub, bern_sum]
      have e4 : ∑ v ∈ M, bern u (fun S => if v ∈ S then keepProd z E S else 0) ≤ ∑ _v ∈ M, u * bern u (keepProd z E) := by
        refine sum_le_sum fun v _ => ?_
        rw [bern_mem]
        exact mul_le_mul_of_nonneg_left (bern_mono h0 h1 fun S => keepProd_anti hz0 hz1 E (subset_insert _ _)) h0
      rw [sum_const, nsmul_eq_mul] at e4
      have e5 := mul_le_mul_of_nonneg_right hM1 hF0
      show _ ≤ bern u (keepProd z E) - _
      linarith
    have hc : 0 ≤ z e.1 e.2 * u ^ 2 := by positivity
    have hc1 : z e.1 e.2 * u ^ 2 ≤ 1 := (mul_le_mul hz' hu2 (by positivity) zero_le_one).trans (by norm_num)
    rw [prod_insert he, prod_insert he, e1]
    constructor
    · have t1 := mul_le_mul_of_nonneg_left ih1 (by linarith : 0 ≤ 1 - u ^ 2 * z e.1 e.2)
      have t2 := mul_le_mul_of_nonneg_left e2 hc
      linarith
    · have t0 : u ^ 2 * (1 - η) * z e.1 e.2 ≤ 1 := by
        have : (1 - η) * (z e.1 e.2 * u ^ 2) ≤ 1 := by nlinarith
        linarith
      have t1 := mul_le_mul_of_nonneg_left ih2 (by linarith : 0 ≤ 1 - u ^ 2 * (1 - η) * z e.1 e.2)
      have t2 := mul_le_mul_of_nonneg_left e3 hc
      linarith
end bern

/-! ## Products and exponentials -/

theorem prod_le_exp {β : Type} (E : Finset β) (x : β → ℝ) (h : ∀ e ∈ E, x e ≤ 1) :
    ∏ e ∈ E, (1 - x e) ≤ Real.exp (-∑ e ∈ E, x e) := by
  rw [← sum_neg_distrib, Real.exp_sum]
  exact prod_le_prod₀ (fun e he => by linarith [h e he]) fun e _ => by linarith [Real.add_one_le_exp (-x e)]

theorem exp_le_prod {β : Type} (E : Finset β) (x : β → ℝ) {c : ℝ} (hc : c ≤ 1 / 2) (h0 : ∀ e ∈ E, 0 ≤ x e)
    (h : ∀ e ∈ E, x e ≤ c) : Real.exp (-((1 + 2 * c) * ∑ e ∈ E, x e)) ≤ ∏ e ∈ E, (1 - x e) := by
  rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
  refine prod_le_prod₀ (fun e _ => (Real.exp_pos _).le) fun e he => ?_
  have h1 := h0 e he
  have h2 := h e he
  have h3 : 0 < 1 - x e := by linarith
  have h4 := Real.add_one_le_exp ((1 + 2 * c) * x e)
  have h5 : 1 ≤ (1 - x e) * ((1 + 2 * c) * x e + 1) := by nlinarith [mul_nonneg h1 (by linarith : 0 ≤ c - x e), mul_nonneg h1 h1]
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  exact h5.trans (mul_le_mul_of_nonneg_left h4 h3.le)

theorem exp_scale {l a : ℝ} (hl : 0 ≤ l) (ha : 1 / 2 ≤ a) :
    |Real.exp (-(a * l)) - Real.exp (-l)| ≤ 2 * |1 - a| := by
  have key : ∀ x y : ℝ, 0 ≤ x → Real.exp (-x) - Real.exp (-y) ≤ (y - x) * Real.exp (-x) := fun x y _ => by
    have h1 := Real.add_one_le_exp (x - y)
    have h2 : Real.exp (-y) = Real.exp (x - y) * Real.exp (-x) := by rw [← Real.exp_add]; congr 1; ring
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x)).le
    rw [h2]; linarith
  have hx : ∀ x : ℝ, x * Real.exp (-x) ≤ 1 := fun x => by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith [Real.add_one_le_exp x]
  rcases le_total a 1 with h | h
  · have h1 : Real.exp (-l) ≤ Real.exp (-(a * l)) := Real.exp_le_exp.2 (by nlinarith)
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    have h2 := key (a * l) l (by positivity)
    have h3 := hx (a * l)
    have h4 : 0 ≤ l * Real.exp (-(a * l)) := by positivity
    have h5 : l * Real.exp (-(a * l)) ≤ 2 := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ 1 - a)
    linarith
  · have h1 : Real.exp (-(a * l)) ≤ Real.exp (-l) := Real.exp_le_exp.2 (by nlinarith)
    rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    have h2 := key l (a * l) hl
    have h6 := mul_le_mul_of_nonneg_left (hx l) (by linarith : 0 ≤ a - 1)
    linarith

/-! ## The fixed sample size -/

theorem bern_size {n : ℕ} (u : ℝ) (g : ℕ → ℝ) (f : Finset (Fin n) → ℝ) :
    bern u (fun S => g #S * f S) = ∑ l ∈ range (n + 1), (n.choose l : ℝ) * (u ^ l * (1 - u) ^ (n - l)) *
      (g l * sampleMean l f) := by
  rw [bern_eq_sampleMean]
  refine sum_congr rfl fun l _ => ?_
  rw [← sampleMean_mul_left (n := n) l (g l) f]
  congr 1
  exact sampleMean_congr fun S hS => by rw [hS]

theorem bern_tail {n : ℕ} {u w : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (hw : 0 < w) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ l, P l → w ≤ |(l : ℝ) - u * n|) :
    bern (ι := Fin n) u (fun S => if P #S then 1 else 0) ≤ u * n / w ^ 2 := by
  have h2 := bern_card_var (ι := Fin n) h0 h1
  rw [Fintype.card_fin] at h2
  rw [le_div_iff₀ (by positivity), mul_comm, ← bern_mul_left]
  refine (bern_mono h0 h1 fun S => ?_).trans h2
  split_ifs with h
  · rw [mul_one, ← sq_abs ((#S : ℝ) - u * n)]; exact pow_le_pow_left₀ hw.le (hP _ h) 2
  · rw [mul_zero]; positivity

/-- Let `f` decrease with the sample and have values in `[0, 1]`, and let `w > 0`. The mean of `f` at the fixed size `k`
is at most its mean for independent selectors of probability `u` plus `u n / w²` if `u n + w ≤ k`, and at least that
mean minus `u n / w²` if `k + w ≤ u n`. -/
theorem size_sandwich {n k : ℕ} (hk : k ≤ n) {f : Finset (Fin n) → ℝ} (hf0 : ∀ S, 0 ≤ f S) (hf1 : ∀ S, f S ≤ 1)
    (hf : ∀ S S', S ⊆ S' → f S' ≤ f S) {u w : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (hw : 0 < w) :
    (u * n + w ≤ k → sampleMean k f ≤ bern u f + u * n / w ^ 2) ∧
      (k + w ≤ u * n → bern u f - u * n / w ^ 2 ≤ sampleMean k f) := by
  have hmono : ∀ {a b : ℕ}, a ≤ b → b ≤ n → sampleMean b f ≤ sampleMean a f := fun {a b} hab hb => by
    have h2 := sampleMean_mono_size hab hb (f := fun S => (-1) * f S) fun S S' h => by linarith [hf S S' h]
    rw [sampleMean_mul_left, sampleMean_mul_left] at h2
    linarith
  have hP0 : ∀ l, 0 ≤ (n.choose l : ℝ) * (u ^ l * (1 - u) ^ (n - l)) := fun l =>
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _))
  have hle1 : ∀ l ≤ n, sampleMean l f ≤ 1 := fun l hl =>
    (sampleMean_mono fun S _ => hf1 S).trans (sampleMean_const hl 1).le
  constructor
  · intro h
    have h2 := bern_tail (n := n) h0 h1 hw (fun l => k < l) fun l hl => by
      have : (k : ℝ) ≤ l := by exact_mod_cast hl.le
      rw [abs_of_nonneg (by linarith)]; linarith
    have h3 : bern (ι := Fin n) u (fun _ => sampleMean k f) ≤
        bern u (fun S => f S + if k < #S then 1 else 0) := by
      have e1 := bern_size (n := n) u (fun _ => sampleMean k f) fun _ => 1
      have e2 := bern_size (n := n) u (fun l => 1) fun S => f S + if k < #S then 1 else 0
      simp only [one_mul, mul_one] at e1 e2
      rw [e1, e2]
      refine sum_le_sum fun l hl => mul_le_mul_of_nonneg_left ?_ (hP0 l)
      have hln : l ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hl)
      rw [sampleMean_const hln, mul_one, sampleMean_add,
        sampleMean_congr (f := fun S => if k < #S then (1 : ℝ) else 0) (g := fun _ => if k < l then 1 else 0)
          (fun S hS => by rw [hS]), sampleMean_const hln]
      split_ifs with hkl
      · linarith [hle1 k hk, sampleMean_nonneg (k := l) fun S _ => hf0 S]
      · linarith [hmono (not_lt.1 hkl) hk]
    rw [bern_const, bern_add] at h3
    linarith
  · intro h
    have h2 := bern_tail (n := n) h0 h1 hw (fun l => l < k) fun l hl => by
      have : (l : ℝ) ≤ k := by exact_mod_cast hl.le
      rw [abs_of_nonpos (by linarith)]; linarith
    have h3 : bern u f ≤
        bern (ι := Fin n) u (fun S => sampleMean k f + if #S < k then 1 else 0) := by
      have e1 := bern_size (n := n) u (fun l => sampleMean k f + if l < k then 1 else 0) fun _ => 1
      have e2 := bern_size (n := n) u (fun l => 1) f
      simp only [one_mul, mul_one] at e1 e2
      rw [e1, e2]
      refine sum_le_sum fun l hl => mul_le_mul_of_nonneg_left ?_ (hP0 l)
      have hln : l ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hl)
      rw [sampleMean_const hln, mul_one]
      split_ifs with hkl
      · linarith [hle1 l hln, sampleMean_nonneg (k := k) fun S _ => hf0 S]
      · linarith [hmono (not_lt.1 hkl) hln]
    rw [bern_add, bern_const] at h3
    linarith

end SemicircleCriterionSparseRandomPrincipalSubmatrices

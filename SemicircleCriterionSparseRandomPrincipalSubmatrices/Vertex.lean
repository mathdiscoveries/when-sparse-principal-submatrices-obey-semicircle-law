/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Bern
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Averages over the sampled vertices

For independent selectors of mean `u` the average of a function of a sample and one of its vertices is
normalized by the mean sample size. Two classes of sequences of such functions are used: those with all
moments bounded, and those that tend to zero as well. Both are stable under domination and, for nonnegative
functions, under nonnegative symmetric kernels whose row sums have bounded moments. The first class is also stable
under products and finite sums. The average of the absolute value of a product of a function of the second class and
one of the first tends to zero.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Finset Filter Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `(u |ι|)⁻¹ E ∑_{i ∈ S} f S i`. -/
def vav (u : ℝ) (f : Finset ι → ι → ℝ) : ℝ :=
  (u * Fintype.card ι)⁻¹ * bern u fun S => ∑ i ∈ S, f S i

/-- `(u |ι|)⁻¹ E ∑_{i ≠ j ∈ S} g S i j`. -/
def pav (u : ℝ) (g : Finset ι → ι → ι → ℝ) : ℝ := vav u fun S i => ∑ j ∈ S.erase i, g S i j

theorem vav_add (u : ℝ) (f g : Finset ι → ι → ℝ) :
    vav u (fun S i => f S i + g S i) = vav u f + vav u g := by
  simp only [vav, sum_add_distrib, bern_add, mul_add]

theorem vav_mul_left (u c : ℝ) (f : Finset ι → ι → ℝ) :
    vav u (fun S i => c * f S i) = c * vav u f := by
  simp only [vav, ← mul_sum, bern_mul_left]; ring

theorem vav_sum {β : Type} (u : ℝ) (s : Finset β) (f : β → Finset ι → ι → ℝ) :
    vav u (fun S i => ∑ b ∈ s, f b S i) = ∑ b ∈ s, vav u (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vav, bern_const]
  | insert a s ha ih => simp only [sum_insert ha, vav_add, ih]

theorem vav_congr (u : ℝ) {f g : Finset ι → ι → ℝ} (h : ∀ S, ∀ i ∈ S, f S i = g S i) :
    vav u f = vav u g := by
  rw [vav, vav]; congr 2; ext S; exact sum_congr rfl fun i hi => h S i hi

section

variable {u : ℝ} (h0 : 0 < u) (h1 : u ≤ 1)
include h0 h1

theorem vav_mono {f g : Finset ι → ι → ℝ} (h : ∀ S, ∀ i ∈ S, f S i ≤ g S i) : vav u f ≤ vav u g :=
  mul_le_mul_of_nonneg_left (bern_mono h0.le h1 fun S => sum_le_sum fun i hi => h S i hi)
    (inv_nonneg.2 (mul_nonneg h0.le (Nat.cast_nonneg _)))

theorem vav_nonneg {f : Finset ι → ι → ℝ} (h : ∀ S, ∀ i ∈ S, 0 ≤ f S i) : 0 ≤ vav u f :=
  mul_nonneg (inv_nonneg.2 (mul_nonneg h0.le (Nat.cast_nonneg _)))
    (bern_nonneg h0.le h1 fun S => sum_nonneg fun i hi => h S i hi)

omit h1 in
theorem vav_eq (f : Finset ι → ι → ℝ) :
    vav u f = (Fintype.card ι : ℝ)⁻¹ * ∑ i, bern u fun S => f (insert i S) i := by
  rw [vav, bern_sum_mem u fun i S => f S i, mul_inv]
  field_simp

omit h1 in
theorem vav_const [Nonempty ι] (c : ℝ) : vav (ι := ι) u (fun _ _ => c) = c := by
  rw [vav_eq h0]
  simp only [bern_const, sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

omit h1 in
theorem pav_eq (g : Finset ι → ι → ι → ℝ) :
    pav u g = u / Fintype.card ι * ∑ i, ∑ j ∈ univ.erase i,
      bern u fun S => g (insert i (insert j S)) i j := by
  have : (fun S => ∑ i ∈ S, ∑ j ∈ S.erase i, g S i j) = fun S : Finset ι =>
      ∑ i, ∑ j ∈ univ.erase i, if i ∈ S ∧ j ∈ S then g S i j else 0 := by
    ext S
    rw [← sum_filter_add_sum_filter_not univ (fun i => i ∈ S),
      sum_eq_zero (s := univ.filter fun i => i ∉ S) fun i hi =>
        sum_eq_zero fun j _ => by simp [(mem_filter.1 hi).2]]
    rw [filter_mem_eq_inter, univ_inter, add_zero]
    refine sum_congr rfl fun i hi => ?_
    simp only [hi, true_and]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext j; simp
  rw [pav, vav, this, bern_sum]
  simp only [bern_sum]
  have h2 : ∀ i, ∑ j ∈ univ.erase i, bern u (fun S => if i ∈ S ∧ j ∈ S then g S i j else 0) =
      u ^ 2 * ∑ j ∈ univ.erase i, bern u fun S => g (insert i (insert j S)) i j := by
    intro i
    rw [mul_sum]
    exact sum_congr rfl fun j hj => bern_mem_two u (mem_erase.1 hj).1.symm _
  simp only [h2, ← mul_sum]
  rw [mul_inv, ← mul_assoc]
  congr 1
  field_simp

/-- Cauchy–Schwarz for the vertex average. -/
theorem vav_cs (f g : Finset ι → ι → ℝ) :
    vav u (fun S i => f S i * g S i) ^ 2 ≤ vav u (fun S i => f S i ^ 2) * vav u fun S i => g S i ^ 2 := by
  have hrep : ∀ f : Finset ι → ι → ℝ, vav u f = ∑ x : Finset ι × ι,
      ((u * Fintype.card ι)⁻¹ * (u ^ #x.1 * (1 - u) ^ #x.1ᶜ) * if x.2 ∈ x.1 then 1 else 0) *
        f x.1 x.2 := by
    intro f
    rw [vav, bern, mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun S _ => ?_
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [sum_ite_mem, univ_inter, ← mul_sum]
    ring
  rw [hrep, hrep, hrep]
  have hw : ∀ x : Finset ι × ι, 0 ≤ (u * Fintype.card ι)⁻¹ * (u ^ #x.1 * (1 - u) ^ #x.1ᶜ) *
      if x.2 ∈ x.1 then (1 : ℝ) else 0 := fun x =>
    mul_nonneg (mul_nonneg (inv_nonneg.2 (mul_nonneg h0.le (Nat.cast_nonneg _)))
      (mul_nonneg (pow_nonneg h0.le _) (pow_nonneg (by linarith) _))) (by split_ifs <;> simp)
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
    (fun x _ => mul_nonneg (hw x) (sq_nonneg _)) fun x _ => le_of_eq (by ring)

end

/-- Two sums over pairs of sampled vertices may be exchanged. -/
theorem vav_swap (u : ℝ) (K : Finset ι → ι → ι → ℝ) :
    vav u (fun S i => ∑ j ∈ S, K S i j) = vav u fun S j => ∑ i ∈ S, K S i j := by
  rw [vav, vav]; congr 2; ext S; exact sum_comm

theorem sq_bern_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (f : Finset ι → ℝ) :
    bern u f ^ 2 ≤ bern u fun S => f S ^ 2 := by
  have h2 : bern u (fun S => (f S - bern u f) ^ 2) = bern u (fun S => f S ^ 2) - bern u f ^ 2 := by
    have : (fun S => (f S - bern u f) ^ 2) =
        fun S => (f S ^ 2 - (2 * bern u f) * f S) + bern u f ^ 2 := by ext S; ring
    rw [this, bern_add (f := fun S => f S ^ 2 - (2 * bern u f) * f S), bern_sub, bern_mul_left,
      bern_const]
    ring
  have h3 : 0 ≤ bern u fun S => (f S - bern u f) ^ 2 := bern_nonneg h0 h1 fun S => sq_nonneg _
  linarith

theorem jensen_kernel {β : Type} (s : Finset β) (w f : β → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℕ) :
    (∑ i ∈ s, w i * f i) ^ (r + 1) ≤ (∑ i ∈ s, w i) ^ r * ∑ i ∈ s, w i * f i ^ (r + 1) := by
  set c := ∑ i ∈ s, w i with hc
  rcases (sum_nonneg hw).eq_or_lt with h | h
  · have hz : ∀ i ∈ s, w i = 0 := (sum_eq_zero_iff_of_nonneg hw).1 h.symm
    rw [sum_eq_zero fun i hi => by rw [hz i hi, zero_mul], zero_pow (Nat.succ_ne_zero r),
      sum_eq_zero fun i hi => by rw [hz i hi, zero_mul], mul_zero]
  · have h1 := Real.pow_arith_mean_le_arith_mean_pow s (fun i => w i / c) f
      (fun i hi => div_nonneg (hw i hi) h.le) (by rw [← sum_div, div_self h.ne']) hf (r + 1)
    have h2 : ∀ g : β → ℝ, ∑ i ∈ s, w i / c * g i = (∑ i ∈ s, w i * g i) / c := fun g => by
      rw [sum_div]; exact sum_congr rfl fun i _ => by ring
    rw [h2, h2 fun i => f i ^ (r + 1), div_pow, div_le_div_iff₀ (pow_pos h _) h] at h1
    have h3 : 0 < c := h
    rw [pow_succ c r, ← mul_assoc] at h1
    have := le_of_mul_le_mul_right h1 h3
    linarith

/-! ## Sequences -/

section

variable {n : ℕ → ℕ} {u : ℕ → ℝ}

/-- A sequence of functions of a sample and a vertex. -/
abbrev Fam (n : ℕ → ℕ) : Type := ∀ j, Finset (Fin (n j)) → Fin (n j) → ℝ

/-- The parameters: `0 < u ≤ 1/2` and `n > 0`. -/
structure IsPar (n : ℕ → ℕ) (u : ℕ → ℝ) : Prop where
  pos : ∀ j, 0 < u j
  le : ∀ j, u j ≤ 1 / 2
  size : ∀ j, 0 < n j

theorem IsPar.le_one (h : IsPar n u) (j : ℕ) : u j ≤ 1 := by linarith [h.le j]

/-- All moments are bounded. -/
def Bdd (u : ℕ → ℝ) (F : Fam n) : Prop :=
  ∀ r : ℕ, ∃ C : ℝ, ∀ j, vav (u j) (fun S i => |F j S i| ^ r) ≤ C

/-- All moments are bounded and the second moment tends to zero. -/
def Null (u : ℕ → ℝ) (F : Fam n) : Prop :=
  Bdd u F ∧ Tendsto (fun j => vav (u j) fun S i => F j S i ^ 2) atTop (𝓝 0)

theorem Bdd.mono (h : IsPar n u) {F G : Fam n} (hG : Bdd u G)
    (hFG : ∀ j S, ∀ i ∈ S, |F j S i| ≤ |G j S i|) : Bdd u F := fun r => by
  obtain ⟨C, hC⟩ := hG r
  exact ⟨C, fun j => (vav_mono (h.pos j) (h.le_one j) fun S i hi =>
    pow_le_pow_left₀ (abs_nonneg _) (hFG j S i hi) r).trans (hC j)⟩

theorem Null.mono (h : IsPar n u) {F G : Fam n} (hG : Null u G)
    (hFG : ∀ j S, ∀ i ∈ S, |F j S i| ≤ |G j S i|) : Null u F :=
  ⟨hG.1.mono h hFG, squeeze_zero (fun j => vav_nonneg (h.pos j) (h.le_one j) fun _ _ _ => sq_nonneg _)
    (fun j => vav_mono (h.pos j) (h.le_one j) fun S i hi => sq_le_sq.2 (hFG j S i hi)) hG.2⟩

theorem bdd_const (h : IsPar n u) (c : ℝ) : Bdd u (fun _ _ _ => c : Fam n) := fun r =>
  ⟨|c| ^ r, fun j => by
    have : Nonempty (Fin (n j)) := ⟨⟨0, h.size j⟩⟩
    exact (vav_const (h.pos j) _).le⟩

theorem Bdd.mul (h : IsPar n u) {F G : Fam n} (hF : Bdd u F) (hG : Bdd u G) :
    Bdd u (fun j S i => F j S i * G j S i) := fun r => by
  obtain ⟨C, hC⟩ := hF (2 * r)
  obtain ⟨D, hD⟩ := hG (2 * r)
  refine ⟨C + D, fun j => ?_⟩
  refine le_trans ?_ (add_le_add (hC j) (hD j))
  rw [← vav_add]
  refine vav_mono (h.pos j) (h.le_one j) fun S i _ => ?_
  rw [abs_mul, mul_pow, mul_comm 2 r, pow_mul, pow_mul]
  nlinarith [sq_nonneg (|F j S i| ^ r - |G j S i| ^ r), sq_nonneg (|F j S i| ^ r), sq_nonneg (|G j S i| ^ r)]

theorem Bdd.add (h : IsPar n u) {F G : Fam n} (hF : Bdd u F) (hG : Bdd u G) :
    Bdd u (fun j S i => F j S i + G j S i) := fun r => by
  obtain ⟨C, hC⟩ := hF r
  obtain ⟨D, hD⟩ := hG r
  refine ⟨2 ^ r * (C + D), fun j => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (hC j) (hD j)) (by positivity))
  rw [← vav_add, ← vav_mul_left]
  refine vav_mono (h.pos j) (h.le_one j) fun S i _ => ?_
  have h1 : |F j S i + G j S i| ≤ 2 * max |F j S i| |G j S i| := by
    linarith [abs_add_le (F j S i) (G j S i), le_max_left |F j S i| |G j S i|,
      le_max_right |F j S i| |G j S i|]
  calc _ ≤ (2 * max |F j S i| |G j S i|) ^ r := pow_le_pow_left₀ (abs_nonneg _) h1 r
    _ = 2 ^ r * max |F j S i| |G j S i| ^ r := mul_pow _ _ _
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases max_choice |F j S i| |G j S i| with h | h <;> rw [h]
      · linarith [pow_nonneg (abs_nonneg (G j S i)) r]
      · linarith [pow_nonneg (abs_nonneg (F j S i)) r]

theorem Bdd.sum (h : IsPar n u) {β : Type} (s : Finset β) {F : β → Fam n}
    (hF : ∀ b ∈ s, Bdd u (F b)) : Bdd u (fun j S i => ∑ b ∈ s, F b j S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bdd_const h 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hF a (mem_insert_self _ _)).add h (ih fun b hb => hF b (mem_insert_of_mem hb))

theorem Bdd.pow (_h : IsPar n u) {F : Fam n} (hF : Bdd u F) (m : ℕ) :
    Bdd u (fun j S i => F j S i ^ m) := fun r => by
  obtain ⟨C, hC⟩ := hF (m * r)
  exact ⟨C, fun j => by simpa only [abs_pow, ← pow_mul] using hC j⟩

theorem Bdd.bound (h : IsPar n u) {F : Fam n} (hF : Bdd u F) :
    ∃ C, 0 ≤ C ∧ ∀ j, vav (u j) (F j) ≤ C := by
  obtain ⟨C, hC⟩ := hF 1
  exact ⟨max C 0, le_max_right _ _, fun j => ((vav_mono (h.pos j) (h.le_one j) fun S i _ => by
    rw [pow_one]; exact le_abs_self _).trans (hC j)).trans (le_max_left _ _)⟩

theorem tendsto_of_sq_le {a b : ℕ → ℝ} {C : ℝ} (ha : ∀ j, 0 ≤ a j) (h : ∀ j, a j ^ 2 ≤ b j * C)
    (hb : Tendsto b atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) := by
  have h1 : Tendsto (fun j => √(b j * C)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto _).comp (hb.mul_const C)
    simpa [Function.comp_def] using this
  exact squeeze_zero ha (fun j => Real.le_sqrt_of_sq_le (h j)) h1

/-- The average of a product of a null square and a bounded function tends to zero. -/
theorem Null.tendsto_sq_mul (h : IsPar n u) {F G : Fam n} (hF : Null u F) (hG : Bdd u G) :
    Tendsto (fun j => vav (u j) fun S i => F j S i ^ 2 * |G j S i|) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := (((hF.1.mul h hG).pow h 2)).bound h
  refine tendsto_of_sq_le (C := C) (fun j => vav_nonneg (h.pos j) (h.le_one j) fun _ _ _ =>
    mul_nonneg (sq_nonneg _) (abs_nonneg _)) (fun j => ?_) hF.2
  have h1 := vav_cs (h.pos j) (h.le_one j) (F j) fun S i => F j S i * |G j S i|
  have h2 : (fun S i => F j S i * (F j S i * |G j S i|)) = fun S i => F j S i ^ 2 * |G j S i| := by
    ext S i; ring
  have h3 : (fun S i => (F j S i * |G j S i|) ^ 2) = fun S i => (F j S i * G j S i) ^ 2 := by
    ext S i; rw [mul_pow, mul_pow, sq_abs]
  rw [h2, h3] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (hC j)
    (vav_nonneg (h.pos j) (h.le_one j) fun _ _ _ => sq_nonneg _))

/-- The first moment of a product of a null and a bounded function tends to zero. -/
theorem Null.tendsto_mul (h : IsPar n u) {F G : Fam n} (hF : Null u F) (hG : Bdd u G) :
    Tendsto (fun j => vav (u j) fun S i => |F j S i * G j S i|) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := (hG.pow h 2).bound h
  refine tendsto_of_sq_le (C := C) (fun j => vav_nonneg (h.pos j) (h.le_one j) fun _ _ _ =>
    abs_nonneg _) (fun j => ?_) hF.2
  have h1 := vav_cs (h.pos j) (h.le_one j) (fun S i => |F j S i|) fun S i => |G j S i|
  simp only [sq_abs, ← abs_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (hC j)
    (vav_nonneg (h.pos j) (h.le_one j) fun _ _ _ => sq_nonneg _))

/-- A sequence of nonnegative symmetric kernels on the sample whose row sums have bounded moments. -/
structure IsKer (u : ℕ → ℝ) (K : ∀ j, Finset (Fin (n j)) → Fin (n j) → Fin (n j) → ℝ) : Prop where
  nonneg : ∀ j S i l, 0 ≤ K j S i l
  symm : ∀ j S i l, K j S i l = K j S l i
  row : Bdd u (fun j S i => ∑ l ∈ S, K j S i l)

/-- The kernel applied to a function. -/
def apK (K : ∀ j, Finset (Fin (n j)) → Fin (n j) → Fin (n j) → ℝ) (F : Fam n) : Fam n :=
  fun j S i => ∑ l ∈ S, K j S i l * F j S l

theorem apK_nonneg {K : ∀ j, Finset (Fin (n j)) → Fin (n j) → Fin (n j) → ℝ} (hK : IsKer u K)
    {F : Fam n} (hF0 : ∀ j S i, 0 ≤ F j S i) (j S i) : 0 ≤ apK K F j S i :=
  sum_nonneg fun l _ => mul_nonneg (hK.nonneg j S i l) (hF0 j S l)

theorem Bdd.kap (h : IsPar n u) {K : ∀ j, Finset (Fin (n j)) → Fin (n j) → Fin (n j) → ℝ}
    (hK : IsKer u K) {F : Fam n} (hF : Bdd u F) (hF0 : ∀ j S i, 0 ≤ F j S i) : Bdd u (apK K F) := by
  intro r
  rcases r with _ | r
  · simpa using bdd_const h (1 : ℝ) 0
  obtain ⟨C, hC0, hC⟩ := (hK.row.pow h (2 * r + 1)).bound h
  obtain ⟨D, hD0, hD⟩ := (hK.row.mul h (hF.pow h (2 * r + 2))).bound h
  refine ⟨C + D, fun j => ?_⟩
  set ρ : Finset (Fin (n j)) → Fin (n j) → ℝ := fun S i => ∑ l ∈ S, K j S i l with hρ
  have hρ0 : ∀ S i, 0 ≤ ρ S i := fun S i => sum_nonneg fun l _ => hK.nonneg j S i l
  calc vav (u j) (fun S i => |apK K F j S i| ^ (r + 1))
      ≤ vav (u j) (fun S i => ∑ l ∈ S, (K j S i l * ρ S i ^ (2 * r) + K j S i l * F j S l ^ (2 * r + 2))) := by
        refine vav_mono (h.pos j) (h.le_one j) fun S i _ => ?_
        rw [abs_of_nonneg (apK_nonneg hK hF0 j S i)]
        refine (jensen_kernel S _ _ (fun l _ => hK.nonneg j S i l) (fun l _ => hF0 j S l) r).trans ?_
        rw [mul_sum]
        refine sum_le_sum fun l _ => ?_
        have h1 := hK.nonneg j S i l
        have h2 : ρ S i ^ r * F j S l ^ (r + 1) ≤ ρ S i ^ (2 * r) + F j S l ^ (2 * r + 2) := by
          rw [mul_comm 2 r, pow_mul, show r * 2 + 2 = (r + 1) * 2 by ring, pow_mul]
          nlinarith [sq_nonneg (ρ S i ^ r - F j S l ^ (r + 1)), sq_nonneg (ρ S i ^ r),
            sq_nonneg (F j S l ^ (r + 1))]
        calc _ = K j S i l * (ρ S i ^ r * F j S l ^ (r + 1)) := by ring
          _ ≤ K j S i l * _ := mul_le_mul_of_nonneg_left h2 h1
          _ = _ := by ring
    _ = vav (u j) (fun S i => ρ S i ^ (2 * r + 1)) +
        vav (u j) (fun S i => ρ S i * F j S i ^ (2 * r + 2)) := by
        simp only [sum_add_distrib]
        rw [vav_add, vav_swap (u j) fun S i l => K j S i l * F j S l ^ (2 * r + 2)]
        congr 1
        · refine vav_congr _ fun S i _ => ?_
          rw [← sum_mul, pow_succ, mul_comm]
        · refine vav_congr _ fun S i _ => ?_
          rw [← sum_mul]
          congr 1
          exact sum_congr rfl fun l _ => hK.symm j S l i
    _ ≤ _ := add_le_add (hC j) (hD j)

theorem Null.kap (h : IsPar n u) {K : ∀ j, Finset (Fin (n j)) → Fin (n j) → Fin (n j) → ℝ}
    (hK : IsKer u K) {F : Fam n} (hF : Null u F) (hF0 : ∀ j S i, 0 ≤ F j S i) :
    Null u (apK K F) := by
  have hρ0 : ∀ j S i, 0 ≤ (fun j S i => ∑ l ∈ S, K j S i l : Fam n) j S i := fun j S i =>
    sum_nonneg fun l _ => hK.nonneg j S i l
  refine ⟨hF.1.kap h hK hF0, squeeze_zero (fun j => vav_nonneg (h.pos j) (h.le_one j)
    fun _ _ _ => sq_nonneg _) (fun j => ?_) (hF.tendsto_sq_mul h (hK.row.kap h hK hρ0))⟩
  calc vav (u j) (fun S i => apK K F j S i ^ 2)
      ≤ vav (u j) (fun S i => ∑ l ∈ S, K j S i l * (F j S l ^ 2 * ∑ l' ∈ S, K j S i l')) := by
        refine vav_mono (h.pos j) (h.le_one j) fun S i _ => ?_
        refine (jensen_kernel S _ _ (fun l _ => hK.nonneg j S i l) (fun l _ => hF0 j S l) 1).trans_eq ?_
        rw [pow_one, mul_sum]
        exact sum_congr rfl fun l _ => by ring
    _ = _ := by
        rw [vav_swap]
        refine vav_congr _ fun S l _ => ?_
        rw [abs_of_nonneg (apK_nonneg hK hρ0 j S l),
          apK, mul_sum]
        exact sum_congr rfl fun i _ => by rw [hK.symm j S i l]; ring

end

end SemicircleCriterionSparseRandomPrincipalSubmatrices

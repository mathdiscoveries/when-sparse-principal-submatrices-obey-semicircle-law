/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Defs
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Independent selectors

The expectation over a random subset in which every label is present independently with probability `u`,
the splitting of this expectation at one label, and the variance bound by deletions of single labels.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The expectation of `f S` when each label is in `S` independently with probability `u`. -/
def bern (u : ℝ) (f : Finset ι → ℝ) : ℝ := ∑ S : Finset ι, u ^ #S * (1 - u) ^ #Sᶜ * f S

theorem bern_add (u : ℝ) (f g : Finset ι → ℝ) :
    bern u (fun S => f S + g S) = bern u f + bern u g := by
  simp only [bern, mul_add, sum_add_distrib]

theorem bern_sub (u : ℝ) (f g : Finset ι → ℝ) :
    bern u (fun S => f S - g S) = bern u f - bern u g := by
  simp only [bern, mul_sub, sum_sub_distrib]

theorem bern_mul_left (u c : ℝ) (f : Finset ι → ℝ) : bern u (fun S => c * f S) = c * bern u f := by
  simp only [bern, mul_sum]; exact sum_congr rfl fun S _ => by ring

theorem bern_sum {β : Type} (u : ℝ) (s : Finset β) (f : β → Finset ι → ℝ) :
    bern u (fun S => ∑ b ∈ s, f b S) = ∑ b ∈ s, bern u (f b) := by
  simp only [bern, mul_sum]; exact sum_comm

theorem bern_const (u c : ℝ) : bern (ι := ι) u (fun _ => c) = c := by
  have : ∑ S : Finset ι, u ^ #S * (1 - u) ^ #Sᶜ = 1 := by
    have := Fintype.sum_pow_mul_eq_add_pow ι u (1 - u)
    simp only [card_compl]
    rw [this]; simp
  rw [bern, ← sum_mul, this, one_mul]

section

variable {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1)
include h0 h1

theorem bern_mono {f g : Finset ι → ℝ} (h : ∀ S, f S ≤ g S) : bern u f ≤ bern u g :=
  sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (h S)
    (mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _))

theorem bern_nonneg {f : Finset ι → ℝ} (h : ∀ S, 0 ≤ f S) : 0 ≤ bern u f := by
  rw [← bern_const (ι := ι) u 0]; exact bern_mono h0 h1 h

end

/-- The value at a label is revealed first. -/
theorem bern_split (u : ℝ) (i : ι) (f : Finset ι → ℝ) :
    bern u f = u * bern u (fun S => f (insert i S)) + (1 - u) * bern u (fun S => f (S.erase i)) := by
  have hi : i ∉ (univ : Finset ι).erase i := notMem_erase _ _
  have hs : ∀ g : Finset ι → ℝ, ∑ S : Finset ι, g S =
      ∑ S ∈ ((univ : Finset ι).erase i).powerset, g S +
        ∑ S ∈ ((univ : Finset ι).erase i).powerset, g (insert i S) := by
    intro g
    rw [← sum_powerset_insert hi, insert_erase (mem_univ i), powerset_univ]
  simp only [bern, mul_sum]
  rw [hs, hs, hs, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have hiS : i ∉ S := fun h => hi (mem_powerset.1 hS h)
  have hc : #Sᶜ = #(insert i S)ᶜ + 1 := by
    have h1 : (insert i S)ᶜ = Sᶜ.erase i := by ext x; simp [not_or]
    rw [h1, card_erase_add_one (by simpa using hiS)]
  rw [insert_idem, erase_insert_eq_erase, erase_eq_of_notMem hiS, card_insert_of_notMem hiS, hc]
  ring

theorem bern_mem (u : ℝ) (i : ι) (f : Finset ι → ℝ) :
    bern u (fun S => if i ∈ S then f S else 0) = u * bern u fun S => f (insert i S) := by
  rw [bern_split u i]
  simp [bern_const]

theorem bern_notMem (u : ℝ) (i : ι) (f : Finset ι → ℝ) :
    bern u (fun S => if i ∈ S then 0 else f S) = (1 - u) * bern u fun S => f (S.erase i) := by
  rw [bern_split u i]
  simp [bern_const]

theorem bern_mem_two (u : ℝ) {i j : ι} (hij : i ≠ j) (f : Finset ι → ℝ) :
    bern u (fun S => if i ∈ S ∧ j ∈ S then f S else 0) =
      u ^ 2 * bern u fun S => f (insert i (insert j S)) := by
  have h1 : bern u (fun S => if i ∈ S ∧ j ∈ S then f S else 0) =
      bern u (fun S => if i ∈ S then (if j ∈ S then f S else 0) else 0) := by
    congr 1; ext S; by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
  rw [h1, bern_mem]
  have h2 : (fun S => if j ∈ insert i S then f (insert i S) else 0) =
      fun S => if j ∈ S then f (insert i S) else 0 := by
    ext S; simp [hij.symm]
  rw [h2, bern_mem u j fun S => f (insert i S)]
  ring

/-- The expectation of a sum over the sampled labels. -/
theorem bern_sum_mem (u : ℝ) (f : ι → Finset ι → ℝ) :
    bern u (fun S => ∑ i ∈ S, f i S) = u * ∑ i, bern u fun S => f i (insert i S) := by
  have : (fun S => ∑ i ∈ S, f i S) = fun S => ∑ i, if i ∈ S then f i S else 0 := by
    ext S; simp [sum_ite_mem]
  rw [this, bern_sum, mul_sum]
  exact sum_congr rfl fun i _ => bern_mem u i (f i)

/-! ## The variance bound -/

/-- The average over the presence of the label `l`. -/
def avg1 (u : ℝ) (l : ι) (f : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  u * f (insert l S) + (1 - u) * f (S.erase l)

theorem bern_avg1 (u : ℝ) (l : ι) (f : Finset ι → ℝ) : bern u (avg1 u l f) = bern u f := by
  rw [bern_split u l f, ← bern_mul_left, ← bern_mul_left, ← bern_add]; rfl

theorem bern_sq_split (u : ℝ) (l : ι) (f : Finset ι → ℝ) :
    bern u (fun S => f S ^ 2) = bern u (fun S => avg1 u l f S ^ 2) +
      u * (1 - u) * bern u fun S => (f (insert l S) - f (S.erase l)) ^ 2 := by
  rw [← bern_avg1 u l, ← bern_mul_left, ← bern_add]
  congr 1; ext S; simp only [avg1]; ring

theorem erase_insert_comm {l m : ι} (h : l ≠ m) (S : Finset ι) :
    (insert m S).erase l = insert m (S.erase l) := by
  ext x; simp only [mem_erase, mem_insert]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact Or.inl h2
    · exact Or.inr ⟨h1, h2⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact ⟨h1 ▸ h.symm, Or.inl h1⟩
    · exact ⟨h1, Or.inr h2⟩

section

variable {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1)
include h0 h1

theorem bern_diff_avg1 (l m : ι) (f : Finset ι → ℝ) :
    bern u (fun S => (avg1 u l f (insert m S) - avg1 u l f (S.erase m)) ^ 2) ≤
      bern u fun S => (f (insert m S) - f (S.erase m)) ^ 2 := by
  by_cases h : l = m
  · subst h
    have : ∀ S, avg1 u l f (insert l S) - avg1 u l f (S.erase l) = 0 := by
      intro S; simp [avg1, erase_insert_eq_erase]
    simp only [this]
    rw [zero_pow two_ne_zero, bern_const]
    exact bern_nonneg h0 h1 fun S => sq_nonneg _
  · rw [bern_sq_split u l (fun S => f (insert m S) - f (S.erase m))]
    have : ∀ S, avg1 u l (fun S => f (insert m S) - f (S.erase m)) S =
        avg1 u l f (insert m S) - avg1 u l f (S.erase m) := by
      intro S
      simp only [avg1]
      rw [Finset.insert_comm l m S, erase_insert_comm h, erase_insert_comm (Ne.symm h),
        erase_right_comm]
      ring
    simp only [this]
    have : 0 ≤ u * (1 - u) * bern u fun S => (f (insert m (insert l S)) - f ((insert l S).erase m) -
        (f (insert m (S.erase l)) - f ((S.erase l).erase m))) ^ 2 :=
      mul_nonneg (mul_nonneg h0 (by linarith)) (bern_nonneg h0 h1 fun S => sq_nonneg _)
    linarith

theorem bern_sq_list (L : List ι) (f : Finset ι → ℝ) :
    bern u (fun S => f S ^ 2) ≤ bern u (fun S => (L.foldl (fun g l => avg1 u l g) f) S ^ 2) +
      u * (L.map fun l => bern u fun S => (f (insert l S) - f (S.erase l)) ^ 2).sum := by
  induction L generalizing f with
  | nil => simp
  | cons l L ih =>
    rw [bern_sq_split u l f, List.foldl_cons, List.map_cons, List.sum_cons]
    have h2 := ih (avg1 u l f)
    have h3 : (L.map fun m => bern u fun S =>
        (avg1 u l f (insert m S) - avg1 u l f (S.erase m)) ^ 2).sum ≤
        (L.map fun m => bern u fun S => (f (insert m S) - f (S.erase m)) ^ 2).sum :=
      List.sum_le_sum fun m _ => bern_diff_avg1 h0 h1 l m f
    have h4 := mul_le_mul_of_nonneg_left h3 h0
    have h5 : 0 ≤ bern u fun S => (f (insert l S) - f (S.erase l)) ^ 2 :=
      bern_nonneg h0 h1 fun S => sq_nonneg _
    nlinarith [mul_nonneg h0 h5]

end

theorem bern_foldl (u : ℝ) (L : List ι) (f : Finset ι → ℝ) :
    bern u (L.foldl (fun g l => avg1 u l g) f) = bern u f := by
  induction L generalizing f with
  | nil => rfl
  | cons l L ih => rw [List.foldl_cons, ih, bern_avg1]

theorem foldl_indep (u : ℝ) (L : List ι) (f : Finset ι → ℝ) (m : ι)
    (h : m ∈ L ∨ ∀ S, f (insert m S) = f (S.erase m)) (S : Finset ι) :
    (L.foldl (fun g l => avg1 u l g) f) (insert m S) =
      (L.foldl (fun g l => avg1 u l g) f) (S.erase m) := by
  induction L generalizing f with
  | nil => simpa using h.resolve_left (by simp) S
  | cons l L ih =>
    rw [List.foldl_cons]
    refine ih _ ?_
    by_cases hl : l = m
    · right; intro S; subst hl; simp [avg1, erase_insert_eq_erase]
    · rcases h with h | h
      · left
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hl
        · exact h
      · right; intro S
        simp only [avg1]
        rw [Finset.insert_comm l m S, erase_insert_comm hl, h, h, erase_insert_comm (Ne.symm hl),
          erase_right_comm]

theorem foldl_const (u : ℝ) (f : Finset ι → ℝ) (S : Finset ι) :
    ((univ : Finset ι).toList.foldl (fun g l => avg1 u l g) f) S = bern u f := by
  set g := (univ : Finset ι).toList.foldl (fun g l => avg1 u l g) f with hg
  have h : ∀ T, g T = g ∅ := by
    intro T
    induction T using Finset.induction_on with
    | empty => rfl
    | insert m T hm ih =>
      rw [hg, foldl_indep u _ f m (Or.inl (by simp)), ← hg, erase_eq_of_notMem hm, ih]
  rw [← bern_foldl u (univ : Finset ι).toList f, ← hg, h S]
  rw [show g = fun _ => g ∅ from funext h, bern_const]

/-- The variance is at most the expected sum of the squared changes when one sampled label is deleted. -/
theorem bern_var {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (f : Finset ι → ℝ) :
    bern u (fun S => (f S - bern u f) ^ 2) ≤ bern u fun S => ∑ l ∈ S, (f S - f (S.erase l)) ^ 2 := by
  have h2 := bern_sq_list h0 h1 (univ : Finset ι).toList f
  simp only [foldl_const, bern_const] at h2
  have h3 : bern u (fun S => (f S - bern u f) ^ 2) = bern u (fun S => f S ^ 2) - bern u f ^ 2 := by
    have : (fun S => (f S - bern u f) ^ 2) =
        fun S => (f S ^ 2 - (2 * bern u f) * f S) + bern u f ^ 2 := by ext S; ring
    rw [this, bern_add (f := fun S => f S ^ 2 - (2 * bern u f) * f S), bern_sub, bern_mul_left,
      bern_const]
    ring
  rw [h3, bern_sum_mem]
  simp only [erase_insert_eq_erase]
  rw [Finset.sum_map_toList] at h2
  linarith

/-- The variance bound when the label `i` is forced to be present. -/
theorem bern_var_one {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (i : ι) (f : Finset ι → ℝ) :
    bern u (fun S => (f (insert i S) - bern u fun S => f (insert i S)) ^ 2) ≤
      bern u fun S => ∑ l ∈ (insert i S).erase i, (f (insert i S) - f ((insert i S).erase l)) ^ 2 := by
  refine (bern_var h0 h1 fun S => f (insert i S)).trans (bern_mono h0 h1 fun S => ?_)
  rw [erase_insert_eq_erase]
  by_cases hi : i ∈ S
  · rw [← add_sum_erase _ _ hi]
    simp only [insert_erase hi, insert_eq_of_mem hi, sub_self]
    rw [zero_pow two_ne_zero, zero_add]
    refine (sum_congr rfl fun l hl => ?_).le
    rw [← erase_insert_comm (mem_erase.1 hl).1, insert_eq_of_mem hi]
  · rw [erase_eq_of_notMem hi]
    refine (sum_congr rfl fun l hl => ?_).le
    have hli : l ≠ i := by rintro rfl; exact hi hl
    rw [erase_insert_comm hli]

/-- The variance bound when two labels are forced to be present. -/
theorem bern_var_two {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (i j : ι) (f : Finset ι → ℝ) :
    bern u (fun S => (f (insert i (insert j S)) - bern u fun S => f (insert i (insert j S))) ^ 2) ≤
      bern u fun S => ∑ l ∈ ((insert i (insert j S)).erase i).erase j,
        (f (insert i (insert j S)) - f ((insert i (insert j S)).erase l)) ^ 2 := by
  refine (bern_var h0 h1 fun S => f (insert i (insert j S))).trans (bern_mono h0 h1 fun S => ?_)
  have hz : ∀ l ∈ S, l = i ∨ l = j →
      (f (insert i (insert j S)) - f (insert i (insert j (S.erase l)))) ^ 2 = 0 := by
    intro l hl hl'
    have : insert i (insert j (S.erase l)) = insert i (insert j S) := by
      rcases hl' with rfl | rfl
      · rw [Finset.insert_comm, insert_erase hl]
        exact (insert_eq_of_mem (mem_insert_of_mem hl)).symm
      · rw [insert_erase hl, insert_eq_of_mem hl]
    rw [this, sub_self, zero_pow two_ne_zero]
  calc _ = ∑ l ∈ S.filter fun l => ¬(l = i ∨ l = j),
        (f (insert i (insert j S)) - f (insert i (insert j (S.erase l)))) ^ 2 := by
        rw [sum_filter]
        refine sum_congr rfl fun l hl => ?_
        split_ifs with h
        · exact hz l hl h
        · rfl
    _ = ∑ l ∈ S.filter fun l => ¬(l = i ∨ l = j),
        (f (insert i (insert j S)) - f ((insert i (insert j S)).erase l)) ^ 2 := by
        refine sum_congr rfl fun l hl => ?_
        have hl' := (mem_filter.1 hl).2
        rw [erase_insert_comm fun h => hl' (Or.inl h), erase_insert_comm fun h => hl' (Or.inr h)]
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun _ _ _ => sq_nonneg _
        have hl' := mem_filter.1 hl
        simp only [mem_erase, mem_insert]
        exact ⟨fun h => hl'.2 (Or.inr h), fun h => hl'.2 (Or.inl h), Or.inr (Or.inr hl'.1)⟩

theorem bern_card (u : ℝ) : bern (ι := ι) u (fun S => (#S : ℝ)) = u * Fintype.card ι := by
  have := bern_sum_mem (ι := ι) u fun _ _ => 1
  simpa [bern_const] using this

theorem bern_card_var {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    bern (ι := ι) u (fun S => ((#S : ℝ) - u * Fintype.card ι) ^ 2) ≤ u * Fintype.card ι := by
  have := bern_var (ι := ι) h0 h1 fun S => (#S : ℝ)
  rw [bern_card] at this
  refine this.trans_eq ?_
  rw [← bern_card (ι := ι) u]
  congr 1; ext S
  rw [sum_congr rfl fun l hl => ?_, sum_const, nsmul_eq_mul, mul_one]
  rw [card_erase_of_mem hl, Nat.cast_sub (card_pos.2 ⟨l, hl⟩)]
  simp

end SemicircleCriterionSparseRandomPrincipalSubmatrices

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Suff

/-!
# Events of high probability

Properties of a random sample whose probability tends to one, closed under implication and finite conjunction.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Finset Filter Topology

variable {n k : ℕ → ℕ}

theorem prob_mono {n k : ℕ} {A B : Set (Finset (Fin n))} (h : ∀ S, #S = k → S ∈ A → S ∈ B) :
    sampleProb k A ≤ sampleProb k B := by
  classical
  refine sampleMean_mono fun S hS => ?_
  simp only [Set.indicator_apply, Pi.one_apply]
  by_cases h1 : S ∈ A
  · rw [ite_eq_left h1, ite_eq_left (h S hS h1)]
  · rw [ite_eq_right h1]; split_ifs <;> norm_num

theorem prob_le_one {n k : ℕ} (hk : k ≤ n) (A : Set (Finset (Fin n))) : sampleProb k A ≤ 1 := by
  classical
  refine (sampleMean_mono (g := fun _ => 1) fun S _ => ?_).trans (sampleMean_const hk 1).le
  simp only [Set.indicator_apply, Pi.one_apply]; split_ifs <;> norm_num

theorem prob_or {n k : ℕ} {A B C : Set (Finset (Fin n))} (h : ∀ S, #S = k → S ∈ A → S ∈ B ∨ S ∈ C) :
    sampleProb k A ≤ sampleProb k B + sampleProb k C := by
  classical
  rw [sampleProb, sampleProb, sampleProb, ← sampleMean_add]
  refine sampleMean_mono fun S hS => ?_
  simp only [Set.indicator_apply, Pi.one_apply]
  by_cases h1 : S ∈ A
  · rcases h S hS h1 with h2 | h2 <;> rw [ite_eq_left h1, ite_eq_left h2] <;> split_ifs <;> norm_num
  · rw [ite_eq_right h1]; split_ifs <;> norm_num

/-- The Markov bound for a nonnegative variable. -/
theorem prob_markov {n k : ℕ} {W : Finset (Fin n) → ℝ} (hW : ∀ S, 0 ≤ W S) {ε : ℝ} (hε : 0 < ε) :
    sampleProb k {S | ¬ W S ≤ ε} ≤ ε⁻¹ * sampleMean k W := by
  classical
  rw [sampleProb, ← sampleMean_mul_left]
  refine sampleMean_mono fun S _ => ?_
  simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]
  split_ifs with h
  · exact mul_nonneg (inv_pos.2 hε).le (hW S)
  · rw [inv_mul_eq_div, one_le_div hε]; exact (not_le.1 h).le

/-- The property holds with probability tending to one. -/
def Likely (k : ℕ → ℕ) (P : ∀ j, Finset (Fin (n j)) → Prop) : Prop :=
  Tendsto (fun j => sampleProb (k j) {S | ¬ P j S}) atTop (𝓝 0)

theorem Likely.of_all {P : ∀ j, Finset (Fin (n j)) → Prop} (h : ∀ᶠ j in atTop, ∀ S, #S = k j → P j S) : Likely k P := by
  refine tendsto_const_nhds.congr' (h.mono fun j hj => ?_)
  refine le_antisymm (sampleProb_nonneg _) ((prob_mono (B := ∅) fun S hS h1 => absurd (hj S hS) h1).trans ?_)
  simp [sampleProb, sampleMean]

theorem Likely.mono {P Q R : ∀ j, Finset (Fin (n j)) → Prop} (h1 : Likely k P) (h2 : Likely k Q)
    (h : ∀ᶠ j in atTop, ∀ S, #S = k j → P j S → Q j S → R j S) : Likely k R := by
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine squeeze_zero' (Eventually.of_forall fun j => sampleProb_nonneg _) (h.mono fun j hj => ?_) h3
  refine prob_or fun S hS h4 => ?_
  by_contra h5
  rw [not_or] at h5
  exact h4 (hj S hS (not_not.1 h5.1) (not_not.1 h5.2))

theorem Likely.imp {P R : ∀ j, Finset (Fin (n j)) → Prop} (h1 : Likely k P)
    (h : ∀ᶠ j in atTop, ∀ S, #S = k j → P j S → R j S) : Likely k R :=
  h1.mono h1 (h.mono fun _ hj S hS h1 _ => hj S hS h1)

theorem Likely.ball {P : ℕ → ∀ j, Finset (Fin (n j)) → Prop} (h : ∀ u, Likely k (P u)) (N : ℕ) :
    Likely k fun j S => ∀ u < N, P u j S := by
  induction N with
  | zero => exact Likely.of_all (Eventually.of_forall fun j S _ u hu => absurd hu (Nat.not_lt_zero _))
  | succ N ih =>
    refine ih.mono (h N) (Eventually.of_forall fun j S _ h1 h2 u hu => ?_)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hu with h3 | h3
    · exact h1 u h3
    · exact h3 ▸ h2

theorem Likely.of_mean {W : ∀ j, Finset (Fin (n j)) → ℝ} (hW : ∀ j S, 0 ≤ W j S)
    (h : Tendsto (fun j => sampleMean (k j) (W j)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Likely k fun j S => W j S ≤ ε := by
  have h1 := h.const_mul ε⁻¹
  rw [mul_zero] at h1
  exact squeeze_zero (fun j => sampleProb_nonneg _) (fun j => prob_markov (hW j) hε) h1

theorem convergesInProb_iff {W : ∀ j, Finset (Fin (n j)) → ℝ} {c : ℝ} :
    ConvergesInProb k W c ↔ ∀ ε : ℝ, 0 < ε → Likely k fun j S => |W j S - c| ≤ ε := by
  simp only [ConvergesInProb, Likely, not_le]

end SemicircleCriterionSparseRandomPrincipalSubmatrices

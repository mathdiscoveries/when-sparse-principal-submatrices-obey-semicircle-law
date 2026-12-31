/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.ProbMain
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Likely

/-!
# Tightness of the sampled entry power

Tightness and the condition on small jumps are written without upper limits. The Laplace transform of the sampled entry
power shows that they are equivalent.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Finset Filter Topology

variable {n k : ℕ → ℕ}

/-- Tightness without upper limits. -/
def Ti (k : ℕ → ℕ) (W : ∀ j, Finset (Fin (n j)) → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ R : ℝ, ∀ᶠ j in atTop, sampleProb (k j) {S | R < W j S} ≤ η

theorem isTight_iff (h : IsSampling n k) (W : ∀ j, Finset (Fin (n j)) → ℝ) : IsTight k W ↔ Ti k W := by
  have hb : ∀ R : ℝ, IsBoundedUnder (· ≤ ·) atTop fun j => sampleProb (k j) {S | R < W j S} := fun R =>
    isBoundedUnder_of ⟨1, fun j => prob_le_one (h.le j) _⟩
  have hc : ∀ R : ℝ, IsBoundedUnder (· ≥ ·) atTop fun j => sampleProb (k j) {S | R < W j S} := fun R =>
    isBoundedUnder_of ⟨0, fun j => sampleProb_nonneg _⟩
  constructor
  · intro H η hη
    obtain ⟨R, hR⟩ := (H.eventually_lt_const hη).exists
    exact ⟨R, (eventually_lt_of_limsup_lt hR (hb R)).mono fun _ h1 => h1.le⟩
  · intro H
    refine tendsto_order.2 ⟨fun x hx => Eventually.of_forall fun R => hx.trans_le ?_, fun x hx => ?_⟩
    · exact le_limsup_of_frequently_le (Eventually.of_forall fun j => sampleProb_nonneg _).frequently (hb R)
    · obtain ⟨R, hR⟩ := H (x / 2) (half_pos hx)
      filter_upwards [eventually_ge_atTop R] with R' hR'
      refine lt_of_le_of_lt (limsup_le_of_le (hc R').isCoboundedUnder_le (hR.mono fun j h1 => ?_)) (half_lt_self hx)
      exact (prob_mono fun S _ h2 => hR'.trans_lt h2).trans h1

theorem jumpExponent_mono {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ) {t t' : ℝ} (ht : t ≤ t') :
    jumpExponent k A p t ≤ jumpExponent k A p t' := by
  rw [jumpExponent, jumpExponent]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun l _ => ?_) (sq_nonneg _)
  split_ifs
  · have h0 : 0 ≤ |scaled k A i l| ^ p := by positivity
    have h1 : -2 * t' * |scaled k A i l| ^ p / k ≤ -2 * t * |scaled k A i l| ^ p / k :=
      div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
    linarith [Real.exp_le_exp.2 h1]
  · exact le_rfl

theorem smallJumps_iff (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (p : ℝ) : SmallJumps n k A p ↔
    ∀ η : ℝ, 0 < η → ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop, jumpExponent (k j) (A j) p r ≤ η := by
  constructor
  · intro H η hη
    have h1 := (H.eventually_lt_const (ENNReal.ofReal_pos.2 hη)).and self_mem_nhdsWithin
    obtain ⟨r, h2, h3⟩ := h1.exists
    refine ⟨r, h3, (eventually_lt_of_limsup_lt h2).mono fun j h4 => ?_⟩
    exact ((ENNReal.ofReal_lt_ofReal_iff hη).1 h4).le
  · intro H
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    rcases eq_or_ne ε ⊤ with rfl | hε'
    · exact Eventually.of_forall fun _ => le_top
    obtain ⟨r, hr, h1⟩ := H ε.toReal (ENNReal.toReal_pos hε.ne' hε')
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    refine limsup_le_of_le (h := h1.mono fun j h2 => ?_)
    rw [← ENNReal.ofReal_toReal hε']
    exact ENNReal.ofReal_le_ofReal ((jumpExponent_mono _ _ _ ht.2.le).trans h2)

theorem exp_lt_one' {x : ℝ} (h : x < 0) : Real.exp x < 1 := Real.exp_zero ▸ Real.exp_lt_exp.2 h

section
variable {X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s K p : ℝ} (Q : Seq n k X s K p)
include Q

theorem Seq.jump_of_tight (H : Ti k (Ze k p X)) (η : ℝ) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop, Je k p X r j ≤ η := by
  classical
  have he : Real.exp (-η) < 1 := exp_lt_one' (by linarith)
  set ε := (1 - Real.exp (-η)) / 3 with hε
  have hε0 : 0 < ε := by linarith
  obtain ⟨R0, hR0⟩ := H ε hε0
  set R := max R0 1 with hR
  have hR1 : 1 ≤ R := le_max_right _ _
  refine ⟨ε / R, by positivity, ?_⟩
  filter_upwards [hR0, (Q.entry (by positivity : 0 < ε / R)).eventually_lt_const hε0] with j h1 h2
  have h3 : 1 - 2 * ε ≤ sampleMean (k j) fun S => Real.exp (-(ε / R * Ze k p X j S)) := by
    have h4 : sampleMean (k j) (fun S => (1 - ε) - Set.indicator {S | R0 < Ze k p X j S} 1 S) ≤
        sampleMean (k j) fun S => Real.exp (-(ε / R * Ze k p X j S)) := sampleMean_mono fun S _ => by
      have h5 := Ze_nonneg (k := k) (p := p) (X := X) j S
      simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]
      split_ifs with h6
      · linarith [Real.exp_pos (-(ε / R * Ze k p X j S))]
      · have h7 : ε / R * Ze k p X j S ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          exact mul_le_mul_of_nonneg_left ((not_lt.1 h6).trans (le_max_left _ _)) hε0.le
        linarith [Real.add_one_le_exp (-(ε / R * Ze k p X j S))]
    rw [sampleMean_sub, sampleMean_const (Q.samp.le j)] at h4
    change _ - sampleProb (k j) _ ≤ _ at h4
    linarith
  have h4 : Real.exp (-η) ≤ Real.exp (-Je k p X (ε / R) j) := by linarith
  linarith [Real.exp_le_exp.1 h4]

theorem Seq.tight_of_jump (H : ∀ η : ℝ, 0 < η → ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop, Je k p X r j ≤ η) : Ti k (Ze k p X) := by
  classical
  intro η hη
  obtain ⟨r, hr, h1⟩ := H (η / 4) (by linarith)
  refine ⟨1 / r, ?_⟩
  filter_upwards [h1, (Q.entry hr).eventually_const_lt (by linarith : -(η / 4) < 0)] with j h2 h3
  have h4 : sampleMean (k j) (fun S => 1 / 2 * Set.indicator {S | 1 / r < Ze k p X j S} 1 S) ≤
      sampleMean (k j) fun S => 1 - Real.exp (-(r * Ze k p X j S)) := sampleMean_mono fun S _ => by
    have h5 := Ze_nonneg (k := k) (p := p) (X := X) j S
    simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]
    split_ifs with h6
    · rw [div_lt_iff₀ hr] at h6
      have h7 : Real.exp (-(r * Ze k p X j S)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      have h8 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp 1])
      linarith
    · have : Real.exp (-(r * Ze k p X j S)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [mul_nonneg hr.le h5])
      linarith
  rw [sampleMean_mul_left, sampleMean_sub, sampleMean_const (Q.samp.le j)] at h4
  change 1 / 2 * sampleProb (k j) _ ≤ _ at h4
  have h5 := Real.add_one_le_exp (-Je k p X r j)
  linarith

theorem Seq.la_bdd (H : ∀ η : ℝ, 0 < η → ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop, Je k p X r j ≤ η) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ᶠ j in atTop, La k p X j ≤ Λ := by
  obtain ⟨r, hr, h1⟩ := H 1 one_pos
  have h2 : 0 < 1 - Real.exp (-(2 * r)) := by linarith [exp_lt_one' (by linarith : -(2 * r) < 0)]
  refine ⟨1 / (1 - Real.exp (-(2 * r))), by positivity, h1.mono fun j h3 => ?_⟩
  rw [le_div_iff₀ h2, mul_comm]
  exact (Q.je_ge hr j).trans h3
end

theorem exists_good {n k : ℕ} (hk : k ≤ n) {A : Set (Finset (Fin n))} (h : sampleProb k A < 1) : ∃ S, #S = k ∧ S ∉ A := by
  classical
  by_contra hcon
  push Not at hcon
  refine absurd h (not_lt.2 ?_)
  rw [← sampleMean_const hk 1]
  refine sampleMean_mono fun S hS => ?_
  rw [Set.indicator_of_mem (hcon S hS), Pi.one_apply]

end SemicircleCriterionSparseRandomPrincipalSubmatrices

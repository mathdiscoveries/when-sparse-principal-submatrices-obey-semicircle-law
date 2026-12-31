/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.MomentCrit

/-!
# Two relations between sequences

`Lo a g`: the sequence `a` is eventually below every positive multiple of `g`. `Bo a g`: it is eventually below
one fixed multiple. The bounds for the separate parts of a sample are collected with them.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Finset Filter Topology

/-- `a` is eventually below every positive multiple of `g`. -/
def Lo (a g : ℕ → ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, a j ≤ ε * g j

/-- `a` is eventually below a fixed multiple of `g`. -/
def Bo (a g : ℕ → ℝ) : Prop := ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ j in atTop, a j ≤ M * g j

variable {a b g : ℕ → ℝ}

theorem Lo.bo (h : Lo a g) : Bo a g := ⟨1, zero_le_one, h 1 one_pos⟩

theorem Lo.mono (h : Lo b g) (hab : ∀ᶠ j in atTop, a j ≤ b j) : Lo a g := fun ε hε =>
  (h ε hε).mp (hab.mono fun _ h1 h2 => h1.trans h2)

theorem Bo.mono (h : Bo b g) (hab : ∀ᶠ j in atTop, a j ≤ b j) : Bo a g :=
  let ⟨M, hM, H⟩ := h; ⟨M, hM, H.mp (hab.mono fun _ h1 h2 => h1.trans h2)⟩

theorem Lo.add (h : Lo a g) (h' : Lo b g) : Lo (fun j => a j + b j) g := fun ε hε =>
  (h (ε / 2) (by linarith)).mp ((h' (ε / 2) (by linarith)).mono fun _ h1 h2 => by linarith)

theorem Bo.add (h : Bo a g) (h' : Bo b g) : Bo (fun j => a j + b j) g := by
  obtain ⟨M, hM, H⟩ := h
  obtain ⟨N, hN, H'⟩ := h'
  exact ⟨M + N, by positivity, H.mp (H'.mono fun _ h1 h2 => by linarith)⟩

theorem Lo.smul (h : Lo a g) (c : ℝ) (hc : 0 ≤ c) (hg : ∀ j, 0 ≤ g j) : Lo (fun j => c * a j) g := fun ε hε =>
  (h (ε / (c + 1)) (by positivity)).mono fun j h1 => by
    refine (mul_le_mul_of_nonneg_left h1 hc).trans ?_
    have : c * (ε / (c + 1) * g j) = c / (c + 1) * (ε * g j) := by field_simp
    rw [this]
    exact mul_le_of_le_one_left (mul_nonneg hε.le (hg j)) ((div_le_one (by linarith)).2 (by linarith))

theorem Bo.smul (h : Bo a g) (c : ℝ) (hc : 0 ≤ c) : Bo (fun j => c * a j) g := by
  obtain ⟨M, hM, H⟩ := h
  exact ⟨c * M, by positivity, H.mono fun j h1 => by
    have := mul_le_mul_of_nonneg_left h1 hc; linarith⟩

/-- A large multiple of a small sequence plus a small multiple of a bounded one is small. -/
theorem lo_of {b1 b2 : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j) (h1 : Lo b1 g) (h2 : Bo b2 g)
    (H : ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ j in atTop, a j ≤ A * b1 j + δ * b2 j) : Lo a g := by
  intro ε hε
  obtain ⟨M, hM, HM⟩ := h2
  obtain ⟨A, hA, HA⟩ := H (ε / (2 * (M + 1))) (by positivity)
  filter_upwards [HM, HA, h1.smul A hA hg (ε / 2) (by linarith)] with j j1 j2 j3
  have j4 := mul_le_mul_of_nonneg_left j1 (by positivity : 0 ≤ ε / (2 * (M + 1)))
  have j5 : ε / (2 * (M + 1)) * (M * g j) ≤ ε / 2 * g j := by
    have : ε / (2 * (M + 1)) * (M * g j) = M / (M + 1) * (ε / 2 * g j) := by field_simp
    rw [this]
    exact mul_le_of_le_one_left (mul_nonneg (by linarith) (hg j)) ((div_le_one (by linarith)).2 (by linarith))
  linarith

variable {k : ℕ → ℕ}

theorem lo_of_tendsto (hk : ∀ j, 1 ≤ k j) (hg : ∀ j, (k j : ℝ) ≤ g j)
    (h : Tendsto (fun j => a j / k j) atTop (𝓝 0)) : Lo a g := fun ε hε => by
  filter_upwards [h.eventually_le_const hε] with j hj
  have hk0 : (0 : ℝ) < k j := by exact_mod_cast hk j
  rw [div_le_iff₀ hk0] at hj
  exact hj.trans (mul_le_mul_of_nonneg_left (hg j) hε.le)

theorem bo_of_tendsto (hk : ∀ j, 1 ≤ k j) (hg : ∀ j, (k j : ℝ) ≤ g j) {c : ℝ}
    (h : Tendsto (fun j => a j / k j) atTop (𝓝 c)) : Bo a g := by
  refine ⟨|c| + 1, by positivity, ?_⟩
  filter_upwards [h.eventually_le_const (show c < |c| + 1 by linarith [le_abs_self c])] with j hj
  have hk0 : (0 : ℝ) < k j := by exact_mod_cast hk j
  rw [div_le_iff₀ hk0] at hj
  exact hj.trans (mul_le_mul_of_nonneg_left (hg j) (by positivity))

/-- Levels that tend to infinity slowly. -/
theorem exists_level {r : ℝ} (hr : 0 < r) {tail U : ℕ → ℝ} (h0 : ∀ j, 0 ≤ tail j)
    (h : Tendsto tail atTop (𝓝 0)) (hU : Tendsto U atTop atTop) :
    ∃ T : ℕ → ℝ, (∀ j, 0 < T j) ∧ Tendsto T atTop atTop ∧ (∀ᶠ j in atTop, T j ≤ U j) ∧
      Tendsto (fun j => T j ^ r * tail j) atTop (𝓝 0) := by
  set c : ℕ → ℝ := fun j => tail j + 1 / ((j : ℝ) + 1) with hc
  have hc0 : ∀ j, 0 < c j := fun j => add_pos_of_nonneg_of_pos (h0 j) (by positivity)
  have hcl : Tendsto c atTop (𝓝 0) := by
    have := h.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [add_zero] at this
  set T0 : ℕ → ℝ := fun j => (c j)⁻¹ ^ (1 / (2 * r)) with hT0
  have hT0l : Tendsto T0 atTop atTop := by
    have h1 : Tendsto (fun j => (c j)⁻¹) atTop atTop :=
      (tendsto_nhdsWithin_iff.2 ⟨hcl, Eventually.of_forall hc0⟩).inv_tendsto_nhdsGT_zero
    exact (tendsto_rpow_atTop (by positivity)).comp h1
  have hT00 : ∀ j, 0 < T0 j := fun j => Real.rpow_pos_of_pos (inv_pos.2 (hc0 j)) _
  refine ⟨fun j => min (max (U j) 1) (T0 j), fun j => lt_min (lt_max_of_lt_right one_pos) (hT00 j),
    tendsto_inf_atTop _ (tendsto_atTop_mono (fun j => le_max_left _ _) hU) hT0l, ?_, ?_⟩
  · filter_upwards [hU.eventually_ge_atTop 1] with j hj
    exact (min_le_left _ _).trans (max_le le_rfl hj)
  · have h1 : Tendsto (fun j => c j ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have := hcl.rpow_const (p := 1 / 2) (Or.inr (by norm_num))
      rwa [Real.zero_rpow (by norm_num)] at this
    refine squeeze_zero (fun j => mul_nonneg (Real.rpow_nonneg (lt_min (lt_max_of_lt_right one_pos)
      (hT00 j)).le _) (h0 j)) (fun j => ?_) h1
    have h2 : min (max (U j) 1) (T0 j) ^ r ≤ T0 j ^ r :=
      Real.rpow_le_rpow (lt_min (lt_max_of_lt_right one_pos) (hT00 j)).le (min_le_right _ _) hr.le
    have h3 : T0 j ^ r = (c j)⁻¹ ^ (1 / 2 : ℝ) := by
      rw [hT0, ← Real.rpow_mul (inv_pos.2 (hc0 j)).le]; congr 1; field_simp
    have h4 : tail j ≤ c j := by rw [hc]; have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
                                 linarith
    calc _ ≤ T0 j ^ r * c j := mul_le_mul h2 h4 (h0 j) (Real.rpow_nonneg (hT00 j).le _)
      _ = c j ^ (1 / 2 : ℝ) := by
          rw [h3, Real.inv_rpow (hc0 j).le]
          nth_rewrite 2 [show c j = c j ^ (1 / 2 : ℝ) * c j ^ (1 / 2 : ℝ) by
            rw [← Real.rpow_add (hc0 j)]; norm_num]
          rw [inv_mul_cancel_left₀ (Real.rpow_pos_of_pos (hc0 j) _).ne']

end SemicircleCriterionSparseRandomPrincipalSubmatrices

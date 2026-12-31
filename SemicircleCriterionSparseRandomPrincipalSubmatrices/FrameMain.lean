/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.FrameNear
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.SepMean
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.PosPow
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.MomentCrit

/-!
# Spectral sums of the sampled matrix of a frame

For a frame the spectral part of the decomposition is absent. This gives the expansion of a spectral sum with cut
entries for each admissible test function.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology MeasureTheory

theorem Lo.of_le {a g g' : ℕ → ℝ} (h : Lo a g) {c : ℝ} (hc : 0 < c) (hg : ∀ᶠ j in atTop, g j ≤ c * g' j) : Lo a g' := fun ε hε => by
  filter_upwards [h (ε / c) (by positivity), hg] with j h1 h2
  calc a j ≤ ε / c * g j := h1
    _ ≤ ε / c * (c * g' j) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ε * g' j := by field_simp

theorem spectralSum_zero {ι : Type} [Fintype ι] [DecidableEq ι] {f : ℝ → ℝ} (hf : f 0 = 0) :
    spectralSum (0 : Matrix ι ι ℝ) f = 0 := by
  have h1 := spectralSum_smul (T := (0 : Matrix ι ι ℝ)) (by simp [Matrix.IsSymm]) 0 f
  rw [smul_zero] at h1
  rw [h1]
  simp only [zero_mul, hf]
  rw [spectralSum_const (by simp [Matrix.IsSymm]), mul_zero]

variable {n k d : ℕ → ℕ}

/-- The scaled array of a frame. -/
def fC (k : ℕ → ℕ) (E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ) (j : ℕ) : Matrix (Fin (n j)) (Fin (n j)) ℝ :=
  (frac (k j) (n j))⁻¹ • shrunk (k j) (frameArray (E j))

/-- The mass of the kept entries. -/
def fM (k : ℕ → ℕ) (E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ) (U : ℕ → ℝ) (p : ℝ) (j : ℕ) : ℝ :=
  frac (k j) (n j) ^ 2 * ∑ i, ∑ l, |low (U j) (fC k E j) i l| ^ p

theorem fM_nonneg (E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ) (U : ℕ → ℝ) (p : ℝ) (j : ℕ) : 0 ≤ fM k E U p j := by
  rw [fM]; positivity

variable {E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ} {α : ℝ} (h : IsSampling n k) (hF : IsFrame n d E α)
  (hE : EntryCondition n k fun j => frameArray (E j))

theorem fC_eq (E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ) (j : ℕ) : fC k E j = scaled (k j) (frameArray (E j)) :=
  (scaled_eq _).symm

include h hF

theorem frame_op (j : ℕ) : OpLe (shrunk (k j) (frameArray (E j))) 1 := fun x => by
  have h1 := frame_opLe (hF.orthonormal j) (hF.a_lt j).le x
  have h2 := frac_le_one h j
  have h3 : √(frac (k j) (n j)) ≤ 1 := Real.sqrt_le_one.2 h2
  have h4 := Real.sqrt_nonneg (frac (k j) (n j))
  rw [shrunk, quad_smul, abs_mul, abs_of_nonneg h4]
  refine (mul_le_mul h3 h1 (abs_nonneg _) zero_le_one).trans ?_
  rw [one_mul]

include hE

theorem frame_sep {p : ℝ} (hp : 2 < p) {U : ℕ → ℝ} (hU : Tendsto U atTop atTop) :
    ∃ (K t : ℝ) (T : ℕ → ℝ), Sep n k (fun j => shrunk (k j) (frameArray (E j))) (α * (1 - α)) K t p T U := by
  obtain ⟨K, hK⟩ := rows_shrunk h hF.rowsBounded
  exact ⟨K, exists_sep h (frame_conds h hF hE) (fun j => shrunk_diag (hF.isArray.diag j)) hF.isArray.pos hK hp hU⟩

/-- The spectral part is negligible for a frame. -/
theorem frame_spec {p : ℝ} (hp : 2 < p) :
    Tendsto (fun j => Np p (shrunk (k j) (frameArray (E j))) / k j) atTop (𝓝 0) := by
  obtain ⟨K, t, T, H⟩ := frame_sep h hF hE hp tendsto_natCast_atTop_atTop
  refine H.pw_lim.congr fun j => ?_
  rw [H.pw_sum, sum_eq_zero fun a _ => ?_, sub_zero]
  have h1 := (eigSeq H.conds.symm j).abs_lam_le (frame_op h hF j) a
  rw [cut, ite_eq_right (by linarith [H.one_le]), abs_zero_rpow (by linarith)]

/-- **Spectral sums of the sampled matrix of a frame**, with entries cut at a growing level. -/
theorem frame_sum {p : ℝ} (hp : 2 < p) {U : ℕ → ℝ} (hU : Tendsto U atTop atTop) {F : ℝ → ℝ}
    (hP : Pert p fun (_ : Unit) => F) (hF0 : F 0 = 0) (hFc : Continuous F) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x, |F x| ≤ A * |x| ^ p) :
    Lo (fun j => sampleMean (k j) fun S => |spectralSum (pad S (low (U j) (fC k E j))) F -
      (∫ x, F x ∂semicircle (α * (1 - α))) * k j - ∑ i, ∑ l, two F (pad S (low (U j) (fC k E j)) i l)|)
      fun j => k j + fM k E U p j := by
  have hp0 : 0 < p := by linarith
  obtain ⟨K, t, T, H⟩ := frame_sep h hF hE hp hU
  have h1 := H.main hP (fun _ => hF0) hA0 (fun _ => hA) fun _ => ()
  have h2 : ∀ᶠ j in atTop, H.G j ≤ 2 * (k j + fM k E U p j) := by
    filter_upwards [(frame_spec h hF hE hp).eventually_le_const one_pos] with j hj
    rw [div_le_one (H.k_pos j)] at hj
    have := fM_nonneg (k := k) E U p j
    show (k j : ℝ) + _ + fM k E U p j ≤ _
    linarith
  have h3 : Lo (fun j => sampleMean (k j) fun S => |spectralSum (pad S (H.Br j)) F -
      (∫ x, F x ∂semicircle (α * (1 - α))) * k j|) H.G := by
    have h4 := H.Br_red.fun_lim H.pos hFc (A := A) (D := ⌈p⌉₊) fun x => (hA x).trans
      (mul_le_mul_of_nonneg_left (by have := (le_abs_self _).trans (abs_rpow_le_poly hp0.le x); rwa [one_mul] at this) hA0)
    refine lo_of_tendsto H.samp.one_le H.le_G (h4.congr fun j => ?_)
    have hk := H.k_pos j
    rw [← sampleMean_div]
    refine sampleMean_congr fun S _ => ?_
    rw [spectralSum_submatrix (H.Br_symm j) S hF0, ← abs_of_pos hk, ← abs_div, abs_of_pos hk, sub_div,
      mul_div_cancel_right₀ _ hk.ne']
  refine ((h1.add h3).of_le two_pos h2).mono (Eventually.of_forall fun j => ?_)
  rw [← sampleMean_add]
  refine sampleMean_mono fun S _ => ?_
  have h5 : spectralSum (H.B0 j S) F = 0 := by
    rw [H.B0_zero (fun j => (frame_op h hF j).mono H.one_le), spectralSum_zero hF0]
  rw [h5, sub_zero]
  have h6 := abs_add_le (spectralSum (pad S (low (U j) (fC k E j))) F - spectralSum (pad S (H.Br j)) F -
    ∑ i, ∑ l, two F (pad S (low (U j) (fC k E j)) i l))
    (spectralSum (pad S (H.Br j)) F - (∫ x, F x ∂semicircle (α * (1 - α))) * k j)
  refine le_trans (le_of_eq ?_) h6
  congr 1; ring

end SemicircleCriterionSparseRandomPrincipalSubmatrices

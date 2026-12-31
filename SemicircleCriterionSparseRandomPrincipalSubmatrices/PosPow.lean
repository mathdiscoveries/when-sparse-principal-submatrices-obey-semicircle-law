/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.PertAdd
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Match

/-!
# Powers of the positive part

The power of the positive part is stable under perturbations of the matrix, and so are odd powers, which are
differences of two such functions.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset

/-- The power of the positive part. -/
def pp (p x : ℝ) : ℝ := max x 0 ^ p

theorem pp_nonneg (p x : ℝ) : 0 ≤ pp p x := Real.rpow_nonneg (le_max_right _ _) p

theorem pp_zero {p : ℝ} (hp : 0 < p) : pp p 0 = 0 := by rw [pp, max_self, Real.zero_rpow hp.ne']

theorem pp_of_nonneg (p : ℝ) {x : ℝ} (hx : 0 ≤ x) : pp p x = |x| ^ p := by rw [pp, max_eq_left hx, abs_of_nonneg hx]

theorem pp_of_nonpos {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : x ≤ 0) : pp p x = 0 := by
  rw [pp, max_eq_right hx, Real.zero_rpow hp.ne']

theorem pp_add_neg {p : ℝ} (hp : 0 < p) (x : ℝ) : pp p x + pp p (-x) = |x| ^ p := by
  rcases le_total 0 x with h | h
  · rw [pp_of_nonneg p h, pp_of_nonpos hp (by linarith), add_zero]
  · rw [pp_of_nonpos hp h, pp_of_nonneg p (by linarith), abs_neg, zero_add]

theorem pp_le {p : ℝ} (hp : 0 < p) (x : ℝ) : pp p x ≤ |x| ^ p := by
  have := pp_add_neg hp x
  linarith [pp_nonneg p (-x)]

theorem pp_cont {p : ℝ} (hp : 0 ≤ p) : Continuous (pp p) :=
  (continuous_id.max continuous_const).rpow_const fun _ => Or.inr hp

theorem pp_convex {p : ℝ} (hp : 1 ≤ p) : ConvexOn ℝ Set.univ (pp p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h1 : max (a • x + b • y) 0 ≤ a • max x 0 + b • max y 0 := by
    simp only [smul_eq_mul]
    refine max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)) ?_
    exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
  exact (Real.rpow_le_rpow (le_max_right _ _) h1 (by linarith)).trans
    ((convexOn_rpow hp).2 (Set.mem_Ici.2 (le_max_right x 0)) (Set.mem_Ici.2 (le_max_right y 0)) ha hb hab)

theorem pp_perturb {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x y : ℝ, |(|x + y| ^ p - |x| ^ p)| ≤ ε * |x| ^ p + C * |y| ^ p) ∧
      ∀ x y : ℝ, |pp p (x + y) - pp p x| ≤ ε * |x| ^ p + C * |y| ^ p := by
  obtain ⟨C, hC, H⟩ := abs_add_rpow_sub hp hε
  refine ⟨C, hC, H, fun x y => ?_⟩
  have h1 : |max (x + y) 0 - max x 0| ≤ |y| := by
    have := abs_max_sub_max_le_abs (x + y) x 0
    rwa [add_sub_cancel_left] at this
  have h2 := H (max x 0) (max (x + y) 0 - max x 0)
  rw [add_sub_cancel, abs_of_nonneg (le_max_right x 0), abs_of_nonneg (le_max_right (x + y) 0)] at h2
  refine h2.trans (add_le_add (mul_le_mul_of_nonneg_left (pp_le (by linarith) x) hε.le) (mul_le_mul_of_nonneg_left ?_ hC))
  exact Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)

theorem pert_pp {p : ℝ} (hp : 1 ≤ p) : Pert p fun (_ : Unit) x => pp p x := fun ε hε => by
  have hp0 : 0 < p := by linarith
  obtain ⟨C1, hC1, H1, H2⟩ := pp_perturb hp (by linarith : 0 < ε / 3)
  obtain ⟨C2, hC2, H3⟩ := Np_add_eps hp (by linarith : 0 < ε / 3)
  have hle1 : C1 ≤ max C1 C2 := le_max_left _ _
  have hle2 : C2 ≤ max C1 C2 := le_max_right _ _
  have hC : 0 ≤ max C1 C2 := hC1.trans hle1
  refine ⟨3 * max C1 C2, by positivity, fun _ ι _ _ A B hA hB => ?_⟩
  have h1 : ConvexOn ℝ Set.univ fun x => pp p x + 1 * |x| ^ p := (pp_convex hp).add (convexOn_cmul (convexOn_abs_rpow hp) zero_le_one)
  have h2 : ConvexOn ℝ Set.univ fun x => 1 * |x| ^ p - pp p x := by
    have h3 : (fun x => 1 * |x| ^ p - pp p x) = fun x => pp p (-x) := by
      ext x; have := pp_add_neg hp0 x; linarith
    rw [h3]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have := (pp_convex hp).2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
    simp only [smul_eq_mul] at this ⊢
    rwa [show -(a * x + b * y) = a * -x + b * -y by ring]
  have h4 := spectralSum_perturb (ι := ι) hp h1 h2 (by linarith : 0 ≤ ε / 3) hC zero_le_one
    (fun x y => (H2 x y).trans (add_le_add_right (mul_le_mul_of_nonneg_right hle1 (by positivity)) _))
    (fun x y => (H1 x y).trans (add_le_add_right (mul_le_mul_of_nonneg_right hle1 (by positivity)) _)) hA hB
    ((H3 ι A B hA hB).trans (add_le_add_right (mul_le_mul_of_nonneg_right hle2 (Np_nonneg hB p)) _))
  refine h4.trans (le_of_eq ?_)
  ring

/-- Differences of the two one-sided powers are stable. -/
theorem pert_odd {p : ℝ} (hp : 1 ≤ p) : Pert p fun (_ : Unit) x => 2 * pp p x - |x| ^ p := fun ε hε => by
  obtain ⟨C1, hC1, H1⟩ := pert_pp hp (ε / 3) (by linarith)
  obtain ⟨C2, hC2, H2⟩ := Np_add_eps hp (by linarith : 0 < ε / 3)
  refine ⟨2 * C1 + C2, by positivity, fun b ι _ _ A B hA hB => ?_⟩
  have h1 := H1 b ι A B hA hB
  have h2 := H2 ι A B hA hB
  have e : ∀ M : Matrix ι ι ℝ, spectralSum M (fun x => 2 * pp p x - |x| ^ p) = 2 * spectralSum M (pp p) - Np p M := fun M => by
    rw [spectralSum_fsub M (fun x => 2 * pp p x) fun x => |x| ^ p, spectralSum_fmul]; rfl
  dsimp only
  rw [e, e]
  have h3 := abs_sub (2 * (spectralSum (A + B) (pp p) - spectralSum A (pp p))) (Np p (A + B) - Np p A)
  rw [abs_mul, abs_two] at h3
  rw [show 2 * spectralSum (A + B) (pp p) - Np p (A + B) - (2 * spectralSum A (pp p) - Np p A) =
    2 * (spectralSum (A + B) (pp p) - spectralSum A (pp p)) - (Np p (A + B) - Np p A) by ring]
  change |spectralSum (A + B) (pp p) - spectralSum A (pp p)| ≤ _ at h1
  linarith

theorem two_pp {p : ℝ} (hp : 0 < p) (x : ℝ) : two (pp p) x = |x| ^ p / 2 := by
  rw [two, pp_of_nonneg p (abs_nonneg x), pp_of_nonpos hp (by linarith [abs_nonneg x]), abs_abs, add_zero]

/-- An odd power through the positive part. -/
theorem odd_pow_eq (m : ℕ) (x : ℝ) : 2 * pp ((2 * m + 1 : ℕ) : ℝ) x - |x| ^ ((2 * m + 1 : ℕ) : ℝ) = x ^ (2 * m + 1) := by
  have hp : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  rcases le_total 0 x with h | h
  · rw [pp_of_nonneg _ h, Real.rpow_natCast, abs_of_nonneg h]; ring
  · rw [pp_of_nonpos hp h, Real.rpow_natCast, abs_of_nonpos h, Odd.neg_pow ⟨m, rfl⟩]; ring

theorem two_odd (m : ℕ) (x : ℝ) : two (fun x => x ^ (2 * m + 1)) x = 0 := by
  rw [two, Odd.neg_pow ⟨m, rfl⟩]; ring

theorem pert_odd_pow (m : ℕ) : Pert ((2 * m + 1 : ℕ) : ℝ) fun (_ : Unit) x => x ^ (2 * m + 1) := by
  have h := pert_odd (p := ((2 * m + 1 : ℕ) : ℝ)) (by push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  simpa only [odd_pow_eq] using h

end SemicircleCriterionSparseRandomPrincipalSubmatrices

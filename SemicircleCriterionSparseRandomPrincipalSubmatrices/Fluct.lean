/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Reduced

/-!
# Fluctuations of the entries of a power

For matrices with the bounds and limits of `IsRed`: if the off-diagonal entries of all lower powers have vanishing
fourth moments, then the diagonal entries of the power `h` have variances that vanish on average over the indices, and
the three sums that `Limits.lean` uses to control the fluctuations of the off-diagonal entries tend to zero. One edge of each term in the variance bound is
replaced by a row maximum of the lower powers, and the rest is a sum over a tree.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology

variable {n : ℕ → ℕ} {u : ℕ → ℝ} {B : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {K s : ℝ}

/-- The fourth moments of the off-diagonal entries of the power `h` tend to zero. -/
def OffNull (u : ℕ → ℝ) (B : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (h : ℕ) : Prop :=
  Tendsto (fun j => pav (u j) fun S i l => (pad S (B j) ^ h) i l ^ 4) atTop (𝓝 0)

/-- A bound for all off-diagonal values of the kernel `KK` in the row `i`. -/
def mm {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) (h : ℕ) (S : Finset ι) (i : ι) : ℝ :=
  √(∑ l ∈ S.erase i, KK B h S i l ^ 2)

theorem KK_le_mm {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) (h : ℕ) {S : Finset ι}
    {i l : ι} (hl : l ∈ S.erase i) : KK B h S i l ≤ mm B h S i :=
  Real.le_sqrt_of_sq_le (single_le_sum (f := fun l => KK B h S i l ^ 2) (fun _ _ => sq_nonneg _) hl)

theorem mm_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) (h : ℕ) (S : Finset ι)
    (i : ι) : 0 ≤ mm B h S i := Real.sqrt_nonneg _

theorem pav_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] {u : ℝ} (h0 : 0 < u) (h1 : u ≤ 1)
    {f : Finset ι → ι → ι → ℝ} (h : ∀ S i l, 0 ≤ f S i l) : 0 ≤ pav u f :=
  vav_nonneg h0 h1 fun S i _ => sum_nonneg fun l _ => h S i l

theorem pav_mul_left {ι : Type} [Fintype ι] [DecidableEq ι] (u c : ℝ) (f : Finset ι → ι → ι → ℝ) :
    pav u (fun S i l => c * f S i l) = c * pav u f := by
  simp only [pav, ← mul_sum, vav_mul_left]

theorem mm_null (H : IsRed n u B K s) {h : ℕ} (hP : ∀ a < h, OffNull u B a) :
    Null u (fun j S i => mm (B j) h S i) := by
  constructor
  · refine (H.kerK h).row.mono H.par fun j S i _ => ?_
    have h0 : 0 ≤ ∑ l ∈ S, KK (B j) h S i l := sum_nonneg fun l _ => KK_nonneg _ _ _ _ _
    rw [abs_of_nonneg (mm_nonneg _ _ _ _), abs_of_nonneg h0]
    refine Real.sqrt_le_iff.2 ⟨h0, ?_⟩
    refine (sum_le_sum_of_subset_of_nonneg (erase_subset i S) fun _ _ _ => sq_nonneg _).trans ?_
    exact sum_sq_le_sq_sum_of_nonneg fun l _ => KK_nonneg _ _ _ _ _
  · have h1 : Tendsto (fun j => ∑ a ∈ Icc 1 (h - 1), (h : ℝ) *
        pav (u j) fun S i l => (pad S (B j) ^ a) i l ^ 4) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Icc 1 (h - 1)) fun a ha =>
        (hP a (by have := mem_Icc.1 ha; omega)).const_mul (h : ℝ)
      simpa using this
    refine squeeze_zero (fun j => vav_nonneg (H.par.pos j) (H.par.le_one j) fun _ _ _ => sq_nonneg _)
      (fun j => ?_) h1
    simp only [← pav_mul_left]
    have h2 : (∑ a ∈ Icc 1 (h - 1), pav (u j) fun S i l => (h : ℝ) * (pad S (B j) ^ a) i l ^ 4) =
        pav (u j) fun S i l => ∑ a ∈ Icc 1 (h - 1), (h : ℝ) * (pad S (B j) ^ a) i l ^ 4 := by
      simp only [pav]
      rw [← vav_sum]
      congr 1; ext S i; exact sum_comm
    rw [h2]
    refine vav_mono (H.par.pos j) (H.par.le_one j) fun S i _ => ?_
    rw [mm, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    refine sum_le_sum fun l _ => ?_
    refine (sq_sum_le _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [← pow_mul]
    refine mul_le_mul_of_nonneg_right ?_ ((even_two_mul 2).pow_nonneg _)
    rw [Nat.card_Icc]; exact_mod_cast (by omega : h - 1 + 1 - 1 ≤ h)

/-- The variance of the diagonal entries. -/
theorem diag_var (H : IsRed n u B K s) {h : ℕ} (hP : ∀ a < h, OffNull u B a) :
    Tendsto (fun j => (n j : ℝ)⁻¹ * ∑ i, bern (u j) fun S =>
      ((pad (insert i S) (B j) ^ h) i i - bern (u j) fun S => (pad (insert i S) (B j) ^ h) i i) ^ 2)
      atTop (𝓝 0) := by
  have hq := (H.qq_bdd h).kap H.par (H.kerK h) fun j S i => QQ_nonneg _ _ _ _
  refine squeeze_zero (fun j => mul_nonneg (by positivity) (sum_nonneg fun i _ =>
    bern_nonneg (H.par.pos j).le (H.par.le_one j) fun S => sq_nonneg _)) (fun j => ?_)
    ((mm_null H hP).tendsto_mul H.par hq)
  have h0 := H.par.pos j
  have h1 := H.par.le_one j
  calc _ ≤ (n j : ℝ)⁻¹ * ∑ i, bern (u j) fun S => ∑ l ∈ (insert i S).erase i,
        ((pad (insert i S) (B j) ^ h) i i - (pad ((insert i S).erase l) (B j) ^ h) i i) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
          bern_var_one h0.le h1 i fun S => (pad S (B j) ^ h) i i) (by positivity)
    _ = vav (u j) fun S i => ∑ l ∈ S.erase i,
        ((pad S (B j) ^ h) i i - (pad (S.erase l) (B j) ^ h) i i) ^ 2 := by
        rw [vav_eq h0, Fintype.card_fin]
    _ ≤ _ := by
        refine vav_mono h0 h1 fun S i hi => ?_
        rw [abs_of_nonneg (mul_nonneg (mm_nonneg _ _ _ _) (apK_nonneg (H.kerK h)
          (fun j S i => QQ_nonneg _ _ _ _) j S i)), apK, mul_sum]
        refine (sum_le_sum fun l hl => ?_).trans
          (sum_le_sum_of_subset_of_nonneg (erase_subset i S) fun l _ _ => ?_)
        · have hl' := mem_erase.1 hl
          refine (del_sq_le (B j) S hl'.2 (Ne.symm hl'.1) (Ne.symm hl'.1) h).trans ?_
          have a1 := KK_le_mm (B j) h hl
          have a2 := KK_nonneg (B j) h S i l
          have a3 := QQ_nonneg (B j) h S l
          rw [KK_symm (H.symm j) h S l i]
          calc _ = KK (B j) h S i l * (KK (B j) h S i l * QQ (B j) h S l) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right a1 (mul_nonneg a2 a3)
        · exact mul_nonneg (mm_nonneg _ _ _ _) (mul_nonneg (KK_nonneg _ _ _ _ _) (QQ_nonneg _ _ _ _))

/-- The bound for the squared change of the entry `(i, m)` when `l` is deleted. -/
def dd {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) (h : ℕ) (S : Finset ι) (i m l : ι) :
    ℝ := QQ B h S l * KK B h S i l * KK B h S l m

theorem dd_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) (h : ℕ) (S : Finset ι)
    (i m l : ι) : 0 ≤ dd B h S i m l :=
  mul_nonneg (mul_nonneg (QQ_nonneg _ _ _ _) (KK_nonneg _ _ _ _ _)) (KK_nonneg _ _ _ _ _)

/-- Three sums over triples and quadruples of sampled vertices tend to zero. -/
theorem trees_null (H : IsRed n u B K s) {h : ℕ} (hP : ∀ a < h, OffNull u B a) :
    Tendsto (fun j => pav (u j) fun S i m => ∑ l ∈ (S.erase i).erase m,
      (pad S (B j) ^ h) i m ^ 2 * dd (B j) h S i m l) atTop (𝓝 0) ∧
    Tendsto (fun j => pav (u j) fun S i m => ∑ l ∈ (S.erase i).erase m,
      dd (B j) h S i m l ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun j => pav (u j) fun S i m => (∑ l ∈ (S.erase i).erase m,
      dd (B j) h S i m l) ^ 2) atTop (𝓝 0) := by
  have hm := mm_null H hP
  have hQ0 : ∀ j S i, 0 ≤ QQ (B j) h S i := fun j S i => QQ_nonneg _ _ _ _
  have hW := (H.qq_bdd h).kap H.par (H.kerK h) hQ0
  have hW0 := apK_nonneg (H.kerK h) hQ0
  have hsub : ∀ {j} (S : Finset (Fin (n j))) i m, (S.erase i).erase m ⊆ S := fun S i m =>
    (erase_subset _ _).trans (erase_subset _ _)
  refine ⟨?_, ?_, ?_⟩
  · refine squeeze_zero (fun j => pav_nonneg (H.par.pos j) (H.par.le_one j) fun S i m =>
      sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (dd_nonneg _ _ _ _ _ _)) (fun j => ?_)
      (hm.tendsto_mul H.par (hW.kap H.par (H.ker h) hW0))
    refine vav_mono (H.par.pos j) (H.par.le_one j) fun S i hi => ?_
    refine le_trans ?_ (le_abs_self _)
    simp only [apK, mul_sum]
    refine (sum_le_sum fun m hm' => ?_).trans (sum_le_sum_of_subset_of_nonneg (erase_subset i S)
      fun m _ _ => sum_nonneg fun l _ => mul_nonneg (mm_nonneg _ _ _ _) (mul_nonneg (sq_nonneg _)
        (mul_nonneg (KK_nonneg _ _ _ _ _) (QQ_nonneg _ _ _ _))))
    refine (sum_le_sum fun l hl => ?_).trans (sum_le_sum_of_subset_of_nonneg (hsub S i m)
      fun l _ _ => mul_nonneg (mm_nonneg _ _ _ _) (mul_nonneg (sq_nonneg _)
        (mul_nonneg (KK_nonneg _ _ _ _ _) (QQ_nonneg _ _ _ _))))
    have a1 := KK_le_mm (B j) h (mem_of_mem_erase hl)
    have a2 := KK_nonneg (B j) h S l m
    rw [dd, KK_symm (H.symm j) h S m l]
    calc _ = KK (B j) h S i l * ((pad S (B j) ^ h) i m ^ 2 * (KK (B j) h S l m * QQ (B j) h S l)) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right a1 (mul_nonneg (sq_nonneg _) (mul_nonneg a2 (hQ0 j S l)))
  · have hρ := (H.kerK h).row
    have hF := ((H.qq_bdd h).pow H.par 2).mul H.par (hρ.pow H.par 2)
    have hF0 : ∀ j S i, 0 ≤ (fun j S i => QQ (B j) h S i ^ 2 *
        (∑ l ∈ S, KK (B j) h S i l) ^ 2 : Fam n) j S i := fun j S i =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    refine squeeze_zero (fun j => pav_nonneg (H.par.pos j) (H.par.le_one j) fun S i m =>
      sum_nonneg fun l _ => sq_nonneg _) (fun j => ?_)
      (hm.tendsto_mul H.par (hF.kap H.par (H.kerK h) hF0))
    refine vav_mono (H.par.pos j) (H.par.le_one j) fun S i hi => ?_
    refine le_trans ?_ (le_abs_self _)
    simp only [apK, mul_sum]
    calc _ ≤ ∑ m ∈ S, ∑ l ∈ S, mm (B j) h S i * (KK (B j) h S i l *
          (QQ (B j) h S l ^ 2 * KK (B j) h S l m ^ 2)) := by
          refine (sum_le_sum fun m hm' => ?_).trans (sum_le_sum_of_subset_of_nonneg (erase_subset i S)
            fun m _ _ => sum_nonneg fun l _ => mul_nonneg (mm_nonneg _ _ _ _)
              (mul_nonneg (KK_nonneg _ _ _ _ _) (by positivity)))
          refine (sum_le_sum fun l hl => ?_).trans (sum_le_sum_of_subset_of_nonneg (hsub S i m)
            fun l _ _ => mul_nonneg (mm_nonneg _ _ _ _)
              (mul_nonneg (KK_nonneg _ _ _ _ _) (by positivity)))
          have a1 := KK_le_mm (B j) h (mem_of_mem_erase hl)
          rw [dd]
          calc _ = KK (B j) h S i l * (KK (B j) h S i l *
                (QQ (B j) h S l ^ 2 * KK (B j) h S l m ^ 2)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right a1 (mul_nonneg (KK_nonneg _ _ _ _ _) (by positivity))
      _ ≤ _ := by
          rw [sum_comm]
          refine sum_le_sum fun l _ => ?_
          rw [← mul_sum, ← mul_sum, ← mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (mm_nonneg _ _ _ _)
          refine mul_le_mul_of_nonneg_left ?_ (KK_nonneg _ _ _ _ _)
          exact mul_le_mul_of_nonneg_left
            (sum_sq_le_sq_sum_of_nonneg fun m _ => KK_nonneg _ _ _ _ _) (sq_nonneg _)
  · have hG := (H.qq_bdd h).mul H.par (hW.kap H.par (H.kerK h) hW0)
    have hG0 : ∀ j S i, 0 ≤ (fun j S i => QQ (B j) h S i *
        apK (fun j S i l => KK (B j) h S i l) (apK (fun j S i l => KK (B j) h S i l)
          fun j S i => QQ (B j) h S i) j S i : Fam n) j S i := fun j S i =>
      mul_nonneg (hQ0 j S i) (apK_nonneg (H.kerK h) hW0 j S i)
    refine squeeze_zero (fun j => pav_nonneg (H.par.pos j) (H.par.le_one j) fun S i m => sq_nonneg _)
      (fun j => ?_) (hm.tendsto_mul H.par (hG.kap H.par (H.kerK h) hG0))
    refine vav_mono (H.par.pos j) (H.par.le_one j) fun S i hi => ?_
    refine le_trans ?_ (le_abs_self _)
    set W : Fin (n j) → ℝ := fun m => ∑ l ∈ S, KK (B j) h S m l * QQ (B j) h S l with hWd
    have hWm : ∀ m, 0 ≤ W m := fun m => sum_nonneg fun l _ =>
      mul_nonneg (KK_nonneg _ _ _ _ _) (QQ_nonneg _ _ _ _)
    have key : ∀ m ∈ S.erase i, (∑ l ∈ (S.erase i).erase m, dd (B j) h S i m l) ^ 2 ≤
        (mm (B j) h S i * W m) * ∑ l ∈ S, dd (B j) h S i m l := by
      intro m _
      have b1 : ∑ l ∈ (S.erase i).erase m, dd (B j) h S i m l ≤ mm (B j) h S i * W m := by
        rw [hWd, mul_sum]
        refine (sum_le_sum fun l hl => ?_).trans (sum_le_sum_of_subset_of_nonneg (hsub S i m)
          fun l _ _ => mul_nonneg (mm_nonneg _ _ _ _) (mul_nonneg (KK_nonneg _ _ _ _ _) (QQ_nonneg _ _ _ _)))
        have a1 := KK_le_mm (B j) h (mem_of_mem_erase hl)
        rw [dd, KK_symm (H.symm j) h S m l]
        calc _ = KK (B j) h S i l * (KK (B j) h S l m * QQ (B j) h S l) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right a1 (mul_nonneg (KK_nonneg _ _ _ _ _) (hQ0 j S l))
      have b2 : ∑ l ∈ (S.erase i).erase m, dd (B j) h S i m l ≤ ∑ l ∈ S, dd (B j) h S i m l :=
        sum_le_sum_of_subset_of_nonneg (hsub S i m) fun l _ _ => dd_nonneg _ _ _ _ _ _
      have b3 : 0 ≤ ∑ l ∈ (S.erase i).erase m, dd (B j) h S i m l :=
        sum_nonneg fun l _ => dd_nonneg _ _ _ _ _ _
      rw [sq]
      exact mul_le_mul b1 b2 b3 (mul_nonneg (mm_nonneg _ _ _ _) (hWm m))
    calc _ ≤ ∑ m ∈ S, (mm (B j) h S i * W m) * ∑ l ∈ S, dd (B j) h S i m l :=
          (sum_le_sum key).trans (sum_le_sum_of_subset_of_nonneg (erase_subset i S) fun m _ _ =>
            mul_nonneg (mul_nonneg (mm_nonneg _ _ _ _) (hWm m)) (sum_nonneg fun l _ =>
              dd_nonneg _ _ _ _ _ _))
      _ = mm (B j) h S i * ∑ l ∈ S, KK (B j) h S i l *
            (QQ (B j) h S l * ∑ m ∈ S, KK (B j) h S l m * W m) := by
          simp only [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun l _ => sum_congr rfl fun m _ => ?_
          rw [dd]; ring

end SemicircleCriterionSparseRandomPrincipalSubmatrices

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Pad

/-!
# Truncation of a matrix at a level

For a level `t > 0` the rows of energy above `t² q`, the spectral part above `t` and the entries above `t q`
are removed. What is left has bounded entries, rows and operator norm, and the squared size of the removed
part is controlled by the three squared tails.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The squared length of the row `i`. -/
def rowE (X : Matrix ι ι ℝ) (i : ι) : ℝ := ∑ l, X i l ^ 2

theorem rowE_nonneg (X : Matrix ι ι ℝ) (i : ι) : 0 ≤ rowE X i := sum_nonneg fun _ _ => sq_nonneg _

/-- The rows that are kept at level `t`. -/
def keep (X : Matrix ι ι ℝ) (t q : ℝ) : Finset ι := univ.filter fun i => rowE X i ≤ t ^ 2 * q

theorem mem_keep {X : Matrix ι ι ℝ} {t q : ℝ} {i : ι} : i ∈ keep X t q ↔ rowE X i ≤ t ^ 2 * q := by
  simp [keep]

/-- The function `x 1{t < |x|}`. -/
def cut (t x : ℝ) : ℝ := if t < |x| then x else 0

/-- The entries above `t q`. -/
def bigEnt (X : Matrix ι ι ℝ) (t q : ℝ) : Matrix ι ι ℝ := Matrix.of fun i l => cut (t * q) (X i l)

/-- A matrix without its diagonal. -/
def offd (X : Matrix ι ι ℝ) : Matrix ι ι ℝ := X - diagonal fun i => X i i

theorem offd_apply (X : Matrix ι ι ℝ) (i l : ι) : offd X i l = if i = l then 0 else X i l := by
  rw [offd, Matrix.sub_apply, diagonal_apply]
  split_ifs with h
  · subst h; ring
  · ring

/-- The truncated matrix at level `t`. -/
def trunc {X : Matrix ι ι ℝ} (e : Eig X) (t q : ℝ) : Matrix ι ι ℝ :=
  pad (keep X t q) (X - offd (e.fn (cut t)) - bigEnt X t q)

theorem cut_sq_le (t x : ℝ) : cut t x ^ 2 ≤ x ^ 2 := by
  rw [cut]; split_ifs
  · exact le_rfl
  · simpa using sq_nonneg x

theorem abs_cut_le {t : ℝ} (ht : 0 < t) (x : ℝ) : |cut t x| ≤ x ^ 2 / t := by
  rw [cut]; split_ifs with h
  · rw [le_div_iff₀ ht, ← sq_abs]; nlinarith [abs_nonneg x]
  · simpa using div_nonneg (sq_nonneg x) ht.le

theorem abs_sub_cut_le {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : |x - cut t x| ≤ t := by
  rw [cut]; split_ifs with h
  · simpa using ht
  · simpa using not_lt.1 h

theorem Eig.rowE_eq {X : Matrix ι ι ℝ} (e : Eig X) (i : ι) :
    rowE X i = ∑ a, e.lam a ^ 2 * e.u a i ^ 2 := by
  have hX : X.IsSymm := by have := e.fn_symm (fun x => x); rwa [e.fn_id] at this
  have h1 := sq_diag hX i
  rw [← sq, e.pow] at h1
  rw [rowE, ← h1]
  exact sum_congr rfl fun a _ => by ring

theorem Eig.rowE_fn {X : Matrix ι ι ℝ} (e : Eig X) (f : ℝ → ℝ) (i : ι) :
    rowE (e.fn f) i = ∑ a, f (e.lam a) ^ 2 * e.u a i ^ 2 := (e.fnEig f).rowE_eq i

section
variable {X : Matrix ι ι ℝ} (e : Eig X) {t q : ℝ}

theorem rowE_cut_le (i : ι) : rowE (e.fn (cut t)) i ≤ rowE X i := by
  rw [e.rowE_fn, e.rowE_eq]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (cut_sq_le _ _) (sq_nonneg _)

theorem abs_cut_diag_le (ht : 0 < t) (i : ι) :
    ∑ a, |cut t (e.lam a)| * e.u a i ^ 2 ≤ rowE X i / t := by
  rw [e.rowE_eq, sum_div]
  refine sum_le_sum fun a _ => ?_
  calc _ ≤ e.lam a ^ 2 / t * e.u a i ^ 2 := mul_le_mul_of_nonneg_right (abs_cut_le ht _) (sq_nonneg _)
    _ = _ := by ring

theorem abs_cut_entry_le (ht : 0 < t) {i l : ι} (hi : i ∈ keep X t q) (hl : l ∈ keep X t q) :
    |e.fn (cut t) i l| ≤ t * q := by
  have h : ∀ m ∈ keep X t q, ∑ a, |cut t (e.lam a)| * e.u a m ^ 2 ≤ t * q := fun m hm => by
    refine (abs_cut_diag_le e ht m).trans ?_
    rw [div_le_iff₀ ht]
    exact (mem_keep.1 hm).trans_eq (by ring)
  have h1 : |e.fn (cut t) i l| ≤ ∑ a, |cut t (e.lam a)| * ((e.u a i ^ 2 + e.u a l ^ 2) / 2) := by
    rw [(e.fnEig (cut t)).eq]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    change |e.u a i * e.u a l| ≤ _
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (e.u a i + e.u a l)]
    · nlinarith [sq_nonneg (e.u a i - e.u a l)]
  refine h1.trans ?_
  have h2 : ∑ a, |cut t (e.lam a)| * ((e.u a i ^ 2 + e.u a l ^ 2) / 2) =
      (∑ a, |cut t (e.lam a)| * e.u a i ^ 2 + ∑ a, |cut t (e.lam a)| * e.u a l ^ 2) / 2 := by
    rw [← sum_add_distrib, sum_div]; exact sum_congr rfl fun a _ => by ring
  rw [h2]
  linarith [h i hi, h l hl]

theorem bigEnt_symm (hX : X.IsSymm) : (bigEnt X t q).IsSymm := by
  ext i l; simp only [transpose_apply, bigEnt, of_apply, hX.apply]

theorem offd_symm (hX : X.IsSymm) : (offd X).IsSymm := by
  ext i l; simp only [transpose_apply, offd_apply, hX.apply, eq_comm]

theorem trunc_symm (hX : X.IsSymm) : (trunc e t q).IsSymm :=
  pad_symm ((hX.sub (offd_symm (e.fn_symm _))).sub (bigEnt_symm hX)) _

theorem trunc_diag (hd : ∀ i, X i i = 0) (i : ι) : trunc e t q i i = 0 := by
  rw [trunc, pad_apply]
  split_ifs
  · simp [offd_apply, bigEnt, hd, cut]
  · rfl

theorem trunc_ent (ht : 0 < t) (hq : 0 ≤ q) (i l : ι) :
    |trunc e t q i l| ≤ |X i l - cut (t * q) (X i l)| +
      if i ∈ keep X t q ∧ l ∈ keep X t q then |e.fn (cut t) i l| else 0 := by
  rw [trunc, pad_apply]
  split_ifs with h
  · rw [Matrix.sub_apply, Matrix.sub_apply, offd_apply, bigEnt, of_apply]
    split_ifs with h'
    · rw [sub_zero]; exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [show X i l - e.fn (cut t) i l - cut (t * q) (X i l) =
        (X i l - cut (t * q) (X i l)) - e.fn (cut t) i l by ring]
      exact abs_sub _ _
  · simp

theorem trunc_ent_le (ht : 0 < t) (hq : 0 ≤ q) (i l : ι) : |trunc e t q i l| ≤ 2 * t * q := by
  refine (trunc_ent e ht hq i l).trans ?_
  have h1 := abs_sub_cut_le (mul_nonneg ht.le hq) (X i l)
  have h2 : (if i ∈ keep X t q ∧ l ∈ keep X t q then |e.fn (cut t) i l| else 0) ≤ t * q := by
    split_ifs with h
    · exact abs_cut_entry_le e ht h.1 h.2
    · exact mul_nonneg ht.le hq
  linarith

theorem rowE_trunc_le (ht : 0 < t) (i : ι) :
    rowE (trunc e t q) i ≤ if i ∈ keep X t q then 9 * rowE X i else 0 := by
  split_ifs with hi
  · have h1 := rowE_cut_le (t := t) e i
    have h2 : rowE (trunc e t q) i ≤
        ∑ l, (3 * X i l ^ 2 + 3 * e.fn (cut t) i l ^ 2 + 3 * X i l ^ 2) := by
      refine sum_le_sum fun l _ => ?_
      rw [trunc, pad_apply]
      split_ifs with h
      · rw [Matrix.sub_apply, Matrix.sub_apply, offd_apply, bigEnt, of_apply]
        have h3 := cut_sq_le (t * q) (X i l)
        split_ifs with h'
        · nlinarith [sq_nonneg (X i l + cut (t * q) (X i l)), sq_nonneg (e.fn (cut t) i l)]
        · nlinarith [sq_nonneg (X i l + cut (t * q) (X i l)), sq_nonneg (X i l + e.fn (cut t) i l),
            sq_nonneg (e.fn (cut t) i l - cut (t * q) (X i l))]
      · rw [zero_pow two_ne_zero]; positivity
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at h2
    unfold rowE at h1 h2 ⊢
    linarith
  · refine le_of_eq (sum_eq_zero fun l _ => ?_)
    rw [trunc, pad_left _ hi, zero_pow two_ne_zero]

/-- The squared distance from the truncated matrix. -/
theorem trunc_dist (hX : X.IsSymm) :
    ∑ i, ∑ l, (X i l - trunc e t q i l) ^ 2 ≤ 2 * ∑ i, (if i ∈ keep X t q then 0 else rowE X i) +
      2 * spectralSum X (fun x => cut t x ^ 2) + 2 * ∑ i, ∑ l, cut (t * q) (X i l) ^ 2 := by
  have h1 : ∀ i l, (X i l - trunc e t q i l) ^ 2 ≤
      ((if i ∈ keep X t q then 0 else X i l ^ 2) + if l ∈ keep X t q then 0 else X i l ^ 2) +
        2 * e.fn (cut t) i l ^ 2 + 2 * cut (t * q) (X i l) ^ 2 := by
    intro i l
    rw [trunc, pad_apply]
    by_cases hi : i ∈ keep X t q <;> by_cases hl : l ∈ keep X t q
    · simp only [hi, hl, and_self, ite_true, zero_add]
      rw [Matrix.sub_apply, Matrix.sub_apply, offd_apply, bigEnt, of_apply]
      split_ifs
      · nlinarith [sq_nonneg (e.fn (cut t) i l), sq_nonneg (cut (t * q) (X i l))]
      · nlinarith [sq_nonneg (e.fn (cut t) i l - cut (t * q) (X i l))]
    all_goals
      simp only [hi, hl, and_false, false_and, and_self, ite_true, ite_false, sub_zero, zero_add, add_zero]
      nlinarith [sq_nonneg (e.fn (cut t) i l), sq_nonneg (cut (t * q) (X i l)), sq_nonneg (X i l)]
  have h2 : ∑ i, ∑ l, (if i ∈ keep X t q then 0 else X i l ^ 2) =
      ∑ i, (if i ∈ keep X t q then 0 else rowE X i) :=
    sum_congr rfl fun i _ => by split_ifs <;> simp [rowE]
  have h3 : ∑ i, ∑ l, (if l ∈ keep X t q then 0 else X i l ^ 2) =
      ∑ i, (if i ∈ keep X t q then 0 else rowE X i) := by
    rw [sum_comm, ← h2]
    exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by rw [hX.apply]
  have h4 : ∑ i, ∑ l, e.fn (cut t) i l ^ 2 = spectralSum X (fun x => cut t x ^ 2) := by
    rw [← spectralSum_sq (e.fn_symm _), e.spectralSum_fn]
  refine (sum_le_sum fun i _ => sum_le_sum fun l _ => h1 i l).trans (le_of_eq ?_)
  simp only [sum_add_distrib, ← mul_sum]
  rw [h2, h3, h4]; ring

theorem opLe_pad {T : Matrix ι ι ℝ} {K : ℝ} (hK : 0 ≤ K) (h : OpLe T K) (S : Finset ι) :
    OpLe (pad S T) K := fun x => by
  rw [pad_eq, quad_mul_mul, dg_transpose]
  exact (h _).trans (mul_le_mul_of_nonneg_left (dg_contr S x) hK)

/-- The parts of the truncated matrix. -/
theorem trunc_eq : trunc e t q = pad (keep X t q) (e.fn fun x => x - cut t x) +
    pad (keep X t q) (diagonal fun i => e.fn (cut t) i i) - pad (keep X t q) (bigEnt X t q) := by
  rw [trunc, ← pad_add, ← pad_sub, ← e.fn_sub (fun x => x) (cut t), e.fn_id, offd]
  congr 2; abel

theorem opLe_cut_low (ht : 0 ≤ t) : OpLe (e.fn fun x => x - cut t x) t :=
  (e.fnEig _).opLe fun a => abs_sub_cut_le ht _

theorem opLe_diagonal {d : ι → ℝ} {K : ℝ} (h : ∀ i, |d i| ≤ K) : OpLe (diagonal d) K := fun x => by
  have : quad (diagonal d) x = ∑ i, d i * x i ^ 2 := by
    rw [quad]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single i (fun j _ hj => by simp [diagonal_apply_ne _ hj.symm]) (by simp)]
    rw [diagonal_apply_eq]; ring
  rw [this, dotProduct, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg (x i)), ← sq]
  exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

theorem pad_diagonal (d : ι → ℝ) (S : Finset ι) :
    pad S (diagonal d) = diagonal fun i => if i ∈ S then d i else 0 := by
  ext i l
  rw [pad_apply, diagonal_apply, diagonal_apply]
  by_cases h : i = l
  · subst h; by_cases hi : i ∈ S <;> simp [hi]
  · simp [h]

theorem opLe_pad_bigEnt (hX : X.IsSymm) (ht : 0 < t) (hq : 0 < q) :
    OpLe (pad (keep X t q) (bigEnt X t q)) t := by
  refine opLe_of_rows (pad_symm (bigEnt_symm hX) _) fun i => ?_
  by_cases hi : i ∈ keep X t q
  · have h1 := mem_keep.1 hi
    have h2 : ∑ l, |pad (keep X t q) (bigEnt X t q) i l| ≤ ∑ l, X i l ^ 2 / (t * q) := by
      refine sum_le_sum fun l _ => ?_
      rw [pad_apply]
      split_ifs
      · exact abs_cut_le (mul_pos ht hq) _
      · simpa using by positivity
    refine h2.trans ?_
    rw [← sum_div, div_le_iff₀ (mul_pos ht hq)]
    exact h1.trans_eq (by ring)
  · rw [sum_eq_zero fun l _ => by rw [pad_left _ hi, abs_zero]]; exact ht.le

theorem opLe_trunc (hX : X.IsSymm) (ht : 0 < t) (hq : 0 < q) (hq1 : q ≤ 1) :
    OpLe (trunc e t q) (3 * t) := by
  rw [trunc_eq]
  refine (((opLe_pad ht.le (opLe_cut_low e ht.le) _).add (K := t) (L := t) ?_).sub
    (opLe_pad_bigEnt hX ht hq)).mono (by linarith)
  rw [pad_diagonal]
  refine opLe_diagonal fun i => ?_
  split_ifs with hi
  · exact (abs_cut_entry_le e ht hi hi).trans (mul_le_of_le_one_right ht.le hq1)
  · simpa using ht.le

end

end SemicircleCriterionSparseRandomPrincipalSubmatrices

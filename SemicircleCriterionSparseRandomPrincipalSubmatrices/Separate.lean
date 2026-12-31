/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.SepEntry

/-!
# Separation of the two exceptional parts

The sample is the sum of a bounded part, the kept large spectral part, the large entries that stand alone, and an
error with small `p`-th power. The second and the third part have small rank and act on different indices, so the
spectral sum of any function that vanishes at `0` and is stable under small `p`-th power changes adds up (`main` in
`SepMean.lean`). The error is measured
relative to one plus the spectral power plus the entry power, so nothing is assumed on their size.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology

theorem mean_pad_sum {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) {M : Matrix (Fin n) (Fin n) ℝ} (hd : ∀ i, M i i = 0)
    {p : ℝ} (hp : 0 < p) : sampleMean k (fun S => ∑ i, ∑ l, |pad S M i l| ^ p) ≤
      frac k n ^ 2 * ∑ i, ∑ l, |M i l| ^ p := by
  rw [sampleMean_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sampleMean_sum, mul_sum]
  refine sum_le_sum fun l _ => ?_
  by_cases hil : i = l
  · subst hil
    have : ∀ S : Finset (Fin n), |pad S M i i| ^ p = 0 := fun S => by
      rw [pad_apply, hd, ite_self, abs_zero_rpow hp]
    simp only [this]
    rw [sampleMean_const hn, hd, abs_zero_rpow hp, mul_zero]
  have h1 : ∀ S : Finset (Fin n), |pad S M i l| ^ p = |M i l| ^ p * if i ∈ S ∧ l ∈ S then 1 else 0 := fun S => by
    rw [pad_apply]; split_ifs
    · rw [mul_one]
    · rw [abs_zero_rpow hp, mul_zero]
  simp only [h1]
  rw [sampleMean_mul_left, sampleMean_pair hn hil, mul_comm]
  exact mul_le_mul_of_nonneg_right (incP_two_le hn (by omega)) (by positivity)

theorem Np_four_le {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℝ} (hp : 1 ≤ p) {a b c d : Matrix ι ι ℝ}
    (ha : a.IsSymm) (hb : b.IsSymm) (hc : c.IsSymm) (hd : d.IsSymm) :
    Np p (a - b + c + d) ≤ 8 ^ p * (Np p a + Np p b + Np p c + Np p d) := by
  have h1 := Np_sub_le hp ha hb
  have h2 := Np_add_le hp (ha.sub hb) hc
  have h3 := Np_add_le hp ((ha.sub hb).add hc) hd
  have na := Np_nonneg ha p
  have nb := Np_nonneg hb p
  have nc := Np_nonneg hc p
  have nd := Np_nonneg hd p
  have e8 : (8 : ℝ) ^ p = 2 ^ p * (2 ^ p * 2 ^ p) := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num), ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h20 : (1 : ℝ) ≤ 2 ^ p := Real.one_le_rpow (by norm_num) (by linarith)
  rw [e8]
  generalize (2 : ℝ) ^ p = w at *
  have w0 : 0 ≤ w := by linarith
  have w2 : 1 ≤ w * w := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h2 w0
  have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 w0) w0
  have h6 : w * (w * Np p c) ≤ w * (w * w) * Np p c := by
    have := mul_le_mul_of_nonneg_right h20 (mul_nonneg (mul_nonneg w0 w0) nc); nlinarith
  have h7 : w * Np p d ≤ w * (w * w) * Np p d := by
    have := mul_le_mul_of_nonneg_right w2 (mul_nonneg w0 nd); nlinarith
  nlinarith

theorem low_scalar {t T U : ℝ} (h1 : t ≤ T) (h2 : T ≤ U) (x : ℝ) : cut t x + (if |x| ≤ U then x else 0) =
    x + (if t < |x| ∧ |x| ≤ T then x else 0) + (if T < |x| ∧ |x| ≤ U then x else 0) := by
  rw [cut]
  rcases le_or_gt |x| t with a | a
  · rw [ite_eq_right (not_lt.2 a), ite_eq_left (by linarith), ite_eq_right (fun h => not_lt.2 a h.1),
      ite_eq_right (fun h => not_lt.2 (a.trans h1) h.1)]; ring
  rw [ite_eq_left a]
  rcases le_or_gt |x| T with b | b
  · rw [ite_eq_left (b.trans h2), ite_eq_left ⟨a, b⟩, ite_eq_right (fun h => not_lt.2 b h.1)]; ring
  rw [ite_eq_right (fun h : t < |x| ∧ |x| ≤ T => not_lt.2 h.2 b)]
  by_cases c : |x| ≤ U
  · rw [ite_eq_left c, ite_eq_left ⟨b, c⟩]; ring
  · rw [ite_eq_right c, ite_eq_right (fun h => c h.2)]; ring

namespace Sep
variable {n k : ℕ → ℕ} {X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s K t p : ℝ} {T U : ℕ → ℝ}
variable (H : Sep n k X s K t p T U)
include H

/-- The bounded part, in the units of the sample. -/
def Br (j : ℕ) : Matrix (Fin (n j)) (Fin (n j)) ℝ := (frac (k j) (n j))⁻¹ • truncSeq k H.conds.symm t j

/-- The large spectral part, in the units of the sample. -/
def bg (j : ℕ) : Matrix (Fin (n j)) (Fin (n j)) ℝ := (frac (k j) (n j))⁻¹ • (H.sd j).big

/-- The large spectral part of a sample, without the indices that have a large sampled entry. -/
def B0 (j : ℕ) (S : Finset (Fin (n j))) : Matrix (Fin (n j)) (Fin (n j)) ℝ :=
  pad (S \ hub (T j) (H.C j) S) (H.bg j)

theorem Br_red : IsRedF n k H.Br (9 * t ^ 2) s := (H.conds.trunc_isRedF H.samp H.diag H.pos H.one_le H.hs).2

theorem Br_symm (j : ℕ) : (H.Br j).IsSymm := H.Br_red.symm j

theorem B0_symm (j : ℕ) (S : Finset (Fin (n j))) : (H.B0 j S).IsSymm :=
  pad_symm ((H.sd j).big_symm.smul _) _

/-- With all eigenvalues below the level there is no large spectral part. -/
theorem B0_zero (h : ∀ j, OpLe (X j) t) (j : ℕ) (S : Finset (Fin (n j))) : H.B0 j S = 0 := by
  have h1 : (H.sd j).big = 0 := by
    ext i l
    rw [show (H.sd j).big i l = _ from ((eigSeq H.conds.symm j).fnEig (cut t)).eq i l]
    refine sum_eq_zero fun a _ => ?_
    have h2 := (eigSeq H.conds.symm j).abs_lam_le (h j) a
    have h3 : cut t ((eigSeq H.conds.symm j).lam a) = 0 := by rw [cut, ite_eq_right (not_lt.2 h2)]
    rw [show ((eigSeq H.conds.symm j).fnEig (cut t)).lam a = 0 from h3, zero_mul]
  have h2 : H.bg j = 0 := by rw [bg, h1, smul_zero]; rfl
  rw [B0, h2]; ext i l; rw [pad_apply]; split_ifs <;> rfl

/-- The matrix with the entries above `U j` removed is the sum of five parts. -/
theorem low_eq (j : ℕ) (h1 : t ≤ T j) (h2 : T j ≤ U j) : low (U j) (H.C j) = H.Br j +
    H.bg j - H.dgn j + band t (T j) (H.C j) + band (T j) (U j) (H.C j) := by
  have hq := H.q_pos j
  have ht : 0 < t := by linarith [H.one_le]
  have hkeep : keep (X j) t (frac (k j) (n j)) = univ := by
    ext i
    simp only [mem_univ, iff_true, mem_keep]
    exact (H.rows j i).trans (mul_le_mul_of_nonneg_right H.hK hq.le)
  ext i l
  have e1 : H.Br j i l = H.C j i l - (if i = l then 0 else H.bg j i l) - cut t (H.C j i l) := by
    have e5 : (if i = l then 0 else H.bg j i l) = (frac (k j) (n j))⁻¹ * offd ((eigSeq H.conds.symm j).fn (cut t)) i l := by
      rw [offd_apply]; split_ifs
      · rw [mul_zero]
      · rfl
    rw [e5, H.C_apply, cut_inv_mul hq, ← mul_sub, ← mul_sub]
    show (frac (k j) (n j))⁻¹ * trunc (eigSeq H.conds.symm j) t (frac (k j) (n j)) i l = _
    rw [trunc, hkeep, pad_univ]; rfl
  have e2 : (H.dgn j) i l = if i = l then H.bg j i i else 0 := by
    rw [dgn, diagonal_apply]; rfl
  have e3 := low_scalar h1 h2 (H.C j i l)
  have e4 : low (U j) (H.C j) i l = if |H.C j i l| ≤ U j then H.C j i l else 0 := rfl
  have e6 : band t (T j) (H.C j) i l = if t < |H.C j i l| ∧ |H.C j i l| ≤ T j then H.C j i l else 0 := rfl
  have e7 : band (T j) (U j) (H.C j) i l = if T j < |H.C j i l| ∧ |H.C j i l| ≤ U j then H.C j i l else 0 := rfl
  rw [← e4, ← e6, ← e7] at e3
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.add_apply, e1, e2]
  split_ifs with h
  · subst h; linarith
  · linarith

end Sep

end SemicircleCriterionSparseRandomPrincipalSubmatrices

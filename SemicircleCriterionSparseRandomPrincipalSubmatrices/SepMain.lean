/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Separate

/-!
# The spectral sums of the separated parts add up

The estimate for one sample, and its mean along the sequence.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology

namespace Sep
variable {n k : ℕ → ℕ} {X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s K t p : ℝ} {T U : ℕ → ℝ}
variable (H : Sep n k X s K t p T U)
include H

/-- The quantities that are small in mean. -/
def R1 (m : ℕ) (j : ℕ) (S : Finset (Fin (n j))) : ℝ :=
  Np p (pad S (H.bg j) - H.B0 j S) + Np p (pad S (H.dgn j)) + Np p (pad S (band t (T j) (H.C j))) +
    niso m p (T j) (U j) (H.C j) S + #(hub (T j) (H.C j) S) + ((H.sd j).big.rank : ℝ) +
    ∑ i, ∑ l, |pad S (low (T j) (H.C j)) i l| ^ p

/-- The quantities that are bounded in mean. -/
def R2 (j : ℕ) (S : Finset (Fin (n j))) : ℝ :=
  Np p (pad S (H.Br j)) + Np (p + 1) (pad S (H.Br j)) + Np p (H.B0 j S) +
    ∑ i, ∑ l, |pad S (low (U j) (H.C j)) i l| ^ p

theorem rank_B0_le (j : ℕ) (S : Finset (Fin (n j))) : (H.B0 j S).rank ≤ (H.sd j).big.rank := by
  rw [B0, pad_eq]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
  have h1 : H.bg j = ((frac (k j) (n j))⁻¹ • (1 : Matrix (Fin (n j)) (Fin (n j)) ℝ)) *
      (eigSeq H.conds.symm j).fn (cut t) := by rw [smul_mul_assoc, Matrix.one_mul]; rfl
  rw [h1]
  exact Matrix.rank_mul_le_right _ _

theorem niso_nonneg (m : ℕ) (j : ℕ) (S : Finset (Fin (n j))) : 0 ≤ niso m p (T j) (U j) (H.C j) S := by
  refine sum_nonneg fun i _ => sum_nonneg fun l _ => mul_nonneg ?_ (by positivity)
  split_ifs <;> positivity

theorem band_symm' (a b : ℝ) (j : ℕ) (S : Finset (Fin (n j))) : (pad S (band a b (H.C j))).IsSymm :=
  pad_symm (band_symm (H.C_symm j)) S

theorem dgn_symm (j : ℕ) : (H.dgn j).IsSymm := by rw [dgn]; exact Matrix.isSymm_diagonal _

theorem bg_symm (j : ℕ) : (H.bg j).IsSymm := (H.sd j).big_symm.smul _

/-- The entry sums over the entries in `(T j, U j]` and over all entries up to `U j` differ by at most `A` times the
`p`-th power sum of the entries up to `T j`. -/
theorem two_band_sub (j : ℕ) (hTU : T j ≤ U j) {f : ℝ → ℝ} (hf : f 0 = 0) {A : ℝ}
    (hA : ∀ x, |f x| ≤ A * |x| ^ p) (S : Finset (Fin (n j))) :
    |∑ i, ∑ l, two f (pad S (band (T j) (U j) (H.C j)) i l) - ∑ i, ∑ l, two f (pad S (low (U j) (H.C j)) i l)| ≤
      A * ∑ i, ∑ l, |pad S (low (T j) (H.C j)) i l| ^ p := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  have h0 := two_zero hf
  have h1 := abs_two_le hA (H.C j i l)
  have h2 := abs_two_le hA 0
  rw [h0, abs_zero] at h2
  rw [pad_apply, pad_apply, pad_apply, band, low, low, of_apply, of_apply, of_apply]
  by_cases a : i ∈ S ∧ l ∈ S
  · rw [ite_eq_left a, ite_eq_left a, ite_eq_left a]
    by_cases b : |H.C j i l| ≤ T j
    · rw [ite_eq_right (fun h => not_lt.2 b h.1), ite_eq_left (b.trans hTU), ite_eq_left b, h0, zero_sub, abs_neg]
      exact h1
    · rw [ite_eq_right b]
      by_cases c : |H.C j i l| ≤ U j
      · rw [ite_eq_left ⟨not_le.1 b, c⟩, ite_eq_left c, sub_self, abs_zero]; exact h2
      · rw [ite_eq_right (fun h => c h.2), ite_eq_right c, sub_self, abs_zero]; exact h2
  · rw [ite_eq_right a, ite_eq_right a, ite_eq_right a, sub_self, abs_zero]; exact h2

/-- **The estimate for one sample.** -/
theorem point {β : Type} {F : β → ℝ → ℝ} (hF : Pert p F) (hF0 : ∀ b, F b 0 = 0) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ b x, |F b x| ≤ A * |x| ^ p) {m : ℕ} (hm : p ≤ m + 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (b : β) (j : ℕ) (S : Finset (Fin (n j))), t ≤ T j → T j ≤ U j →
      |spectralSum (pad S (low (U j) (H.C j))) (F b) - spectralSum (pad S (H.Br j)) (F b) -
        spectralSum (H.B0 j S) (F b) - ∑ i, ∑ l, two (F b) (pad S (low (U j) (H.C j)) i l)| ≤
        M * H.R1 m j S + δ * H.R2 j S := by
  have hp := H.two_lt
  have hp1 : 1 ≤ p := by linarith
  set w : ℝ := 2 ^ p with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow (by norm_num) (by linarith)
  set ε := δ / (w + w + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hεδ : ε * (w + w + 1) = δ := by rw [hε]; field_simp
  obtain ⟨C1, hC1, G1⟩ := hF ε hε0
  obtain ⟨C2, hC2, G2⟩ := hF.add_rank hp1 (by linarith : p < p + 1) hF0 hε0
  refine ⟨C1 * (8 ^ p * 2 ^ (m + 1)) + C2 + A, by positivity, fun b j S h1 h2 => ?_⟩
  have hT := (H.Tpos j).le
  have sV := pad_symm (H.Br_symm j) S
  have sB := H.B0_symm j S
  have sI := iso_symm (T := T j) (U := U j) (H.C_symm j) S
  have sW := H.band_symm' (T j) (U j) j S
  have sD := pad_symm (H.dgn_symm j) S
  have sG := pad_symm (H.bg_symm j) S
  have sM := H.band_symm' t (T j) j S
  have hY : pad S (low (U j) (H.C j)) = pad S (H.Br j) + (H.B0 j S + iso (T j) (U j) (H.C j) S) +
      (pad S (H.bg j) - H.B0 j S - pad S (H.dgn j) + pad S (band t (T j) (H.C j)) +
        (pad S (band (T j) (U j) (H.C j)) - iso (T j) (U j) (H.C j) S)) := by
    rw [H.low_eq j h1 h2, pad_add, pad_add, pad_sub, pad_add]; abel
  have dN : ∀ {f : ℝ → ℝ}, f 0 = 0 → spectralSum (H.B0 j S + iso (T j) (U j) (H.C j) S) f =
      spectralSum (H.B0 j S) f + spectralSum (iso (T j) (U j) (H.C j) S) f := fun hf =>
    spectralSum_direct sB sI (mul_iso (H.C_symm j) S _) (iso_mul (H.C_symm j) S _) hf
  have a1 := G1 b _ (pad S (H.Br j) + (H.B0 j S + iso (T j) (U j) (H.C j) S)) _ (sV.add (sB.add sI))
    ((((sG.sub sB).sub sD).add sM).add (sW.sub sI))
  rw [← hY] at a1
  have a2 := G2 b _ _ _ sV (sB.add sI)
  rw [dN (hF0 b)] at a2
  have a3 := Np_add_le hp1 sV (sB.add sI)
  have a4 : Np p (H.B0 j S + iso (T j) (U j) (H.C j) S) = Np p (H.B0 j S) + Np p (iso (T j) (U j) (H.C j) S) :=
    dN (f := fun x => |x| ^ p) (abs_zero_rpow (by linarith))
  rw [a4] at a2 a3
  have a5 := Np_iso_le (T := T j) (U := U j) (H.C_symm j) hT (H.C_diag j) (by linarith : 0 < p) S
  have a6 : ∑ i, ∑ l, |pad S (band (T j) (U j) (H.C j)) i l| ^ p ≤
      ∑ i, ∑ l, |pad S (low (U j) (H.C j)) i l| ^ p := by
    refine sum_le_sum fun i _ => sum_le_sum fun l _ => Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
    rw [pad_apply, pad_apply]
    split_ifs
    · exact H.abs_band_low j i l
    · exact le_rfl
  have a7 := Np_four_le hp1 (sG.sub sB) sD sM (sW.sub sI)
  have a8 := Np_niso_le (T := T j) (U := U j) (H.C_symm j) hT (H.C_diag j) hp.le hm S
  have a9 := two_iso_sub_le (T := T j) (U := U j) (C := H.C j) (by linarith : 0 < p) hA0 (hF0 b) (hA b) m S
  rw [← spectralSum_match sI (iso_diag (H.C_diag j) S) (iso_match hT (H.C_diag j) S) (hF0 b)] at a9
  have a10 := H.two_band_sub j h2 (hF0 b) (hA b) S
  have a11 : ((H.B0 j S + iso (T j) (U j) (H.C j) S).rank : ℝ) ≤ (H.sd j).big.rank + #(hub (T j) (H.C j) S) := by
    exact_mod_cast (rank_add_le' _ _).trans (add_le_add (H.rank_B0_le j S) (rank_iso_le S))
  -- the signs
  have n1 := Np_nonneg sV p
  have n2 := Np_nonneg sV (p + 1)
  have n3 := Np_nonneg sB p
  have n4 := Np_nonneg (sG.sub sB) p
  have n5 := Np_nonneg sD p
  have n6 := Np_nonneg sM p
  have n7 := H.niso_nonneg m j S
  have n8 : 0 ≤ ∑ i, ∑ l, |pad S (low (T j) (H.C j)) i l| ^ p := by positivity
  have n9 : 0 ≤ ∑ i, ∑ l, |pad S (low (U j) (H.C j)) i l| ^ p := by positivity
  have n10 : (0 : ℝ) ≤ #(hub (T j) (H.C j) S) := Nat.cast_nonneg _
  have n11 : (0 : ℝ) ≤ (H.sd j).big.rank := Nat.cast_nonneg _
  have e2 : (1 : ℝ) ≤ 2 ^ (m + 1) := one_le_pow₀ (by norm_num)
  rw [R1, R2]
  generalize Np p (pad S (H.Br j)) = v at *
  generalize Np (p + 1) (pad S (H.Br j)) = v' at *
  generalize Np p (H.B0 j S) = b0 at *
  generalize Np p (iso (T j) (U j) (H.C j) S) = ni at *
  generalize Np p (pad S (H.bg j) - H.B0 j S) = x1 at *
  generalize Np p (pad S (H.dgn j)) = x2 at *
  generalize Np p (pad S (band t (T j) (H.C j))) = x3 at *
  generalize Np p (pad S (band (T j) (U j) (H.C j)) - iso (T j) (U j) (H.C j) S) = x4 at *
  generalize niso m p (T j) (U j) (H.C j) S = nn at *
  generalize ∑ i, ∑ l, |pad S (low (T j) (H.C j)) i l| ^ p = eT at *
  generalize ∑ i, ∑ l, |pad S (low (U j) (H.C j)) i l| ^ p = eU at *
  generalize ∑ i, ∑ l, |pad S (band (T j) (U j) (H.C j)) i l| ^ p = eB at *
  generalize (#(hub (T j) (H.C j) S) : ℝ) = h at *
  generalize ((H.sd j).big.rank : ℝ) = rk at *
  generalize ((H.B0 j S + iso (T j) (U j) (H.C j) S).rank : ℝ) = rn at *
  generalize Np p (pad S (H.bg j) - H.B0 j S - pad S (H.dgn j) + pad S (band t (T j) (H.C j)) +
        (pad S (band (T j) (U j) (H.C j)) - iso (T j) (U j) (H.C j) S)) = ne at *
  generalize Np p (pad S (H.Br j) + (H.B0 j S + iso (T j) (U j) (H.C j) S)) = nm at *
  generalize spectralSum (pad S (low (U j) (H.C j))) (F b) = y1 at *
  generalize spectralSum (pad S (H.Br j) + (H.B0 j S + iso (T j) (U j) (H.C j) S)) (F b) = y2 at *
  generalize spectralSum (pad S (H.Br j)) (F b) = y3 at *
  generalize spectralSum (H.B0 j S) (F b) = y4 at *
  generalize spectralSum (iso (T j) (U j) (H.C j) S) (F b) = y5 at *
  generalize ∑ i, ∑ l, two (F b) (pad S (band (T j) (U j) (H.C j)) i l) = y6 at *
  generalize ∑ i, ∑ l, two (F b) (pad S (low (U j) (H.C j)) i l) = y7 at *
  have b1 : |y1 - y3 - y4 - y7| ≤ |y1 - y2| + |y2 - y3 - (y4 + y5)| + |y5 - y6| + |y6 - y7| := by
    have := abs_add_le (y1 - y2 + (y2 - y3 - (y4 + y5)) + (y5 - y6)) (y6 - y7)
    have h3 := abs_add_le (y1 - y2 + (y2 - y3 - (y4 + y5))) (y5 - y6)
    have h4 := abs_add_le (y1 - y2) (y2 - y3 - (y4 + y5))
    rw [show y1 - y2 + (y2 - y3 - (y4 + y5)) + (y5 - y6) + (y6 - y7) = y1 - y3 - y4 - y7 by ring] at this
    linarith
  have b2 : ne ≤ 8 ^ p * 2 ^ (m + 1) * (x1 + x2 + x3 + nn) := by
    refine a7.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : (x1 + x2 + x3) ≤ 2 ^ (m + 1) * (x1 + x2 + x3) := le_mul_of_one_le_left (by linarith) e2
    linarith
  have b3 : ε * nm + ε * (v + (b0 + ni) + v') ≤ δ * (v + v' + b0 + eU) := by
    rw [← hεδ, mul_assoc, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hε0.le
    have t1 : w * (b0 + ni) ≤ w * (b0 + eU) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have t2 : 0 ≤ w * v' := by positivity
    have t3 : 0 ≤ w * (v + v' + b0 + eU) := by positivity
    have t4 : (w + w + 1) * (v + v' + b0 + eU) = w * (v + v' + b0 + eU) + w * (v + v' + b0 + eU) +
      (v + v' + b0 + eU) := by ring
    rw [t4]
    linarith
  have b4 := mul_le_mul_of_nonneg_left b2 hC1
  have b5 := mul_le_mul_of_nonneg_left a11 hC2
  set Q := x1 + x2 + x3 + nn + h + rk + eT with hQ
  have b6 : C1 * (8 ^ p * 2 ^ (m + 1) * (x1 + x2 + x3 + nn)) ≤ C1 * (8 ^ p * 2 ^ (m + 1)) * Q := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have b7 : C2 * (rk + h) ≤ C2 * Q := mul_le_mul_of_nonneg_left (by linarith) hC2
  have b8 : A * nn + A * eT ≤ A * Q := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hA0
  rw [add_mul, add_mul]
  linarith

end Sep

end SemicircleCriterionSparseRandomPrincipalSubmatrices

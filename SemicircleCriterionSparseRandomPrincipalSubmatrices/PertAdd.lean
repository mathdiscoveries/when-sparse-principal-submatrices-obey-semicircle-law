/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Psd
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Pad

/-!
# Adding a matrix of small rank

If a function vanishes at `0` and its spectral sum changes little under small changes of a matrix, then the spectral
sum is almost additive on the sum of a matrix with a higher moment and a matrix of small rank: the first is compressed to the kernel of the
second, which costs a matrix of small rank.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset

/-- The spectral sums of the functions `F b` change little under changes that are small in the `p`-th power,
uniformly over all symmetric matrices and over the family. -/
def Pert (p : ℝ) {β : Type} (F : β → ℝ → ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (b : β) (ι : Type) [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ), A.IsSymm → B.IsSymm →
    |spectralSum (A + B) (F b) - spectralSum A (F b)| ≤ ε * Np p A + C * Np p B

theorem pert_rpow {p : ℝ} (hp : 1 ≤ p) : Pert p fun (_ : Unit) x => |x| ^ p := fun _ hε => by
  obtain ⟨C, hC, H⟩ := Np_add_eps hp hε
  exact ⟨C, hC, fun _ => H⟩

theorem rank_add_le' {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  refine (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans ?_
  exact Submodule.finrank_add_le_finrank_add_finrank _ _

/-- The compression to the kernel of `N`. -/
theorem exists_compress {ι : Type} [Fintype ι] [DecidableEq ι] {V N : Matrix ι ι ℝ} (hV : V.IsSymm)
    (hN : N.IsSymm) : ∃ V' : Matrix ι ι ℝ, V'.IsSymm ∧ V' * N = 0 ∧ N * V' = 0 ∧
      (V - V').rank ≤ 2 * N.rank ∧ ∀ p : ℝ, 1 ≤ p → Np p V' ≤ Np p V := by
  obtain ⟨e⟩ := exists_eig hN
  set Q := e.fn fun x => if x = 0 then 1 else 0 with hQ
  set P := e.fn fun x => if x = 0 then 0 else 1 with hP
  have hQs : Q.IsSymm := e.fn_symm _
  have hPs : P.IsSymm := e.fn_symm _
  have h0 : e.fn (fun _ => 0) = 0 := by
    ext i j; rw [(e.fnEig _).eq]; exact sum_eq_zero fun a _ => zero_mul _
  have h1 : e.fn (fun _ => 1) = 1 := by
    ext i j
    rw [(e.fnEig _).eq, Matrix.one_apply, ← e.compl i j]
    exact sum_congr rfl fun a _ => one_mul _
  have hQN : Q * N = 0 := by
    conv_lhs => rw [← e.fn_id, hQ, e.fn_mul]
    rw [← h0]; congr 1; ext x; split_ifs with h <;> simp [h]
  have hNQ : N * Q = 0 := by
    conv_lhs => rw [← e.fn_id, hQ, e.fn_mul]
    rw [← h0]; congr 1; ext x; split_ifs with h <;> simp [h]
  have hPQ : P + Q = 1 := by
    rw [hP, hQ, e.fn_add, ← h1]; congr 1; ext x; split_ifs <;> simp
  have hc : ∀ x : ι → ℝ, (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) ≤ x ⬝ᵥ x := fun x => by
    have := mulVec_sq_le hQs ((e.fnEig _).opLe (K := 1) fun a => by
      show |if e.lam a = 0 then (1 : ℝ) else 0| ≤ 1
      split_ifs <;> simp) x
    simpa using this
  have hrank : P.rank = N.rank := by
    have h2 : (P.rank : ℝ) = N.rank := by
      rw [rank_eq_spectralSum hPs, rank_eq_spectralSum hN, hP, e.spectralSum_fn]
      refine spectralSum_congr fun x => ?_
      by_cases h : x = 0 <;> simp [h]
    exact_mod_cast h2
  refine ⟨Q * V * Qᵀ, isSymm_mul_mul hV Q, ?_, ?_, ?_, fun p hp => ?_⟩
  · rw [hQs.eq, Matrix.mul_assoc, hQN, Matrix.mul_zero]
  · rw [hQs.eq, Matrix.mul_assoc, ← Matrix.mul_assoc, hNQ, Matrix.zero_mul]
  · have h3 : V - Q * V * Qᵀ = P * V + Q * V * P := by
      rw [hQs.eq, eq_sub_of_add_eq hPQ]
      noncomm_ring
    rw [h3]
    have h4 := rank_add_le' (P * V) (Q * V * P)
    have h5 := Matrix.rank_mul_le_left P V
    have h6 := Matrix.rank_mul_le_right (Q * V) P
    omega
  · exact spectralSum_compress_le hV Q (fun x => by rw [hQs.eq]; exact hc x) hc (convexOn_abs_rpow hp)
      (abs_zero_rpow (by linarith)) fun x => by positivity

/-- **Almost additivity on a sum with a matrix of small rank.** -/
theorem Pert.add_rank {p q : ℝ} (hp : 1 ≤ p) (hq : p < q) {β : Type} {F : β → ℝ → ℝ} (hf : Pert p F)
    (hf0 : ∀ b, F b 0 = 0) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (b : β) (ι : Type) [Fintype ι] [DecidableEq ι] (V N : Matrix ι ι ℝ), V.IsSymm → N.IsSymm →
      |spectralSum (V + N) (F b) - spectralSum V (F b) - spectralSum N (F b)| ≤
        ε * (Np p V + Np p N + Np q V) + C * N.rank := by
  obtain ⟨C1, hC1, H1⟩ := hf (ε / 2) (by linarith)
  set δ := ε / (2 * (C1 + 1) * (2 ^ q * 2)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨C2, hC2, H2⟩ := Np_le_rank (p := p) (q := q) (by linarith) hq hδ0
  refine ⟨2 * C1 * (C2 * 2), by positivity, fun b ι _ _ V N hV hN => ?_⟩
  set f := F b with hfb
  have hf0 : f 0 = 0 := hf0 b
  obtain ⟨V', hV', h1, h2, hr, hle⟩ := exists_compress hV hN
  have hR := hV.sub hV'
  have hq1 : 1 ≤ q := by linarith
  have a1 := H1 b ι (V' + N) (V - V') (hV'.add hN) hR
  have a2 := H1 b ι V' (V - V') hV' hR
  rw [show V' + N + (V - V') = V + N by abel] at a1
  rw [add_sub_cancel] at a2
  rw [spectralSum_direct hV' hN h1 h2 hf0] at a1
  have a3 : Np p (V' + N) = Np p V' + Np p N :=
    spectralSum_direct hV' hN h1 h2 (f := fun x => |x| ^ p) (abs_zero_rpow (by linarith))
  rw [a3] at a1
  have a4 := H2 ι (V - V') hR
  have a5 := Np_sub_le hq1 hV hV'
  have a6 := hle p hp
  have a7 := hle q hq1
  have a8 : ((V - V').rank : ℝ) ≤ 2 * N.rank := by exact_mod_cast hr
  have hV0 := Np_nonneg hV q
  have hN0 := Np_nonneg hN p
  have hV1 := Np_nonneg hV p
  have a9 : Np p (V - V') ≤ δ * (2 ^ q * 2 * Np q V) + C2 * (2 * N.rank) := by
    refine a4.trans (add_le_add (mul_le_mul_of_nonneg_left (a5.trans ?_) hδ0.le)
      (mul_le_mul_of_nonneg_left a8 hC2))
    have : (2 : ℝ) ^ q * Np q V' ≤ 2 ^ q * Np q V := mul_le_mul_of_nonneg_left a7 (by positivity)
    linarith
  have a10 : 2 * C1 * (δ * (2 ^ q * 2 * Np q V)) ≤ ε * Np q V := by
    have : 2 * C1 * (δ * (2 ^ q * 2 * Np q V)) = ε * (C1 / (C1 + 1)) * Np q V := by rw [hδ]; field_simp
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ hV0
    exact mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).2 (by linarith))
  have a11 := mul_le_mul_of_nonneg_left a9 (by positivity : 0 ≤ 2 * C1)
  have a12 : |spectralSum (V + N) f - spectralSum V f - spectralSum N f| ≤
      |spectralSum (V + N) f - (spectralSum V' f + spectralSum N f)| +
      |spectralSum V f - spectralSum V' f| := by
    rw [show spectralSum (V + N) f - spectralSum V f - spectralSum N f =
      (spectralSum (V + N) f - (spectralSum V' f + spectralSum N f)) -
        (spectralSum V f - spectralSum V' f) by ring]
    exact abs_sub _ _
  have a13 := mul_le_mul_of_nonneg_left a6 hε.le
  have a14 : 0 ≤ ε * Np p N := by positivity
  linarith

end SemicircleCriterionSparseRandomPrincipalSubmatrices

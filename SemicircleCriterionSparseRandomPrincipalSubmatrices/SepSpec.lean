/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Order
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.SpecMain
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Match

/-!
# The large spectral part along a sequence

The conditions under which the parts of a sample are separated, and the estimates for the part of the matrix with
eigenvalues above the fixed level, with the indices removed that have a large sampled entry.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology

/-- The assumptions of the separation: a zero-diagonal sequence with the three conditions and bounded rows, a
fixed level `t`, a level `T j` tending to infinity slowly, and a cutoff `U j` above it. The matrix `X` is in the
units `√q A`. -/
structure Sep (n k : ℕ → ℕ) (X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (s K t p : ℝ) (T U : ℕ → ℝ) : Prop where
  samp : IsSampling n k
  conds : Conds n k X s
  diag : ∀ j i, X j i i = 0
  pos : 0 < s
  rows : ∀ j i, rowE (X j) i ≤ K * frac (k j) (n j)
  one_le : 1 ≤ t
  hK : K ≤ t ^ 2
  hs : 2 * s ≤ t ^ 2
  two_lt : 2 < p
  Tpos : ∀ j, 0 < T j
  Tlim : Tendsto T atTop atTop
  TU : ∀ᶠ j in atTop, T j ≤ U j
  tail : Tendsto (fun j => T j ^ (p - 2) *
    ((∑ i, ∑ l, cut (t * frac (k j) (n j)) (X j i l) ^ 2) / k j)) atTop (𝓝 0)

namespace Sep
variable {n k : ℕ → ℕ} {X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s K t p : ℝ} {T U : ℕ → ℝ}

/-- The matrix in the units of the sample. -/
def C (_ : Sep n k X s K t p T U) (j : ℕ) : Matrix (Fin (n j)) (Fin (n j)) ℝ := (frac (k j) (n j))⁻¹ • X j

variable (H : Sep n k X s K t p T U)
include H

theorem C_symm (j : ℕ) : (H.C j).IsSymm := (H.conds.symm j).smul _
theorem C_diag (j : ℕ) (i : Fin (n j)) : H.C j i i = 0 := by
  rw [C, Matrix.smul_apply, H.diag, smul_zero]

theorem q_pos (j : ℕ) : 0 < frac (k j) (n j) := H.samp.frac_pos j

theorem C_rows (j : ℕ) (i : Fin (n j)) : frac (k j) (n j) * rowE (H.C j) i ≤ K := by
  have h0 := H.q_pos j
  have h1 : frac (k j) (n j) * rowE (H.C j) i = (frac (k j) (n j))⁻¹ * rowE (X j) i := by
    rw [C, rowE, rowE, mul_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul]; field_simp
  rw [h1, inv_mul_le_iff₀ h0, mul_comm]; exact H.rows j i

theorem K_nonneg : 0 ≤ K := by
  have h := H.C_rows 0 ⟨0, H.samp.n_pos 0⟩
  exact (mul_nonneg (H.q_pos 0).le (rowE_nonneg _ _)).trans h

/-- The data for the large spectral part. -/
def sd (j : ℕ) : SD t where
  n := n j
  k := k j
  X := X j
  e := eigSeq H.conds.symm j
  R := hub (T j) (H.C j)
  one_le := H.samp.one_le j
  le := H.samp.le j
  diag i := by
    have ht : 0 < t := by linarith [H.one_le]
    refine (abs_cut_diag_le _ ht i).trans ?_
    rw [div_le_iff₀ ht]
    refine (H.rows j i).trans ?_
    have := mul_le_mul_of_nonneg_right H.hK (H.q_pos j).le
    linarith
  sub S := fun _ hx => (mem_hub.1 hx).1

theorem hub_rate_lim : Tendsto (fun j => K / T j ^ 2) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp H.Tlim)

theorem good {c : ℝ} (hc : 0 < c) (k0 : ℕ) : ∀ᶠ j in atTop, (H.sd j).Good c k0 := by
  filter_upwards [H.samp.size.eventually_ge_atTop k0, H.samp.sparse.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    H.hub_rate_lim.eventually_le_const hc] with j h1 h2 h3
  refine ⟨h1, h2, fun i => ?_⟩
  exact (mean_hub (H.samp.one_le j) (H.samp.le j) (H.Tpos j) (H.C_diag j) (H.C_rows j) i).trans
    (mul_le_mul_of_nonneg_right h3 (H.q_pos j).le)

theorem tail_spec_lim : Tendsto (fun j => spectralSum (X j) (fun x => cut t x ^ 2) / k j) atTop (𝓝 0) :=
  H.conds.spec t (by linarith [H.one_le])

theorem cut_sq_ge (x : ℝ) : |cut t x| ≤ cut t x ^ 2 := by
  have h1 := H.one_le
  rw [cut]; split_ifs with h
  · rw [← sq_abs]; nlinarith
  · simp

theorem tr_le (j : ℕ) : (H.sd j).tr ≤ spectralSum (X j) fun x => cut t x ^ 2 := by
  rw [(eigSeq H.conds.symm j).sum]
  exact sum_le_sum fun a _ => H.cut_sq_ge _

theorem rank_le (j : ℕ) : ((H.sd j).big.rank : ℝ) ≤ spectralSum (X j) fun x => cut t x ^ 2 := by
  rw [rank_eq_spectralSum (H.sd j).big_symm, SD.big, (H.sd j).e.spectralSum_fn, (H.sd j).e.sum,
    (eigSeq H.conds.symm j).sum]
  refine sum_le_sum fun a _ => ?_
  show (if cut t ((eigSeq H.conds.symm j).lam a) = 0 then (0 : ℝ) else 1) ≤ _
  split_ifs with h
  · positivity
  · have h1 := H.one_le
    rw [cut] at h ⊢
    split_ifs at h ⊢ with h2
    · rw [← sq_abs]; nlinarith
    · exact absurd rfl h

theorem pw_sum (j : ℕ) : (H.sd j).pw p = ∑ a : Fin (n j), |cut t ((eigSeq H.conds.symm j).lam a)| ^ p := by
  rw [SD.pw, SD.ab, Np, (H.sd j).e.spectralSum_fn, (H.sd j).e.sum]
  refine sum_congr rfl fun a _ => ?_
  rw [abs_abs]; rfl

theorem pw_le (j : ℕ) : (H.sd j).pw p ≤ Np p (X j) := by
  have hp := H.two_lt
  rw [SD.pw, SD.ab, Np, Np, (H.sd j).e.spectralSum_fn, (H.sd j).e.sum,
    (eigSeq H.conds.symm j).sum]
  refine sum_le_sum fun a _ => ?_
  show |(|cut t ((eigSeq H.conds.symm j).lam a)|)| ^ p ≤ _
  rw [abs_abs]
  refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
  exact sq_le_sq.1 (cut_sq_le _ _)

theorem k_pos (j : ℕ) : (0 : ℝ) < k j := by exact_mod_cast H.samp.one_le j

/-- The sum of `|λ|^p` over the eigenvalues with `|λ| ≤ t`, divided by `k`, tends to zero. -/
theorem pw_lim : Tendsto (fun j => (Np p (X j) - (H.sd j).pw p) / k j) atTop (𝓝 0) := by
  have hp := H.two_lt
  have ht : 0 < t := by linarith [H.one_le]
  obtain ⟨M, hM, HM⟩ := H.conds.bdd H.samp
  refine tendsto_zero_of_le (fun j => div_nonneg (by linarith [H.pw_le j]) (Nat.cast_nonneg _)) fun ε hε => ?_
  obtain ⟨δ, hδ, hδ'⟩ := exists_small_rpow (a := p - 2) (δ := ε / (M + 1)) (by linarith) (by positivity)
  refine ⟨fun j => ε + t ^ (p - 2) * (spectralSum (X j) (fun x => cut δ x ^ 2) / k j), ε, le_rfl, ?_,
    Eventually.of_forall fun j => ?_⟩
  · simpa using tendsto_const_nhds.add ((H.conds.spec δ hδ).const_mul (t ^ (p - 2)))
  have hk := H.k_pos j
  have h1 : Np p (X j) - (H.sd j).pw p ≤ δ ^ (p - 2) * ∑ i, rowE (X j) i +
      t ^ (p - 2) * spectralSum (X j) (fun x => cut δ x ^ 2) := by
    have h2 : ∑ i, rowE (X j) i = spectralSum (X j) fun x => |x| ^ (2 : ℝ) := (Np_two (H.conds.symm j)).symm
    rw [h2, H.pw_sum, Np, (eigSeq H.conds.symm j).sum,
      (eigSeq H.conds.symm j).sum, (eigSeq H.conds.symm j).sum, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    generalize (eigSeq H.conds.symm j).lam a = x
    rw [Real.rpow_two, sq_abs]
    by_cases hx : t < |x|
    · rw [cut, ite_eq_left hx, sub_self]; positivity
    · rw [cut, ite_eq_right hx, abs_zero_rpow (by linarith), sub_zero]
      exact rpow_split hp hδ (not_lt.1 hx)
  rw [div_le_iff₀ hk]
  refine h1.trans ?_
  have h3 := HM j
  rw [div_le_iff₀ hk] at h3
  have h4 : 0 ≤ ∑ i, rowE (X j) i := sum_nonneg fun i _ => rowE_nonneg _ _
  have h5 := mul_le_mul_of_nonneg_right hδ' h4
  have h6 : ε / (M + 1) * ∑ i, rowE (X j) i ≤ ε * k j := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_pos hε hk]
  have h7 : t ^ (p - 2) * spectralSum (X j) (fun x => cut δ x ^ 2) =
      t ^ (p - 2) * (spectralSum (X j) (fun x => cut δ x ^ 2) / k j) * k j := by field_simp
  rw [add_mul, ← h7]; linarith

/-- **A small quantity for the data is small along the sequence.** -/
theorem lo_sm {Q : SD t → ℝ} (h : Sm t p Q) {g : ℕ → ℝ} (hg : ∀ j, k j + Np p (X j) ≤ g j) :
    Lo (fun j => Q (H.sd j)) g := by
  intro ε hε
  obtain ⟨A, c, k0, hA, hc, h1⟩ := h (ε / 2) (by linarith)
  have hk : ∀ j, (k j : ℝ) ≤ k j := fun j => le_rfl
  have h2 := (lo_of_tendsto H.samp.one_le hk H.tail_spec_lim).smul A hA (fun j => Nat.cast_nonneg _) (ε / 2)
    (by linarith)
  filter_upwards [H.good hc k0, h2] with j j1 j2
  have j3 := h1 _ j1
  have j4 := mul_le_mul_of_nonneg_left (H.tr_le j) hA
  have j5 := mul_le_mul_of_nonneg_left (H.pw_le j) (by linarith : 0 ≤ ε / 2)
  have j6 := mul_le_mul_of_nonneg_left (hg j) hε.le
  have j7 := mul_pos hε (H.k_pos j)
  have j8 := mul_nonneg hε.le (Np_nonneg (H.conds.symm j) p)
  linarith

end Sep

end SemicircleCriterionSparseRandomPrincipalSubmatrices

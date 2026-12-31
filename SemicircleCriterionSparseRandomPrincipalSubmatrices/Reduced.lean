/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Walk
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Vertex

/-!
# Matrices with bounded scales

The hypotheses on the reduced matrix, the bounds for all moments of the diagonal entries and of the rows of
the powers of its random principal submatrices, and the kernels that these powers define.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology

/-- The bounds and limits for a sequence of matrices `B` and probabilities `u`: the operator norm of
`u B`, the entries and the row energies are at most `K`, the row energies tend to `s` in mean square, and the
fourth moments of the entries and of the spectrum tend to zero. -/
structure IsRed (n : ℕ → ℕ) (u : ℕ → ℝ) (B : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (K s : ℝ) :
    Prop where
  par : IsPar n u
  small : Tendsto u atTop (𝓝 0)
  symm : ∀ j, (B j).IsSymm
  diag : ∀ j i, B j i i = 0
  one_le : 1 ≤ K
  op : ∀ j, OpLe (u j • B j) K
  ent : ∀ j i l, |B j i l| ≤ K
  row : ∀ j i, u j * ∑ l, B j i l ^ 2 ≤ K
  rowlim : Tendsto (fun j => (∑ i, (u j * ∑ l, B j i l ^ 2 - s) ^ 2) / n j) atTop (𝓝 0)
  four : Tendsto (fun j => u j / n j * ∑ i, ∑ l, B j i l ^ 4) atTop (𝓝 0)
  spec : Tendsto (fun j => u j / n j * ∑ i, ∑ l, (u j * (B j * B j) i l) ^ 2) atTop (𝓝 0)

variable {n : ℕ → ℕ} {u : ℕ → ℝ} {B : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {K s : ℝ}

theorem IsRed.sum_sq_le (H : IsRed n u B K s) (j : ℕ) :
    u j * ∑ i, ∑ l, B j i l ^ 2 ≤ n j * K := by
  rw [mul_sum]
  refine (sum_le_sum fun i _ => H.row j i).trans_eq ?_
  simp

theorem IsRed.trace_bound (H : IsRed n u B K s) (m : ℕ) :
    ∃ C, ∀ j, vav (u j) (fun S i => (pad S (B j) ^ (2 * m)) i i) ≤ C := by
  rcases m with _ | r
  · refine ⟨1, fun j => ?_⟩
    have : Nonempty (Fin (n j)) := ⟨⟨0, H.par.size j⟩⟩
    simpa using (vav_const (ι := Fin (n j)) (H.par.pos j) 1).le
  obtain ⟨C, hC, h⟩ := master_bern r
  have hK0 : 0 < K := lt_of_lt_of_le one_pos H.one_le
  refine ⟨C * (3 * K ^ (2 * r + 1)), fun j => ?_⟩
  have hu := H.par.pos j
  have hn : (0 : ℝ) < n j := by exact_mod_cast H.par.size j
  have h1 := h (Fin (n j)) (u j) hu.le (H.par.le j) (B j) (H.symm j) (H.diag j)
  have hs := H.sum_sq_le j
  have hrow0 : ∀ i, 0 ≤ u j * ∑ l, B j i l ^ 2 := fun i =>
    mul_nonneg hu.le (sum_nonneg fun _ _ => sq_nonneg _)
  have k1 : ((u j • B j) ^ (2 * r + 2)).trace ≤ u j * n j * K ^ (2 * r + 1) := by
    have e1 : ((u j • B j) ^ (2 * r + 2)).trace = Np ((2 * (r + 1) : ℕ) : ℝ) (u j • B j) := by
      rw [Np_even ((H.symm j).smul _)]; congr 2
    have e2 := Np_le_op ((H.symm j).smul (u j)) (H.op j) (p := 2) (q := ((2 * (r + 1) : ℕ) : ℝ))
      (by norm_num) (by push_cast; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
    have e3 : K ^ ((((2 * (r + 1) : ℕ) : ℝ)) - 2) = K ^ (2 * r) := by
      rw [← Real.rpow_natCast]; congr 1; push_cast; ring
    have e4 : Np 2 (u j • B j) ≤ u j * (n j * K) := by
      rw [Np_two ((H.symm j).smul _)]
      calc _ = u j * (u j * ∑ i, ∑ l, B j i l ^ 2) := by
            rw [mul_sum, mul_sum]
            refine sum_congr rfl fun i _ => ?_
            rw [mul_sum, mul_sum]
            exact sum_congr rfl fun l _ => by rw [Matrix.smul_apply, smul_eq_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs hu.le
    rw [e1]
    refine e2.trans ?_
    rw [e3]
    calc _ ≤ K ^ (2 * r) * (u j * (n j * K)) := mul_le_mul_of_nonneg_left e4 (by positivity)
      _ = _ := by ring
  have k2 : u j * ∑ i, (u j * ∑ l, B j i l ^ 2) ^ (r + 1) ≤ u j * n j * K ^ (2 * r + 1) := by
    have : ∑ i, (u j * ∑ l, B j i l ^ 2) ^ (r + 1) ≤ ∑ _i : Fin (n j), K ^ (2 * r + 1) :=
      sum_le_sum fun i _ => (pow_le_pow_left₀ (hrow0 i) (H.row j i) _).trans
        (pow_le_pow_right₀ H.one_le (by omega))
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    calc _ ≤ u j * (n j * K ^ (2 * r + 1)) := mul_le_mul_of_nonneg_left this hu.le
      _ = _ := by ring
  have k3 : u j ^ 2 * ∑ i, ∑ l, (B j i l ^ 2) ^ (r + 1) ≤ u j * n j * K ^ (2 * r + 1) := by
    have : ∑ i, ∑ l, (B j i l ^ 2) ^ (r + 1) ≤ K ^ (2 * r) * ∑ i, ∑ l, B j i l ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun l _ => ?_
      rw [pow_succ]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← pow_mul, ← (even_two_mul r).pow_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (H.ent j i l) _
    calc _ ≤ u j ^ 2 * (K ^ (2 * r) * ∑ i, ∑ l, B j i l ^ 2) :=
          mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = u j * K ^ (2 * r) * (u j * ∑ i, ∑ l, B j i l ^ 2) := by ring
      _ ≤ u j * K ^ (2 * r) * (n j * K) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  have h2 : vav (u j) (fun S i => (pad S (B j) ^ (2 * (r + 1))) i i) =
      (u j * n j)⁻¹ * bern (u j) fun S => (pad S (B j) ^ (2 * r + 2)).trace := by
    rw [vav, Fintype.card_fin]
    congr 2; ext S; exact (trace_pad_pow S (B j) (2 * r + 1)).symm
  rw [h2, inv_mul_le_iff₀ (mul_pos hu hn)]
  refine h1.trans ?_
  calc _ ≤ C * (3 * (u j * n j * K ^ (2 * r + 1))) :=
        mul_le_mul_of_nonneg_left (by linarith) hC
    _ = _ := by ring

theorem diag_pow_le {ι : Type} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ} (hT : T.IsSymm)
    (a r : ℕ) (i : ι) : (T ^ a) i i ^ (2 * r) ≤ (T ^ (2 * (a * r))) i i := by
  obtain ⟨e⟩ := exists_eig hT
  have h1 : ∀ m, (T ^ m) i i = ∑ b, e.u b i ^ 2 * e.lam b ^ m := fun m => by
    rw [e.pow]; exact sum_congr rfl fun b _ => by ring
  rw [h1, h1]
  have h2 := Real.pow_arith_mean_le_arith_mean_pow_of_even univ (fun b => e.u b i ^ 2)
    (fun b => e.lam b ^ a) (fun b _ => sq_nonneg _) (by simpa [sq] using e.compl i i) (even_two_mul r)
  refine h2.trans_eq (sum_congr rfl fun b _ => ?_)
  rw [← pow_mul]; congr 2; ring

/-- All moments of the diagonal entries of the powers are bounded. -/
theorem IsRed.diag_bdd (H : IsRed n u B K s) (a : ℕ) :
    Bdd u (fun j S i => (pad S (B j) ^ a) i i) := fun r => by
  obtain ⟨C, hC⟩ := H.trace_bound (a * r)
  refine ⟨1 + C, fun j => ?_⟩
  have : Nonempty (Fin (n j)) := ⟨⟨0, H.par.size j⟩⟩
  have h1 := add_le_add (vav_const (ι := Fin (n j)) (H.par.pos j) 1).le (hC j)
  rw [← vav_add] at h1
  refine le_trans (vav_mono (H.par.pos j) (H.par.le_one j) fun S i _ => ?_) h1
  have h2 := diag_pow_le (pad_symm (H.symm j) S) a r i
  rw [mul_comm 2 r, pow_mul, ← sq_abs, abs_pow] at h2
  nlinarith [sq_nonneg (|(pad S (B j) ^ a) i i| ^ r - 1), sq_nonneg (|(pad S (B j) ^ a) i i| ^ r)]

theorem row_pow_eq {ι : Type} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ} (hT : T.IsSymm)
    (a : ℕ) (i : ι) : ∑ l, (T ^ a) i l ^ 2 = (T ^ (2 * a)) i i := by
  rw [← sq_diag (isSymm_pow hT a), ← pow_add, two_mul]

/-- The kernel of the squared entries of a power. -/
theorem IsRed.ker (H : IsRed n u B K s) (a : ℕ) :
    IsKer u (fun j S i l => (pad S (B j) ^ a) i l ^ 2) where
  nonneg _ _ _ _ := sq_nonneg _
  symm j S i l := by rw [(isSymm_pow (pad_symm (H.symm j) S) a).apply]
  row := (H.diag_bdd (2 * a)).mono H.par fun j S i _ => by
    rw [← row_pow_eq (pad_symm (H.symm j) S), abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _),
      abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => sq_nonneg _

theorem IsRed.kerK (H : IsRed n u B K s) (h : ℕ) : IsKer u (fun j S i l => KK (B j) h S i l) where
  nonneg j S i l := KK_nonneg _ _ _ _ _
  symm j S i l := KK_symm (H.symm j) h S i l
  row := by
    refine (Bdd.sum H.par (Icc 1 (h - 1)) fun a _ => (H.ker a).row).mono H.par fun j S i _ => ?_
    simp only [KK]; rw [sum_comm]

theorem IsRed.qq_bdd (H : IsRed n u B K s) (h : ℕ) : Bdd u (fun j S i => QQ (B j) h S i) := by
  unfold QQ
  exact (bdd_const H.par _).mul H.par (((bdd_const H.par _).mul H.par
    ((bdd_const H.par _).add H.par (Bdd.sum H.par _ fun a _ => (H.diag_bdd a).pow H.par 2))).pow H.par h)

end SemicircleCriterionSparseRandomPrincipalSubmatrices

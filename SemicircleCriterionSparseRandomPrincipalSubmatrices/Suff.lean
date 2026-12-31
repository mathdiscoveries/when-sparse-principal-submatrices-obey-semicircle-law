/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Close
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Frames

/-!
# The three conditions give the semicircle limit

Under (R), (E) and (F) the matrix `√q A` is close to a truncated matrix whose samples follow the semicircle
law, and the limit passes back to the original samples.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology MeasureTheory

variable {n k : ℕ → ℕ}

theorem rowE_shrunk {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    rowE (shrunk k A) i = frac k n * rowEnergy A i := by
  rw [rowE, rowEnergy, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [shrunk, Matrix.smul_apply, smul_eq_mul, mul_pow,
    Real.sq_sqrt (show 0 ≤ frac k n from div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]

theorem shrunk_symm {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsSymm) : (shrunk k A).IsSymm :=
  h.smul _

theorem shrunk_diag {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : ∀ i, A i i = 0) (i : Fin n) :
    shrunk k A i i = 0 := by simp [shrunk, h]

theorem scaled_eq {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    scaled k A = (frac k n)⁻¹ • shrunk k A := by
  have hq : 0 ≤ frac k n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [scaled, shrunk, smul_smul]
  congr 1
  rcases eq_or_lt_of_le hq with h | h
  · rw [← h]; simp
  · have := Real.sqrt_pos.2 h
    nth_rw 2 [← Real.sq_sqrt hq]
    field_simp

theorem cut_ent {q : ℝ} (hq : 0 < q) (ε a : ℝ) :
    cut (ε * q) (√q * a) ^ 2 = q * if ε * √q < |a| then a ^ 2 else 0 := by
  have h := Real.sqrt_pos.2 hq
  have h2 := Real.mul_self_sqrt hq.le
  have : ε * q < |√q * a| ↔ ε * √q < |a| := by
    rw [abs_mul, abs_of_pos h]
    nth_rw 1 [← h2]
    rw [← mul_assoc, mul_comm (ε * √q)]
    exact mul_lt_mul_iff_right₀ h
  rw [cut]
  simp only [this]
  split_ifs
  · rw [mul_pow, Real.sq_sqrt hq.le]
  · simp

theorem cut_spec {q : ℝ} (hq : 0 < q) (ε a : ℝ) :
    cut ε (√q * a) ^ 2 = q * if ε / √q < |a| then a ^ 2 else 0 := by
  have h := Real.sqrt_pos.2 hq
  have : ε < |√q * a| ↔ ε / √q < |a| := by
    rw [abs_mul, abs_of_pos h, div_lt_iff₀ h, mul_comm]
  rw [cut]
  simp only [this]
  split_ifs
  · rw [mul_pow, Real.sq_sqrt hq.le]
  · simp

theorem q_div {n k : ℕ → ℕ} (h : IsSampling n k) (j : ℕ) (x : ℝ) :
    frac (k j) (n j) * x / k j = x / n j := by
  have h1 : (0 : ℝ) < k j := by exact_mod_cast h.one_le j
  have h2 : (0 : ℝ) < n j := by exact_mod_cast h.n_pos j
  rw [frac]; field_simp

/-- The three conditions of the paper are the three conditions for `X = √q A`. -/
theorem conds_iff (h : IsSampling n k) {A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s : ℝ}
    (hA : ∀ j, (A j).IsSymm) : Conds n k (fun j => shrunk (k j) (A j)) s ↔
      RowCondition n A s ∧ EntryCondition n k A ∧ SpectralCondition n k A := by
  have hq := h.frac_pos
  have e1 : ∀ j, (∑ i, |rowE (shrunk (k j) (A j)) i / frac (k j) (n j) - s|) / n j =
      (∑ i, |rowEnergy (A j) i - s|) / n j := fun j => by
    simp only [rowE_shrunk, mul_div_cancel_left₀ _ (hq j).ne']
  have e2 : ∀ ε j, (∑ i, ∑ l, cut (ε * frac (k j) (n j)) (shrunk (k j) (A j) i l) ^ 2) / k j =
      (∑ i, ∑ l, if ε * √(frac (k j) (n j)) < |A j i l| then A j i l ^ 2 else 0) / n j := fun ε j => by
    simp only [shrunk, Matrix.smul_apply, smul_eq_mul, cut_ent (hq j), ← mul_sum]
    exact q_div h j _
  have e3 : ∀ ε j, spectralSum (shrunk (k j) (A j)) (fun x => cut ε x ^ 2) / k j =
      spectralSum (A j) (fun x => if ε / √(frac (k j) (n j)) < |x| then x ^ 2 else 0) / n j := fun ε j => by
    rw [shrunk, spectralSum_smul (hA j)]
    simp only [cut_spec (hq j)]
    rw [spectralSum_fmul]
    exact q_div h j _
  constructor
  · intro H
    exact ⟨H.row.congr e1, fun ε hε => (H.ent ε hε).congr (e2 ε), fun ε hε => (H.spec ε hε).congr (e3 ε)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun j => shrunk_symm (hA j), h1.congr fun j => (e1 j).symm,
      fun ε hε => (h2 ε hε).congr fun j => (e2 ε j).symm, fun ε hε => (h3 ε hε).congr fun j => (e3 ε j).symm⟩

/-! ## The truncated sequence -/

/-- An eigenbasis of each matrix of a sequence. -/
def eigSeq {X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} (hX : ∀ j, (X j).IsSymm) (j : ℕ) : Eig (X j) :=
  (exists_eig (hX j)).some

/-- The truncated matrices at the fixed level `t`. -/
def truncSeq (k : ℕ → ℕ) {X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} (hX : ∀ j, (X j).IsSymm) (t : ℝ)
    (j : ℕ) : Matrix (Fin (n j)) (Fin (n j)) ℝ := trunc (eigSeq hX j) t (frac (k j) (n j))

theorem frac_le_one {n k : ℕ → ℕ} (h : IsSampling n k) (j : ℕ) : frac (k j) (n j) ≤ 1 := by
  have h2 : (0 : ℝ) < n j := by exact_mod_cast h.n_pos j
  rw [frac, div_le_one h2]; exact_mod_cast h.le j

theorem Conds.trunc_close (h : IsSampling n k) {X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s : ℝ}
    (H : Conds n k X s) (hs : 0 < s) {t : ℝ} (ht : 0 < t) (hts : 2 * s ≤ t ^ 2) :
    Tendsto (fun j => dist2 (truncSeq k H.symm t j) (X j) / k j) atTop (𝓝 0) := by
  have hk : ∀ j, (0 : ℝ) < k j := fun j => by exact_mod_cast h.one_le j
  have hn : ∀ j, (0 : ℝ) < n j := fun j => by exact_mod_cast h.n_pos j
  have hq := h.frac_pos
  refine squeeze_zero (fun j => div_nonneg (dist2_nonneg _ _) (hk j).le) (fun j => ?_)
    (by simpa using ((H.row.const_mul 4).add ((H.spec t ht).const_mul 2)).add ((H.ent t ht).const_mul 2))
  rw [dist2_comm]
  have h1 := div_le_div_of_nonneg_right (trunc_dist (eigSeq H.symm j) (t := t)
    (q := frac (k j) (n j)) (H.symm j)) (hk j).le
  refine h1.trans ?_
  have h2 : (∑ i, if i ∈ keep (X j) t (frac (k j) (n j)) then 0 else rowE (X j) i) / k j ≤
      2 * ((∑ i, |rowE (X j) i / frac (k j) (n j) - s|) / n j) := by
    rw [mul_div_assoc', div_le_div_iff₀ (hk j) (hn j), mul_sum, sum_mul, sum_mul]
    refine sum_le_sum fun i _ => ?_
    split_ifs with hi
    · rw [zero_mul]; positivity
    · have h3 : 2 * s < rowE (X j) i / frac (k j) (n j) := by
        rw [lt_div_iff₀ (hq j)]
        have := not_le.1 fun h' => hi (mem_keep.2 h')
        exact (mul_le_mul_of_nonneg_right hts (hq j).le).trans_lt this
      have h4 : rowE (X j) i / frac (k j) (n j) ≤ 2 * |rowE (X j) i / frac (k j) (n j) - s| := by
        linarith [le_abs_self (rowE (X j) i / frac (k j) (n j) - s)]
      have h5 : rowE (X j) i * n j = rowE (X j) i / frac (k j) (n j) * k j := by
        have := (hq j).ne'
        rw [← h.frac_mul j]; field_simp
      rw [h5]
      exact mul_le_mul_of_nonneg_right h4 (hk j).le
  have h6 : (2 * (∑ i, if i ∈ keep (X j) t (frac (k j) (n j)) then 0 else rowE (X j) i) +
      2 * spectralSum (X j) (fun x => cut t x ^ 2) +
      2 * ∑ i, ∑ l, cut (t * frac (k j) (n j)) (X j i l) ^ 2) / k j =
      2 * ((∑ i, if i ∈ keep (X j) t (frac (k j) (n j)) then 0 else rowE (X j) i) / k j) +
      2 * (spectralSum (X j) (fun x => cut t x ^ 2) / k j) +
      2 * ((∑ i, ∑ l, cut (t * frac (k j) (n j)) (X j i l) ^ 2) / k j) := by ring
  rw [h6]; linarith

/-- A fourth power through a square and a squared tail. -/
theorem fourth_split {ε K x : ℝ} (hx : |x| ≤ K) : x ^ 4 ≤ ε ^ 2 * x ^ 2 + K ^ 2 * cut ε x ^ 2 := by
  rw [cut]
  have h1 := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at h1
  split_ifs with h
  · nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg x), mul_nonneg (sq_nonneg ε) (sq_nonneg x)]
  · have h2 := pow_le_pow_left₀ (abs_nonneg x) (not_lt.1 h) 2
    rw [sq_abs] at h2
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg x)]

theorem sum_sq_mul_self {ι : Type} [Fintype ι] [DecidableEq ι] {Z : Matrix ι ι ℝ} (hZ : Z.IsSymm) :
    ∑ i, ∑ l, (Z * Z) i l ^ 2 = spectralSum Z fun x => x ^ 4 := by
  obtain ⟨e⟩ := exists_eig hZ
  have h1 : Z * Z = e.fn fun x => x * x := by
    conv_lhs => rw [← e.fn_id]
    exact e.fn_mul _ _
  rw [← spectralSum_sq (mul_self_symm hZ), h1, e.spectralSum_fn]
  exact spectralSum_congr fun x => by ring

theorem Conds.isRedF (h : IsSampling n k) {Z : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s K : ℝ}
    (H : Conds n k Z s) (hs : 0 < s) (hK : 1 ≤ K) (hd : ∀ j i, Z j i i = 0) (hop : ∀ j, OpLe (Z j) K)
    (hent : ∀ j i l, |Z j i l| ≤ K * frac (k j) (n j)) (hrow : ∀ j i, rowE (Z j) i ≤ K * frac (k j) (n j)) :
    IsRedF n k (fun j => (frac (k j) (n j))⁻¹ • Z j) K s := by
  have hk : ∀ j, (0 : ℝ) < k j := fun j => by exact_mod_cast h.one_le j
  have hn : ∀ j, (0 : ℝ) < n j := fun j => by exact_mod_cast h.n_pos j
  have hq := h.frac_pos
  have hent' : ∀ j i l, |((frac (k j) (n j))⁻¹ • Z j) i l| ≤ K := fun j i l => by
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 (hq j)), inv_mul_le_iff₀ (hq j),
      mul_comm]; exact hent j i l
  have hrow' : ∀ j i, frac (k j) (n j) * ∑ l, ((frac (k j) (n j))⁻¹ • Z j) i l ^ 2 =
      rowE (Z j) i / frac (k j) (n j) := fun j i => by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
    rw [rowE]; have := (hq j).ne'; field_simp
  obtain ⟨C, hC0, hC⟩ := H.bdd h
  have hlim4 : ∀ (W : ℕ → ℝ) (R : ℝ → ℕ → ℝ), (∀ j, 0 ≤ W j) →
      (∀ ε : ℝ, 0 < ε → Tendsto (R ε) atTop (𝓝 0)) →
      (∀ ε : ℝ, 0 < ε → ∀ j, W j ≤ ε ^ 2 * C + K ^ 2 * R ε j) → Tendsto W atTop (𝓝 0) := by
    intro W R hW hR hWR
    refine tendsto_zero_of_le hW fun ε hε => ?_
    have hc : 0 < √(ε / (C + 1)) := Real.sqrt_pos.2 (by positivity)
    refine ⟨fun j => √(ε / (C + 1)) ^ 2 * C + K ^ 2 * R (√(ε / (C + 1))) j, √(ε / (C + 1)) ^ 2 * C + K ^ 2 * 0,
      ?_, ((hR _ hc).const_mul _).const_add _, Eventually.of_forall (hWR _ hc)⟩
    rw [Real.sq_sqrt (by positivity), mul_zero, add_zero, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨h, fun j => (H.symm j).smul _, fun j i => by simp [hd], hK, fun j => ?_, hent', fun j i => ?_, ?_,
    ?_, ?_⟩
  · rw [smul_smul, mul_inv_cancel₀ (hq j).ne', one_smul]; exact hop j
  · rw [hrow', div_le_iff₀ (hq j)]; exact hrow j i
  · refine squeeze_zero (fun j => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (hn j).le) (fun j => ?_)
      (by simpa using H.row.const_mul (K + s))
    rw [mul_div_assoc', mul_sum]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (hn j).le
    rw [hrow']
    set d := rowE (Z j) i / frac (k j) (n j)
    have h1 : 0 ≤ d := div_nonneg (rowE_nonneg _ _) (hq j).le
    have h2 : d ≤ K := by rw [div_le_iff₀ (hq j)]; exact hrow j i
    have h3 : |d - s| ≤ K + s := abs_le.2 ⟨by linarith, by linarith⟩
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  · refine hlim4 _ (fun ε j => (∑ i, ∑ l, cut (ε * frac (k j) (n j)) (Z j i l) ^ 2) / k j)
      (fun j => mul_nonneg (div_nonneg (hq j).le (hn j).le)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)) H.ent fun ε hε j => ?_
    set q := frac (k j) (n j) with hqdef
    have hq0 : 0 < q := hq j
    have h1 : ∀ i l, ((q⁻¹ • Z j) i l) ^ 4 ≤ q⁻¹ ^ 2 * (ε ^ 2 * Z j i l ^ 2 +
        K ^ 2 * cut (ε * q) (Z j i l) ^ 2) := by
      intro i l
      have h2 := fourth_split (ε := ε * q) (hent j i l)
      rw [Matrix.smul_apply, smul_eq_mul, mul_pow]
      calc q⁻¹ ^ 4 * Z j i l ^ 4 ≤ q⁻¹ ^ 4 * ((ε * q) ^ 2 * Z j i l ^ 2 +
            (K * q) ^ 2 * cut (ε * q) (Z j i l) ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by field_simp
    have h3 : q / n j * q⁻¹ ^ 2 = 1 / k j := by
      rw [← h.frac_mul j]; field_simp
      rw [← hqdef]; field_simp
    calc _ ≤ q / n j * ∑ i, ∑ l, q⁻¹ ^ 2 * (ε ^ 2 * Z j i l ^ 2 + K ^ 2 * cut (ε * q) (Z j i l) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun l _ => h1 i l)
            (div_nonneg hq0.le (hn j).le)
      _ = ε ^ 2 * ((∑ i, rowE (Z j) i) / k j) +
          K ^ 2 * ((∑ i, ∑ l, cut (ε * q) (Z j i l) ^ 2) / k j) := by
          simp only [← mul_sum, sum_add_distrib]
          rw [← mul_assoc, h3]; simp only [rowE]; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hC j) (sq_nonneg _)) le_rfl
  · refine hlim4 _ (fun ε j => spectralSum (Z j) (fun x => cut ε x ^ 2) / k j)
      (fun j => mul_nonneg (div_nonneg (hq j).le (hn j).le)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)) H.spec fun ε hε j => ?_
    set q := frac (k j) (n j) with hqdef
    have hq0 : 0 < q := hq j
    have h1 : ∑ i, ∑ l, (q * ((q⁻¹ • Z j) * (q⁻¹ • Z j)) i l) ^ 2 =
        q⁻¹ ^ 2 * spectralSum (Z j) fun x => x ^ 4 := by
      rw [← sum_sq_mul_self (H.symm j), mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [smul_mul_smul_comm, Matrix.smul_apply, smul_eq_mul]; field_simp
    have h3 : q / n j * q⁻¹ ^ 2 = 1 / k j := by
      rw [← h.frac_mul j]; field_simp
      rw [← hqdef]; field_simp
    have h4 : spectralSum (Z j) (fun x => x ^ 4) ≤ ε ^ 2 * ∑ i, rowE (Z j) i +
        K ^ 2 * spectralSum (Z j) (fun x => cut ε x ^ 2) := by
      obtain ⟨e⟩ := exists_eig (H.symm j)
      have h5 : ∑ i, rowE (Z j) i = spectralSum (Z j) fun x => x ^ 2 := (spectralSum_sq (H.symm j)).symm
      rw [h5, e.sum, e.sum, e.sum, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun a _ => fourth_split (e.abs_lam_le (hop j) a)
    rw [h1, ← mul_assoc, h3]
    calc _ ≤ 1 / (k j : ℝ) * (ε ^ 2 * ∑ i, rowE (Z j) i +
          K ^ 2 * spectralSum (Z j) (fun x => cut ε x ^ 2)) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = ε ^ 2 * ((∑ i, rowE (Z j) i) / k j) +
          K ^ 2 * (spectralSum (Z j) (fun x => cut ε x ^ 2) / k j) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hC j) (sq_nonneg _)) le_rfl

/-- The truncated matrices are reduced. -/
theorem Conds.trunc_isRedF (h : IsSampling n k) {X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s : ℝ}
    (H : Conds n k X s) (hd : ∀ j i, X j i i = 0) (hs : 0 < s) {t : ℝ} (ht : 1 ≤ t) (hts : 2 * s ≤ t ^ 2) :
    Conds n k (truncSeq k H.symm t) s ∧
      IsRedF n k (fun j => (frac (k j) (n j))⁻¹ • truncSeq k H.symm t j) (9 * t ^ 2) s := by
  have ht0 : 0 < t := by linarith
  have hq := h.frac_pos
  have hsymm : ∀ j, (truncSeq k H.symm t j).IsSymm := fun j => trunc_symm _ (H.symm j)
  have H' := H.close h hsymm (H.trunc_close h hs ht0 hts)
  have h9 : 3 * t ≤ 9 * t ^ 2 := by nlinarith
  refine ⟨H', H'.isRedF h hs (by nlinarith) (fun j => trunc_diag _ (hd j)) (fun j => ?_) (fun j i l => ?_)
    fun j i => ?_⟩
  · exact (opLe_trunc _ (H.symm j) ht0 (hq j) (frac_le_one h j)).mono h9
  · refine (trunc_ent_le _ ht0 (hq j).le i l).trans (mul_le_mul_of_nonneg_right (by linarith) (hq j).le)
  · refine (rowE_trunc_le _ ht0 i).trans ?_
    split_ifs with hi
    · nlinarith [mem_keep.1 hi]
    · have := (hq j).le; positivity

/-! ## The transfer of the weak limit -/

theorem dist2_submatrix {ι : Type} [Fintype ι] [DecidableEq ι] (B B' : Matrix ι ι ℝ) (S : Finset ι) :
    dist2 (B.submatrix (Subtype.val : S → ι) Subtype.val) (B'.submatrix (Subtype.val : S → ι) Subtype.val) =
      dist2 (pad S B) (pad S B') := by
  have h1 : dist2 (pad S B) (pad S B') = ∑ i ∈ S, ∑ l ∈ S, (B i l - B' i l) ^ 2 := by
    rw [dist2, ← sum_subset (subset_univ S) fun i _ hi => sum_eq_zero fun l _ => by
      rw [pad_left _ hi, pad_left _ hi, sub_self, zero_pow two_ne_zero]]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_subset (subset_univ S) fun l _ hl => by
      rw [pad_right _ hl, pad_right _ hl, sub_self, zero_pow two_ne_zero]]
    exact sum_congr rfl fun l hl => by rw [pad_of_mem _ hi hl, pad_of_mem _ hi hl]
  rw [h1, dist2]
  simp only [submatrix_apply]
  rw [sum_coe_sort S fun i => ∑ l : S, (B i l - B' i l) ^ 2]
  exact sum_congr rfl fun i _ => sum_coe_sort S fun l => (B i l - B' i l) ^ 2

theorem submatrix_symm {ι : Type} {B : Matrix ι ι ℝ} (hB : B.IsSymm) (S : Finset ι) :
    (B.submatrix (Subtype.val : S → ι) Subtype.val).IsSymm := by
  ext a b; exact hB.apply _ _

theorem dist2_zero {ι : Type} [Fintype ι] (B : Matrix ι ι ℝ) : dist2 B 0 = ∑ i, rowE B i := by
  simp [dist2, rowE]

theorem dist2_smul {ι : Type} [Fintype ι] (c : ℝ) (B B' : Matrix ι ι ℝ) :
    dist2 (c • B) (c • B') = c ^ 2 * dist2 B B' := by
  simp only [dist2, Matrix.smul_apply, smul_eq_mul, ← mul_sub, mul_pow, ← mul_sum]

/-- The spectral averages of samples of close matrices are close in mean. -/
theorem fun_transfer (h : IsSampling n k) {X Z : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ}
    (hX : ∀ j, (X j).IsSymm) (hZ : ∀ j, (Z j).IsSymm) (hdX : ∀ j i, X j i i = 0) (hdZ : ∀ j i, Z j i i = 0)
    (hd : Tendsto (fun j => dist2 (X j) (Z j) / k j) atTop (𝓝 0)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ j, (∑ i, rowE (Z j) i) / k j ≤ C) {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) :
    Tendsto (fun j => sampleMean (k j) fun S =>
      |spectralSum (((frac (k j) (n j))⁻¹ • X j).submatrix (Subtype.val : S → Fin (n j)) Subtype.val) f / k j -
        spectralSum (((frac (k j) (n j))⁻¹ • Z j).submatrix (Subtype.val : S → Fin (n j)) Subtype.val) f /
          k j|) atTop (𝓝 0) := by
  have hk : ∀ j, (0 : ℝ) < k j := fun j => by exact_mod_cast h.one_le j
  have hq := h.frac_pos
  refine tendsto_zero_of_le (fun j => sampleMean_nonneg fun S _ => abs_nonneg _) fun ε hε => ?_
  obtain ⟨c, hc0, hc⟩ := bdd_cont_diff hf hM (show 0 < ε / 2 by linarith)
    (show 0 < ε / (2 * (C + 1)) by positivity)
  refine ⟨fun j => ε / 2 + c * (dist2 (X j) (Z j) / k j) + ε / (2 * (C + 1)) * C,
    ε / 2 + c * 0 + ε / (2 * (C + 1)) * C, ?_, ((hd.const_mul c).const_add _).add_const _,
    Eventually.of_forall fun j => ?_⟩
  · have : ε / (2 * (C + 1)) * C ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  set q := frac (k j) (n j) with hqd
  have hq0 : 0 < q := hq j
  have e1 : ∀ S : Finset (Fin (n j)), #S = k j →
      |spectralSum ((q⁻¹ • X j).submatrix (Subtype.val : S → Fin (n j)) Subtype.val) f / k j -
        spectralSum ((q⁻¹ • Z j).submatrix (Subtype.val : S → Fin (n j)) Subtype.val) f / k j| ≤
      ε / 2 + c / k j * dist2 (pad S (q⁻¹ • X j)) (pad S (q⁻¹ • Z j)) +
        ε / (2 * (C + 1)) / k j * dist2 (pad S (q⁻¹ • Z j)) (pad S 0) := by
    intro S hS
    have h1 := spec_diff (submatrix_symm ((hX j).smul q⁻¹) S) (submatrix_symm ((hZ j).smul q⁻¹) S) hc
    rw [← dist2_zero, show (0 : Matrix S S ℝ) = (0 : Matrix (Fin (n j)) (Fin (n j)) ℝ).submatrix
      (Subtype.val : S → Fin (n j)) Subtype.val from rfl, dist2_submatrix, dist2_submatrix, Fintype.card_coe,
      hS] at h1
    rw [← sub_div, abs_div, abs_of_pos (hk j), div_le_iff₀ (hk j)]
    refine h1.trans (le_of_eq ?_)
    have := (hk j).ne'
    field_simp
  refine (sampleMean_mono e1).trans ?_
  rw [sampleMean_add, sampleMean_add, sampleMean_const (h.le j), sampleMean_mul_left, sampleMean_mul_left]
  have d1 := sample_dist (h.le j) (h.n_pos j) (q⁻¹ • X j) (q⁻¹ • Z j) (fun i => by simp [hdX])
    fun i => by simp [hdZ]
  have d2 := sample_dist (h.le j) (h.n_pos j) (q⁻¹ • Z j) 0 (fun i => by simp [hdZ]) fun i => rfl
  rw [dist2_smul, ← hqd] at d1
  rw [show (0 : Matrix (Fin (n j)) (Fin (n j)) ℝ) = q⁻¹ • 0 by simp, dist2_smul, dist2_zero, ← hqd] at d2
  have hqq : ∀ x : ℝ, q ^ 2 * (q⁻¹ ^ 2 * x) = x := fun x => by field_simp
  rw [hqq] at d1 d2
  rw [smul_zero] at d2
  have hc' : 0 ≤ c / k j := div_nonneg hc0 (hk j).le
  have hη : 0 ≤ ε / (2 * (C + 1)) / k j := div_nonneg (by positivity) (hk j).le
  have d3 := mul_le_mul_of_nonneg_left d1 hc'
  have d4 := mul_le_mul_of_nonneg_left d2 hη
  have d5 := mul_le_mul_of_nonneg_left (hC j) (by positivity : 0 ≤ ε / (2 * (C + 1)))
  have d6 : c / k j * dist2 (X j) (Z j) = c * (dist2 (X j) (Z j) / k j) := by ring
  have d7 : ε / (2 * (C + 1)) / k j * ∑ i, rowE (Z j) i =
    ε / (2 * (C + 1)) * ((∑ i, rowE (Z j) i) / k j) := by ring
  linarith

theorem integral_empirical' {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n))
    (f : ℝ → ℝ) : ∫ x, f x ∂empirical k A S =
      spectralSum (((frac k n)⁻¹ • shrunk k A).submatrix (Subtype.val : S → Fin n) Subtype.val) f / k := by
  rw [integral_empirical, sampleMatrix, scaled_eq]

/-- **The semicircle limit, in mean.** -/
theorem Conds.mean_lim (h : IsSampling n k) {A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s : ℝ}
    (hs : 0 < s) (hd : ∀ j i, A j i i = 0) (H : Conds n k (fun j => shrunk (k j) (A j)) s)
    {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    Tendsto (fun j => sampleMean (k j) fun S =>
      |∫ x, f x ∂empirical (k j) (A j) S - ∫ x, f x ∂semicircle s|) atTop (𝓝 0) := by
  set t : ℝ := 1 + 2 * s with htd
  have ht : 1 ≤ t := by linarith
  have hts : 2 * s ≤ t ^ 2 := by nlinarith
  have hd' : ∀ j i, shrunk (k j) (A j) i i = 0 := fun j => shrunk_diag (hd j)
  obtain ⟨H1, H2⟩ := H.trunc_isRedF h hd' hs ht hts
  obtain ⟨C, hC0, hC⟩ := H1.bdd h
  have L1 := fun_transfer h H.symm H1.symm hd' (fun j => trunc_diag _ (hd' j))
    ((H.trunc_close h hs (by linarith) hts).congr fun j => by rw [dist2_comm]) hC0 hC hf hM
  have L2 := H2.fun_lim hs hf (A := M) (D := 0) fun x => (hM x).trans (by
    have := (abs_nonneg _).trans (hM 0); simp; linarith)
  refine squeeze_zero (fun j => sampleMean_nonneg fun S _ => abs_nonneg _) (fun j => ?_)
    (by simpa using L1.add L2)
  rw [← sampleMean_add]
  refine sampleMean_mono fun S _ => ?_
  rw [integral_empirical']
  exact abs_sub_le _ _ _

theorem markov {n k : ℕ} (W : Finset (Fin n) → ℝ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    sampleProb k {S | ε < |W S - c|} ≤ ε⁻¹ * sampleMean k fun S => |W S - c| := by
  rw [sampleProb, ← sampleMean_mul_left]
  refine sampleMean_mono fun S _ => ?_
  by_cases hS : ε < |W S - c|
  · rw [Set.indicator_of_mem (by exact hS), Pi.one_apply, ← div_eq_inv_mul, le_div_iff₀ hε]; linarith
  · rw [Set.indicator_of_notMem (by exact hS)]; positivity

theorem sampleProb_nonneg {n k : ℕ} (B : Set (Finset (Fin n))) : 0 ≤ sampleProb k B :=
  sampleMean_nonneg fun S _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem convergesInProb_of_mean {W : ∀ j, Finset (Fin (n j)) → ℝ} {c : ℝ}
    (H : Tendsto (fun j => sampleMean (k j) fun S => |W j S - c|) atTop (𝓝 0)) : ConvergesInProb k W c :=
  fun ε hε => squeeze_zero (fun _ => sampleProb_nonneg _) (fun j => markov (W j) c hε)
    (by simpa using H.const_mul ε⁻¹)

/-- **Sufficiency.** -/
theorem weakLimit_of_conds (h : IsSampling n k) {A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s : ℝ}
    (hA : IsArray n A s) (H : Conds n k (fun j => shrunk (k j) (A j)) s) : WeakLimit n k A s := fun f =>
  convergesInProb_of_mean (H.mean_lim h hA.pos hA.diag f.continuous fun x => f.norm_coe_le_norm x)

end SemicircleCriterionSparseRandomPrincipalSubmatrices

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Fourth
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Inverse
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Master

/-!
# The semicircle limit gives the three conditions

The eigenvalues of each sample are clipped and the clipped samples are averaged back to a matrix `Z` with
bounded entries, rows and operator norm. The mean fourth power of the samples of `Z` tends to the fourth
moment of the semicircle law, and the exact formula for this mean forces the three conditions.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology MeasureTheory

variable {n k : ℕ → ℕ}

/-- The values of a function clipped to `[-K, K]`. -/
def clip (K x : ℝ) : ℝ := max (-K) (min K x)

theorem clip_zero {K : ℝ} (hK : 0 ≤ K) : clip K 0 = 0 := by
  rw [clip, min_eq_right hK, max_eq_right (by linarith)]

theorem abs_clip_le {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : |clip K x| ≤ K :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clip_sq {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : (x - clip K x) ^ 2 ≤ x ^ 2 - min (x ^ 2) (K ^ 2) := by
  rw [clip]
  rcases le_total K x with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), min_eq_right (pow_le_pow_left₀ hK h 2)]; nlinarith
  · rw [min_eq_right h]
    rcases le_total (-K) x with h' | h'
    · rw [max_eq_right h', min_eq_left (sq_le_sq' h' h)]; simp
    · rw [max_eq_left h', min_eq_right (by nlinarith)]; nlinarith

/-- Convergence in probability of a uniformly bounded sequence is convergence in mean. -/
theorem mean_of_prob (h : IsSampling n k) {W : ∀ j, Finset (Fin (n j)) → ℝ} {c M : ℝ}
    (hM : ∀ j S, |W j S - c| ≤ M) (H : ConvergesInProb k W c) :
    Tendsto (fun j => sampleMean (k j) fun S => |W j S - c|) atTop (𝓝 0) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ∅)
  refine tendsto_zero_of_le (fun j => sampleMean_nonneg fun S _ => abs_nonneg _) fun ε hε => ?_
  refine ⟨fun j => ε + M * sampleProb (k j) {S | ε < |W j S - c|}, ε + M * 0, by simp,
    ((H ε hε).const_mul M).const_add ε, Eventually.of_forall fun j => ?_⟩
  simp only [sampleProb]
  rw [← sampleMean_mul_left, ← sampleMean_const (n := n j) (h.le j) ε, ← sampleMean_add]
  refine sampleMean_mono fun S _ => ?_
  rw [sampleMean_const (h.le j)]
  by_cases hS : ε < |W j S - c|
  · rw [Set.indicator_of_mem (by exact hS), Pi.one_apply]; linarith [hM j S]
  · rw [Set.indicator_of_notMem (by exact hS)]; linarith [not_lt.1 hS]

theorem weakLimit_mean (h : IsSampling n k) {A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s : ℝ}
    (hA : IsArray n A s) (H : WeakLimit n k A s) {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) : Tendsto (fun j => sampleMean (k j) fun S =>
      |∫ x, f x ∂empirical (k j) (A j) S - ∫ x, f x ∂semicircle s|) atTop (𝓝 0) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h2 : ∀ j, ∀ S : Finset (Fin (n j)), #S = k j → |∫ x, f x ∂empirical (k j) (A j) S| ≤ M := by
    intro j S hS
    have hk : (0 : ℝ) < k j := by exact_mod_cast h.one_le j
    have hs := submatrix_symm (((shrunk_symm (k := k j) (hA.symm j))).smul (frac (k j) (n j))⁻¹) S
    rw [integral_empirical', abs_div, abs_of_pos hk, div_le_iff₀ hk]
    obtain ⟨e⟩ := exists_eig hs
    rw [e.sum]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => hM _).trans (le_of_eq ?_))
    rw [sum_const, card_univ, Fintype.card_coe, hS, nsmul_eq_mul, mul_comm]
  have h3 : |∫ x, f x ∂semicircle s| ≤ M := by
    have := semi_abs_sub hA.pos hf continuous_const (g := fun _ => 0) (ε := M) fun x _ => by
      simpa using hM x
    simpa using this
  let g : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f hf M hM
  have h4 : ConvergesInProb k (fun j S => if #S = k j then ∫ x, f x ∂empirical (k j) (A j) S else 0)
      (∫ x, f x ∂semicircle s) := by
    intro ε hε
    refine (H g ε hε).congr fun j => ?_
    refine sampleMean_congr fun S hS => ?_
    simp only [Set.indicator, Set.mem_ofPred_eq, hS, ite_true]
    rfl
  refine (mean_of_prob h (M := M + M) (fun j S => ?_) h4).congr fun j => ?_
  · refine (abs_sub _ _).trans (add_le_add ?_ h3)
    split_ifs with hS
    · exact h2 j S hS
    · simpa using hM0
  · exact sampleMean_congr fun S hS => by simp only [hS, ite_true]

/-! ## The energy -/

theorem energy_lim (h : IsSampling n k) {A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s : ℝ}
    (hA : IsArray n A s) :
    Tendsto (fun j => (∑ i, rowE (shrunk (k j) (A j)) i) / k j) atTop (𝓝 s) := by
  refine hA.trace.congr fun j => ?_
  simp only [rowE_shrunk, ← mul_sum]
  rw [q_div h, Matrix.trace]
  congr 1
  exact sum_congr rfl fun i _ => by rw [diag_apply, sq_diag (hA.symm j)]; rfl

/-- The sum of the squared entries of a sample. -/
theorem mean_sq_sample {n k : ℕ} (hk : k ≤ n) {B : Matrix (Fin n) (Fin n) ℝ} (hd : ∀ i, B i i = 0) :
    sampleMean k (fun S => ∑ i, rowE (pad S B) i) = incP k n 2 * ∑ i, rowE B i := by
  rw [show ∑ i, rowE B i = ∑ i, ∑ l, B i l ^ 2 from rfl,
    ← sampleMean_sum_pair hk _ fun i => by rw [hd, zero_pow two_ne_zero]]
  congr 1; ext S
  refine (sum_subset (subset_univ S) fun i _ hi => sum_eq_zero fun l _ => by
    rw [pad_left _ hi, zero_pow two_ne_zero]).symm.trans (sum_congr rfl fun i hi => ?_)
  refine (sum_subset (subset_univ S) fun l _ hl => by
    rw [pad_right _ hl, zero_pow two_ne_zero]).symm.trans ?_
  exact sum_congr rfl fun l hl => by rw [pad_of_mem _ hi hl]

theorem rowE_smul {ι : Type} [Fintype ι] (c : ℝ) (B : Matrix ι ι ℝ) (i : ι) :
    rowE (c • B) i = c ^ 2 * rowE B i := by
  simp only [rowE, Matrix.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]

/-- The clipped samples. -/
def clipS (k : ℕ → ℕ) {A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} (hA : ∀ j, (A j).IsSymm) (K : ℝ)
    (j : ℕ) : Finset (Fin (n j)) → Matrix (Fin (n j)) (Fin (n j)) ℝ :=
  fnSample ((shrunk_symm (k := k j) (hA j)).smul (frac (k j) (n j))⁻¹) (clip K)

/-- The clipped samples averaged back, and `0` in the finitely many cases `k < 2`. -/
def backSeq (k : ℕ → ℕ) {A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} (hA : ∀ j, (A j).IsSymm) (K : ℝ)
    (j : ℕ) : Matrix (Fin (n j)) (Fin (n j)) ℝ := if 2 ≤ k j then lift (k j) (clipS k hA K j) else 0

/-- The part of the samples outside `[-K, K]` vanishes in mean square. -/
theorem clip_mean_lim (h : IsSampling n k) {A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s : ℝ}
    (hA : IsArray n A s) (H : WeakLimit n k A s) {K : ℝ} (hK : 2 * √s ≤ K) :
    Tendsto (fun j => sampleMean (k j) (fun S => spectralSum (pad S ((frac (k j) (n j))⁻¹ • shrunk (k j) (A j)))
      fun x => x ^ 2 - min (x ^ 2) (K ^ 2)) / k j) atTop (𝓝 0) := by
  have hs' := Real.sqrt_nonneg s
  have hK0 : 0 ≤ K := by linarith
  have hk : ∀ j, (0 : ℝ) < k j := fun j => by exact_mod_cast h.one_le j
  have hq := h.frac_pos
  have L1 := weakLimit_mean h hA H (f := fun x => min (x ^ 2) (K ^ 2)) (by fun_prop) (M := K ^ 2) fun x => by
    rw [abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]; exact min_le_right _ _
  have e1 : ∫ x, min (x ^ 2) (K ^ 2) ∂semicircle s = s := by
    have h2 : smom s 2 = s := by simpa using smom_even hA.pos 1
    refine Eq.trans (?_ : _ = ∫ x, x ^ 2 ∂semicircle s) h2
    refine le_antisymm (semi_mono hA.pos (by fun_prop) (by fun_prop) fun x _ => min_le_left _ _)
      (semi_mono hA.pos (by fun_prop) (by fun_prop) fun x hx => le_min le_rfl ?_)
    have := pow_le_pow_left₀ (abs_nonneg x) (hx.trans hK) 2
    rwa [sq_abs] at this
  rw [e1] at L1
  have L2 : Tendsto (fun j => sampleMean (k j) fun S => ∫ x, min (x ^ 2) (K ^ 2) ∂empirical (k j) (A j) S)
      atTop (𝓝 s) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) L1
    have : (sampleMean (k j) fun S => ∫ x, min (x ^ 2) (K ^ 2) ∂empirical (k j) (A j) S) - s =
        sampleMean (k j) fun S => (∫ x, min (x ^ 2) (K ^ 2) ∂empirical (k j) (A j) S - s) := by
      rw [sampleMean_sub, sampleMean_const (h.le j)]
    rw [this]; exact abs_sampleMean_le _ _
  have L3 : Tendsto (fun j => sampleMean (k j) (fun S =>
      ∑ i, rowE (pad S ((frac (k j) (n j))⁻¹ • shrunk (k j) (A j))) i) / k j) atTop (𝓝 s) := by
    have := (incP_ratio h 2).mul (energy_lim h hA)
    rw [one_mul] at this
    refine this.congr fun j => ?_
    rw [mean_sq_sample (h.le j) fun i => by simp [shrunk_diag (hA.diag j)]]
    simp only [rowE_smul, ← mul_sum]
    have := (hq j).ne'
    field_simp
  have := L3.sub L2
  rw [sub_self] at this
  refine this.congr fun j => ?_
  rw [← sampleMean_div, ← sampleMean_div, ← sampleMean_sub]
  refine sampleMean_congr fun S _ => ?_
  have hB : ((frac (k j) (n j))⁻¹ • shrunk (k j) (A j)).IsSymm := (shrunk_symm (hA.symm j)).smul _
  have h2 : ∑ i, rowE (pad S ((frac (k j) (n j))⁻¹ • shrunk (k j) (A j))) i =
      spectralSum (pad S ((frac (k j) (n j))⁻¹ • shrunk (k j) (A j))) fun x => x ^ 2 :=
    (spectralSum_sq (pad_symm hB S)).symm
  rw [integral_empirical', spectralSum_submatrix hB S (by simp [sq_nonneg]), h2, ← sub_div,
    spectralSum_fsub]

/-- The clipped samples are close to the samples, and so the averaged matrix is close to `√q A`. -/
theorem back_close (h : IsSampling n k) {A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s : ℝ}
    (hA : IsArray n A s) (H : WeakLimit n k A s) {K : ℝ} (hK : 2 * √s ≤ K) :
    Tendsto (fun j => dist2 (shrunk (k j) (A j)) (backSeq k hA.symm K j) / k j) atTop (𝓝 0) := by
  have hK0 : 0 ≤ K := by linarith [Real.sqrt_nonneg s]
  have hk : ∀ j, (0 : ℝ) < k j := fun j => by exact_mod_cast h.one_le j
  refine squeeze_zero' (Eventually.of_forall fun j => div_nonneg (dist2_nonneg _ _) (hk j).le) ?_
    (by simpa using (clip_mean_lim h hA H hK).const_mul 2)
  filter_upwards [h.size.eventually_ge_atTop 2] with j hj
  rw [mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (hk j).le
  set B := (frac (k j) (n j))⁻¹ • shrunk (k j) (A j) with hBd
  have hB : B.IsSymm := (shrunk_symm (hA.symm j)).smul _
  have h1 : dist2 (shrunk (k j) (A j)) (backSeq k hA.symm K j) =
      ∑ i, rowE (lift (k j) fun S => fnSample hB (fun x => x - clip K x) S) i := by
    have e1 : (fun S => fnSample hB (fun x => x - clip K x) S) = fun S => pad S B - fnSample hB (clip K) S := by
      ext1 S; rw [fnSample_sub]
    have e2 : (lift (k j) fun S => pad S B) = shrunk (k j) (A j) :=
      lift_pad hj (h.le j) (shrunk_diag (hA.diag j))
    rw [e1, lift_sub, e2, backSeq, ite_eq_left hj]
    rfl
  rw [h1]
  have h2 := sum_rowE_lift_le hj (h.le j) (fnSample_mat hB (f := fun x => x - clip K x)
    (by simp [clip_zero hK0]))
  refine h2.trans (mul_le_mul (rho_le hj (h.le j)) (sampleMean_mono fun S _ => ?_)
    (sampleMean_nonneg fun S _ => sum_nonneg fun i _ => rowE_nonneg _ _) (by norm_num))
  have h3 : ∑ i, rowE (fnSample hB (fun x => x - clip K x) S) i =
      spectralSum (fnSample hB (fun x => x - clip K x) S) fun x => x ^ 2 :=
    (spectralSum_sq ((padEig hB S).fn_symm _)).symm
  rw [h3, fnSample_spec]
  exact spectralSum_mono (pad_symm hB S) fun x => clip_sq hK0 x

/-- The bounds for the averaged matrix. -/
theorem back_bounds (h : IsSampling n k) {A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ}
    (hA : ∀ j, (A j).IsSymm) {K : ℝ} (hK : 1 ≤ K) (j : ℕ) :
    (backSeq k hA K j).IsSymm ∧ (∀ i, backSeq k hA K j i i = 0) ∧ OpLe (backSeq k hA K j) (4 * K ^ 2) ∧
      (∀ i l, |backSeq k hA K j i l| ≤ 4 * K ^ 2 * frac (k j) (n j)) ∧
      ∀ i, rowE (backSeq k hA K j) i ≤ 4 * K ^ 2 * frac (k j) (n j) := by
  have hK0 : 0 ≤ K := by linarith
  have hq := h.frac_pos j
  rw [backSeq]
  split_ifs with hj
  · have hB := (shrunk_symm (k := k j) (hA j)).smul (frac (k j) (n j))⁻¹
    have hW := fnSample_mat hB (clip_zero hK0)
    have hop := fnSample_op hB (abs_clip_le hK0)
    refine ⟨lift_symm hW, lift_diag _ _, (opLe_lift hj (h.le j) hW hK0 hop).mono (by nlinarith),
      fun i l => ?_, fun i => ?_⟩
    · refine (abs_lift_le hj (h.le j) hW (fun S => abs_ent_le_op (hW.symm S) hK0 (hop S)) i l).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) hq.le)
    · exact (rowE_lift_le_op hj (h.le j) hW hop i).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) hq.le)
  · refine ⟨by ext; simp, fun i => rfl, fun x => ?_, fun i l => ?_, fun i => ?_⟩
    · have : quad (0 : Matrix (Fin (n j)) (Fin (n j)) ℝ) x = 0 := by simp [quad]
      rw [this, abs_zero]
      exact mul_nonneg (by positivity) (sum_nonneg fun i _ => mul_self_nonneg _)
    · rw [Matrix.zero_apply, abs_zero]; positivity
    · simp only [rowE, Matrix.zero_apply]; simp; positivity

/-! ## The fourth moment -/

/-- The mean trace of an even power of a sample of `q⁻¹ Z` is at most a constant times the total row energy of `Z`, for a
symmetric matrix `Z` with zero diagonal, operator bound `K`, and entries and row energies at most `K q`. -/
theorem power_mean_bound (r : ℕ) (K : ℝ) (hK : 1 ≤ K) : ∃ C, 0 ≤ C ∧ ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
    ∀ Z : Matrix (Fin n) (Fin n) ℝ, Z.IsSymm → (∀ i, Z i i = 0) → OpLe Z K →
      (∀ i l, |Z i l| ≤ K * frac k n) → (∀ i, rowE Z i ≤ K * frac k n) →
      sampleMean k (fun S => (pad S ((frac k n)⁻¹ • Z) ^ (2 * r + 2)).trace) ≤ C * ∑ i, rowE Z i := by
  obtain ⟨C, hC0, hC⟩ := master_fixed r
  refine ⟨C * (3 * K ^ (2 * r)), by positivity, fun n k hk hkn Z hZ hd hop hent hrow => ?_⟩
  have hq := frac_pos' hk hkn
  have hB := hZ.smul (frac k n)⁻¹
  have hE : 0 ≤ ∑ i, rowE Z i := sum_nonneg fun i _ => rowE_nonneg _ _
  have h1 := hC n k (by omega) hkn _ hB fun i => by simp [hd]
  refine h1.trans ?_
  have e1 : frac k n • (frac k n)⁻¹ • Z = Z := by rw [smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
  have t1 : ((frac k n • (frac k n)⁻¹ • Z) ^ (2 * r + 2)).trace ≤ K ^ (2 * r) * ∑ i, rowE Z i := by
    obtain ⟨e⟩ := exists_eig hZ
    have e2 : ∑ i, rowE Z i = spectralSum Z fun x => x ^ 2 := (spectralSum_sq hZ).symm
    rw [e1, ← spectralSum_pow hZ, e2, e.sum, e.sum, mul_sum]
    refine sum_le_sum fun a _ => ?_
    have h3 := pow_le_pow_left₀ (abs_nonneg _) (e.abs_lam_le hop a) (2 * r)
    rw [pow_add, (by exact ⟨r, by ring⟩ : Even (2 * r)).pow_abs] at *
    exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  have t2 : frac k n * ∑ i, (frac k n * ∑ l, ((frac k n)⁻¹ • Z) i l ^ 2) ^ (r + 1) ≤
      K ^ (2 * r) * ∑ i, rowE Z i := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have e2 : frac k n * ∑ l, ((frac k n)⁻¹ • Z) i l ^ 2 = rowE Z i / frac k n := by
      have := rowE_smul (frac k n)⁻¹ Z i
      rw [rowE] at this
      rw [this]; have := hq.ne'; field_simp
    have h2 : rowE Z i / frac k n ≤ K := by rw [div_le_iff₀ hq]; exact hrow i
    have h3 : 0 ≤ rowE Z i / frac k n := div_nonneg (rowE_nonneg _ _) hq.le
    have h4 : (rowE Z i / frac k n) ^ r ≤ K ^ (2 * r) :=
      (pow_le_pow_left₀ h3 h2 r).trans (pow_le_pow_right₀ hK (by omega))
    rw [e2, pow_succ]
    calc _ = (rowE Z i / frac k n) ^ r * rowE Z i := by have := hq.ne'; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (rowE_nonneg _ _)
  have t3 : frac k n ^ 2 * ∑ i, ∑ l, (((frac k n)⁻¹ • Z) i l ^ 2) ^ (r + 1) ≤
      K ^ (2 * r) * ∑ i, rowE Z i := by
    simp only [rowE, mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
    have h2 : |((frac k n)⁻¹ • Z) i l| ≤ K := by
      rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hq), inv_mul_le_iff₀ hq, mul_comm]
      exact hent i l
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 (2 * r)
    rw [(by exact ⟨r, by ring⟩ : Even (2 * r)).pow_abs] at h3
    have e2 : frac k n ^ 2 * ((frac k n)⁻¹ • Z) i l ^ 2 = Z i l ^ 2 := by
      rw [Matrix.smul_apply, smul_eq_mul]; have := hq.ne'; field_simp
    rw [pow_succ, ← pow_mul]
    calc _ = ((frac k n)⁻¹ • Z) i l ^ (2 * r) * (frac k n ^ 2 * ((frac k n)⁻¹ • Z) i l ^ 2) := by ring
      _ ≤ _ := by rw [e2]; exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  have h5 := add_le_add (add_le_add t1 t2) t3
  refine (mul_le_mul_of_nonneg_left h5 hC0).trans (le_of_eq ?_)
  ring

/-- The mean fourth power of the samples of a bounded matrix with the semicircle limit. -/
theorem mean_four_lim (h : IsSampling n k) {Z : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s K C : ℝ}
    (hs : 0 < s) (hK : 1 ≤ K) (hZ : ∀ j, (Z j).IsSymm) (hd : ∀ j i, Z j i i = 0) (hop : ∀ j, OpLe (Z j) K)
    (hent : ∀ j i l, |Z j i l| ≤ K * frac (k j) (n j)) (hrow : ∀ j i, rowE (Z j) i ≤ K * frac (k j) (n j))
    (hC0 : 0 ≤ C) (hC : ∀ j, (∑ i, rowE (Z j) i) / k j ≤ C)
    (hW : ∀ (f : ℝ → ℝ) (M : ℝ), Continuous f → (∀ x, |f x| ≤ M) →
      Tendsto (fun j => sampleMean (k j) fun S =>
        |spectralSum (((frac (k j) (n j))⁻¹ • Z j).submatrix (Subtype.val : S → Fin (n j)) Subtype.val) f /
          k j - ∫ x, f x ∂semicircle s|) atTop (𝓝 0)) :
    Tendsto (fun j => sampleMean (k j) (fun S => (pad S ((frac (k j) (n j))⁻¹ • Z j) ^ 4).trace) / k j)
      atTop (𝓝 (2 * s ^ 2)) := by
  have hk : ∀ j, (0 : ℝ) < k j := fun j => by exact_mod_cast h.one_le j
  obtain ⟨C6, hC6, H6⟩ := power_mean_bound 2 K hK
  have hB : ∀ j, ((frac (k j) (n j))⁻¹ • Z j).IsSymm := fun j => (hZ j).smul _
  have hs' := Real.sqrt_nonneg s
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_zero_of_le (fun j => norm_nonneg _) fun ε hε => ?_
  set R : ℝ := 1 + 2 * √s + C6 * C / ε with hR
  have hR0 : 0 ≤ C6 * C / ε := by positivity
  have hR1 : 1 ≤ R := by linarith
  have hR2 : C6 * C / R ^ 2 ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have : C6 * C ≤ ε * R := by
      have : C6 * C / ε ≤ R := by linarith
      rw [div_le_iff₀ hε] at this; linarith
    have h1 : R ≤ R ^ 2 := by nlinarith
    exact this.trans (mul_le_mul_of_nonneg_left h1 hε.le)
  have hm : ∫ x, min (x ^ 4) (R ^ 4) ∂semicircle s = 2 * s ^ 2 := by
    have h2 : smom s 4 = 2 * s ^ 2 := by
      have := smom_even hs 2
      rw [this, show catalan 2 = 2 by simp [catalan_succ, Fin.sum_univ_succ]]; push_cast; ring
    rw [← h2]
    refine le_antisymm (semi_mono hs (by fun_prop) (by fun_prop) fun x _ => min_le_left _ _)
      (semi_mono hs (by fun_prop) (by fun_prop) fun x hx => le_min le_rfl ?_)
    have := pow_le_pow_left₀ (abs_nonneg x) (hx.trans (by linarith : 2 * √s ≤ R)) 4
    rwa [(by decide : Even 4).pow_abs] at this
  have hf := hW (fun x => min (x ^ 4) (R ^ 4)) (R ^ 4) (by fun_prop) fun x => by
    rw [abs_of_nonneg (le_min (by positivity) (by positivity))]; exact min_le_right _ _
  rw [hm] at hf
  refine ⟨_, _, ?_, hf.add_const (C6 * C / R ^ 2), Eventually.of_forall fun j => ?_⟩
  · simpa using hR2
  have h6 : sampleMean (k j) (fun S => (pad S ((frac (k j) (n j))⁻¹ • Z j) ^ 6).trace / (k j * R ^ 2)) ≤
      C6 * C / R ^ 2 := by
    have h7 := H6 (n j) (k j) (h.one_le j) (h.le j) (Z j) (hZ j) (hd j) (hop j) (hent j) (hrow j)
    rw [sampleMean_div, ← div_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine (div_le_div_of_nonneg_right h7 (hk j).le).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hC j) hC6
  rw [Real.norm_eq_abs, ← sampleMean_div, ← sampleMean_const (n := n j) (h.le j) (2 * s ^ 2),
    ← sampleMean_sub]
  refine (abs_sampleMean_le _ _).trans (le_trans ?_ (add_le_add le_rfl h6))
  rw [← sampleMean_add]
  refine sampleMean_mono fun S _ => ?_
  rw [sampleMean_const (h.le j)]
  have hp := pad_symm (hB j) S
  rw [spectralSum_submatrix (hB j) S (by simp; positivity), ← spectralSum_pow hp, ← spectralSum_pow hp]
  set P := pad S ((frac (k j) (n j))⁻¹ • Z j)
  have h8 : |spectralSum P (fun x => x ^ 4) / k j - spectralSum P (fun x => min (x ^ 4) (R ^ 4)) / k j| ≤
      spectralSum P (fun x => x ^ 6) / (k j * R ^ 2) := by
    rw [← sub_div, ← spectralSum_fsub, abs_of_nonneg (div_nonneg (spectralSum_nonneg hp fun x =>
      sub_nonneg.2 (min_le_left _ _)) (hk j).le), ← div_div, div_right_comm]
    refine div_le_div_of_nonneg_right ?_ (hk j).le
    rw [div_eq_inv_mul, ← spectralSum_fmul]
    refine spectralSum_mono hp fun x => ?_
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    rcases le_total (x ^ 4) (R ^ 4) with h' | h'
    · rw [min_eq_left h', sub_self, zero_mul]; positivity
    · rw [min_eq_right h']
      have : R ^ 2 ≤ x ^ 2 := by
        have h9 : (R ^ 2) ^ 2 ≤ (x ^ 2) ^ 2 := by rw [← pow_mul, ← pow_mul]; exact h'
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h9
      calc _ ≤ x ^ 4 * R ^ 2 := by nlinarith [sq_nonneg R, pow_pos (by linarith : 0 < R) 4]
        _ ≤ x ^ 4 * x ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
  have := abs_sub_le (spectralSum P (fun x => x ^ 4) / k j)
    (spectralSum P (fun x => min (x ^ 4) (R ^ 4)) / k j) (2 * s ^ 2)
  linarith

/-- Three nonnegative sequences with multipliers tending to `1` whose sum tends to zero. -/
theorem three_zero {a b c x y z : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 1))
    (hc : Tendsto c atTop (𝓝 1)) (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j) (hz : ∀ j, 0 ≤ z j)
    (H : Tendsto (fun j => a j * x j + b j * y j + c j * z j) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) ∧ Tendsto z atTop (𝓝 0) := by
  have hev : ∀ᶠ j in atTop, 1 / 2 ≤ a j ∧ 1 / 2 ≤ b j ∧ 1 / 2 ≤ c j :=
    (ha.eventually_const_le (by norm_num)).and
      ((hb.eventually_const_le (by norm_num)).and (hc.eventually_const_le (by norm_num)))
  have H2 : Tendsto (fun j => 2 * (a j * x j + b j * y j + c j * z j)) atTop (𝓝 0) := by
    simpa using H.const_mul 2
  refine ⟨squeeze_zero' (Eventually.of_forall hx) (hev.mono fun j hj => ?_) H2,
    squeeze_zero' (Eventually.of_forall hy) (hev.mono fun j hj => ?_) H2,
    squeeze_zero' (Eventually.of_forall hz) (hev.mono fun j hj => ?_) H2⟩ <;>
  nlinarith [mul_le_mul_of_nonneg_right hj.1 (hx j), mul_le_mul_of_nonneg_right hj.2.1 (hy j),
    mul_le_mul_of_nonneg_right hj.2.2 (hz j), hx j, hy j, hz j]

/-- **The fourth moment forces the conditions of a reduced matrix.** -/
theorem fourth_forces (h : IsSampling n k) {Z : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s K C : ℝ}
    (hs : 0 < s) (hK : 1 ≤ K) (hZ : ∀ j, (Z j).IsSymm) (hd : ∀ j i, Z j i i = 0) (hop : ∀ j, OpLe (Z j) K)
    (hent : ∀ j i l, |Z j i l| ≤ K * frac (k j) (n j)) (hrow : ∀ j i, rowE (Z j) i ≤ K * frac (k j) (n j))
    (hC0 : 0 ≤ C) (hC : ∀ j, (∑ i, rowE (Z j) i) / k j ≤ C)
    (hE : Tendsto (fun j => (∑ i, rowE (Z j) i) / k j) atTop (𝓝 s))
    (hW : ∀ (f : ℝ → ℝ) (M : ℝ), Continuous f → (∀ x, |f x| ≤ M) →
      Tendsto (fun j => sampleMean (k j) fun S =>
        |spectralSum (((frac (k j) (n j))⁻¹ • Z j).submatrix (Subtype.val : S → Fin (n j)) Subtype.val) f /
          k j - ∫ x, f x ∂semicircle s|) atTop (𝓝 0)) :
    IsRedF n k (fun j => (frac (k j) (n j))⁻¹ • Z j) K s := by
  have hk : ∀ j, (0 : ℝ) < k j := fun j => by exact_mod_cast h.one_le j
  have hn : ∀ j, (0 : ℝ) < n j := fun j => by exact_mod_cast h.n_pos j
  have hq := h.frac_pos
  have L4 := mean_four_lim h hs hK hZ hd hop hent hrow hC0 hC hW
  set B : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ := fun j => (frac (k j) (n j))⁻¹ • Z j with hBd
  have hBs : ∀ j, (B j).IsSymm := fun j => (hZ j).smul _
  have hBdiag : ∀ j i, B j i i = 0 := fun j i => by simp [hBd, hd]
  have hrow' : ∀ j i, frac (k j) (n j) * ∑ l, B j i l ^ 2 = rowE (Z j) i / frac (k j) (n j) := fun j i => by
    have := rowE_smul (frac (k j) (n j))⁻¹ (Z j) i
    rw [rowE] at this
    rw [hBd, this]; have := (hq j).ne'; field_simp
  set x4 : ℕ → ℝ := fun j => frac (k j) (n j) / n j * ∑ i, ∑ l, (frac (k j) (n j) * (B j * B j) i l) ^ 2
    with hx4
  set y4 : ℕ → ℝ := fun j => (∑ i, (frac (k j) (n j) * ∑ l, B j i l ^ 2 - s) ^ 2) / n j with hy4
  set z4 : ℕ → ℝ := fun j => frac (k j) (n j) / n j * ∑ i, ∑ l, B j i l ^ 4 with hz4
  have hr := fun v => incP_ratio h v
  have hsp := h.sparse
  set a : ℕ → ℝ := fun j => incP (k j) (n j) 4 / frac (k j) (n j) ^ 4 with ha'
  set b : ℕ → ℝ := fun j => incP (k j) (n j) 3 / frac (k j) (n j) ^ 3 - frac (k j) (n j) * a j with hb'
  set c : ℕ → ℝ := fun j => incP (k j) (n j) 2 / frac (k j) (n j) ^ 2 -
    2 * (frac (k j) (n j) * (incP (k j) (n j) 3 / frac (k j) (n j) ^ 3)) +
      frac (k j) (n j) ^ 2 * a j with hc'
  have ha : Tendsto a atTop (𝓝 1) := hr 4
  have hb : Tendsto b atTop (𝓝 1) := by simpa using (hr 3).sub (hsp.mul ha)
  have hc : Tendsto c atTop (𝓝 1) := by
    simpa using ((hr 2).sub ((hsp.mul (hr 3)).const_mul 2)).add ((hsp.pow 2).mul ha)
  set m : ℕ → ℝ := fun j => (∑ i, rowE (Z j) i) / k j with hm
  have hid : ∀ j, sampleMean (k j) (fun S => (pad S (B j) ^ 4).trace) / k j =
      a j * x4 j + 2 * b j * (y4 j + (2 * s * m j - s ^ 2)) + c j * z4 j := by
    intro j
    rw [mean_trace_four (h.le j) (hBs j) (hBdiag j)]
    have e1 : (B j ^ 4).trace = ∑ i, ∑ l, (B j * B j) i l ^ 2 := by
      rw [sum_sq_mul_self (hBs j), spectralSum_pow (hBs j)]
    have e2 : y4 j + (2 * s * m j - s ^ 2) = frac (k j) (n j) ^ 2 * (∑ i, rowE (B j) i ^ 2) / n j := by
      have e3 : m j = (∑ i, frac (k j) (n j) * rowE (B j) i) / n j := by
        simp only [hm]
        have : ∀ i, frac (k j) (n j) * rowE (B j) i = rowE (Z j) i / frac (k j) (n j) := hrow' j
        simp only [this, ← sum_div]
        rw [div_div, h.frac_mul]
      have e4 : (n j : ℝ) * s ^ 2 = ∑ _i : Fin (n j), s ^ 2 := by simp
      have e5 : y4 j * n j + (2 * s * (m j * n j) - n j * s ^ 2) = frac (k j) (n j) ^ 2 * ∑ i, rowE (B j) i ^ 2 := by
        rw [e3, e4, hy4]
        simp only
        rw [div_mul_cancel₀ _ (hn j).ne', div_mul_cancel₀ _ (hn j).ne', mul_sum, mul_sum,
          ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [show ∑ l, B j i l ^ 2 = rowE (B j) i from rfl]; ring
      rw [eq_div_iff (hn j).ne', ← e5]; ring
    have e6 : x4 j = frac (k j) (n j) ^ 3 / n j * (B j ^ 4).trace := by
      rw [e1, hx4]; simp only [mul_pow, ← mul_sum]; ring
    rw [e2, e6]
    have hkq := h.frac_mul j
    have hq0 := (hq j).ne'
    have hn0 := (hn j).ne'
    simp only [ha', hb', hc', hz4]
    rw [← hkq]
    field_simp
  have L5 : Tendsto (fun j => a j * x4 j + (b j) * (2 * y4 j) + c j * z4 j) atTop (𝓝 0) := by
    have := L4.sub (((hb.const_mul 2)).mul (((hE.const_mul (2 * s))).sub_const (s ^ 2)))
    rw [show 2 * s ^ 2 - 2 * 1 * (2 * s * s - s ^ 2) = 0 by ring] at this
    refine this.congr fun j => ?_
    rw [hid j]; ring
  have hnn : ∀ j, 0 ≤ frac (k j) (n j) / n j := fun j => div_nonneg (hq j).le (hn j).le
  obtain ⟨M1, M2, M3⟩ := three_zero ha hb hc
    (fun j => mul_nonneg (hnn j) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
    (fun j => mul_nonneg zero_le_two (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (hn j).le))
    (fun j => mul_nonneg (hnn j) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)) L5
  refine ⟨h, hBs, hBdiag, hK, fun j => ?_, fun j i l => ?_, fun j i => ?_, ?_, M3, M1⟩
  · rw [hBd]; simp only; rw [smul_smul, mul_inv_cancel₀ (hq j).ne', one_smul]; exact hop j
  · rw [hBd]; simp only
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 (hq j)), inv_mul_le_iff₀ (hq j),
      mul_comm]; exact hent j i l
  · rw [hrow', div_le_iff₀ (hq j)]; exact hrow j i
  · have := M2.const_mul (1 / 2)
    rw [mul_zero] at this
    exact this.congr fun j => by ring

/-- The limits of a reduced matrix give back the three conditions. -/
theorem IsRedF.conds {B : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {K s : ℝ} (H : IsRedF n k B K s) :
    Conds n k (fun j => frac (k j) (n j) • B j) s := by
  have h := H.samp
  have hk : ∀ j, (0 : ℝ) < k j := fun j => by exact_mod_cast h.one_le j
  have hn : ∀ j, (0 : ℝ) < n j := fun j => by exact_mod_cast h.n_pos j
  have hq := h.frac_pos
  have hrow : ∀ j i, rowE (frac (k j) (n j) • B j) i / frac (k j) (n j) =
      frac (k j) (n j) * ∑ l, B j i l ^ 2 := fun j i => by
    rw [rowE_smul, rowE]; have := (hq j).ne'; field_simp
  have hkinv : ∀ j, frac (k j) (n j) / n j = frac (k j) (n j) ^ 2 / k j := fun j => by
    rw [← h.frac_mul j]; have := (hq j).ne'; have := (hn j).ne'; field_simp
  refine ⟨fun j => (H.symm j).smul _, ?_, fun ε hε => ?_, fun ε hε => ?_⟩
  · refine tendsto_zero_of_le (fun j => div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (hn j).le)
      fun ε hε => ?_
    refine ⟨_, _, ?_, (H.rowlim.const_mul ε⁻¹).const_add ε, Eventually.of_forall fun j => ?_⟩
    · simp
    · rw [div_le_iff₀ (hn j), add_mul, mul_assoc, div_mul_cancel₀ _ (hn j).ne', mul_sum]
      have : ε * (n j : ℝ) = ∑ _i : Fin (n j), ε := by simp [mul_comm]
      rw [this, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [hrow, ← sq_abs]
      generalize |frac (k j) (n j) * ∑ l, B j i l ^ 2 - s| = d
      have h2 : ε + ε⁻¹ * d ^ 2 - 2 * d = ε⁻¹ * (d - ε) ^ 2 := by field_simp; ring
      have h3 : 0 ≤ ε⁻¹ * (d - ε) ^ 2 := by positivity
      rcases le_total 0 d with h4 | h4
      · linarith
      · have : 0 ≤ ε⁻¹ * d ^ 2 := by positivity
        linarith
  · refine squeeze_zero (fun j => div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      (hk j).le) (fun j => ?_) (by simpa using H.four.const_mul (ε ^ 2)⁻¹)
    rw [hkinv, div_mul_eq_mul_div, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (hk j).le
    simp only [mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, cut, abs_mul, abs_of_pos (hq j)]
    split_ifs with h1
    · have h2 : ε < |B j i l| := by
        rw [mul_comm] at h1; exact lt_of_mul_lt_mul_left h1 (hq j).le
      have h3 := pow_le_pow_left₀ hε.le h2.le 2
      rw [sq_abs] at h3
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc _ = frac (k j) (n j) ^ 2 * (B j i l ^ 2 * ε ^ 2) := by ring
        _ ≤ frac (k j) (n j) ^ 2 * (B j i l ^ 2 * B j i l ^ 2) := by gcongr
        _ = _ := by ring
    · rw [zero_pow two_ne_zero]; positivity
  · refine squeeze_zero (fun j => div_nonneg (spectralSum_nonneg ((H.symm j).smul _) fun _ => sq_nonneg _)
      (hk j).le) (fun j => ?_) (by simpa using H.spec.const_mul (ε ^ 2)⁻¹)
    have h1 : ∑ i, ∑ l, (frac (k j) (n j) * (B j * B j) i l) ^ 2 =
        (frac (k j) (n j) ^ 2)⁻¹ * spectralSum (frac (k j) (n j) • B j) fun x => x ^ 4 := by
      rw [← sum_sq_mul_self ((H.symm j).smul _), mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [smul_mul_smul_comm, Matrix.smul_apply, smul_eq_mul]; have := (hq j).ne'; field_simp
    have hq0 := (hq j).ne'
    have hk0 := (hk j).ne'
    have h2 : (ε ^ 2)⁻¹ * (frac (k j) (n j) / n j * ((frac (k j) (n j) ^ 2)⁻¹ *
        spectralSum (frac (k j) (n j) • B j) fun x => x ^ 4)) =
        (ε ^ 2)⁻¹ * (spectralSum (frac (k j) (n j) • B j) fun x => x ^ 4) / k j := by
      rw [hkinv]; field_simp
    rw [h1, h2]
    refine div_le_div_of_nonneg_right ?_ (hk j).le
    rw [← spectralSum_fmul]
    refine spectralSum_mono ((H.symm j).smul _) fun x => ?_
    rw [cut]
    split_ifs with h1
    · have h3 := pow_le_pow_left₀ hε.le h1.le 2
      rw [sq_abs] at h3
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg x]
    · rw [zero_pow two_ne_zero]; positivity

/-- **Necessity**, with the averaged matrix that is close to `√q A`. -/
theorem weakLimit_back (h : IsSampling n k) {A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s : ℝ}
    (hA : IsArray n A s) (H : WeakLimit n k A s) {K : ℝ} (hK1 : 1 ≤ K) (hK : 2 * √s ≤ K) :
    IsRedF n k (fun j => (frac (k j) (n j))⁻¹ • backSeq k hA.symm K j) (4 * K ^ 2) s := by
  have hk : ∀ j, (0 : ℝ) < k j := fun j => by exact_mod_cast h.one_le j
  have hbd := back_bounds (k := k) h hA.symm hK1
  have hd := back_close h hA H hK
  have hd' : Tendsto (fun j => dist2 (backSeq k hA.symm K j) (shrunk (k j) (A j)) / k j) atTop (𝓝 0) :=
    hd.congr fun j => by rw [dist2_comm]
  have hEX := energy_lim h hA
  obtain ⟨CX, hCX⟩ := hEX.bddAbove_range
  have hCX' : ∀ j, (∑ i, rowE (shrunk (k j) (A j)) i) / k j ≤ max CX 0 := fun j =>
    (hCX ⟨j, rfl⟩).trans (le_max_left _ _)
  have hE : Tendsto (fun j => (∑ i, rowE (backSeq k hA.symm K j) i) / k j) atTop (𝓝 s) := by
    have h1 : Tendsto (fun j => (∑ i, rowE (backSeq k hA.symm K j) i) / k j -
        (∑ i, rowE (shrunk (k j) (A j)) i) / k j) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_zero_of_le (fun j => norm_nonneg _) fun ε hε => ?_
      set η := ε / (max CX 0 + 1) with hη
      have hm0 := le_max_right CX 0
      have hη0 : 0 < η := div_pos hε (by linarith)
      refine ⟨_, _, ?_, (hd'.const_mul (1 + η⁻¹)).add_const (η * max CX 0), Eventually.of_forall fun j => ?_⟩
      · rw [mul_zero, zero_add, hη, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
      · rw [← sub_div, ← sum_sub_distrib, Real.norm_eq_abs, abs_div, abs_of_pos (hk j)]
        have h2 := (abs_sum_le_sum_abs _ _).trans (rowE_transfer (backSeq k hA.symm K j)
          (shrunk (k j) (A j)) hη0)
        refine (div_le_div_of_nonneg_right h2 (hk j).le).trans ?_
        rw [add_div, mul_div_assoc, mul_div_assoc]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hCX' j) hη0.le)
    simpa using h1.add hEX
  obtain ⟨C, hC⟩ := hE.bddAbove_range
  refine fourth_forces h hA.pos (by nlinarith) (fun j => (hbd j).1) (fun j => (hbd j).2.1)
    (fun j => (hbd j).2.2.1) (fun j => (hbd j).2.2.2.1) (fun j => (hbd j).2.2.2.2) (le_max_right C 0)
    (fun j => (hC ⟨j, rfl⟩).trans (le_max_left _ _)) hE fun f M hf hM => ?_
  have L1 := fun_transfer h (fun j => (hbd j).1) (fun j => shrunk_symm (hA.symm j)) (fun j => (hbd j).2.1)
    (fun j => shrunk_diag (hA.diag j)) hd' (le_max_right CX 0) hCX' hf hM
  have L2 := weakLimit_mean h hA H hf hM
  refine squeeze_zero (fun j => sampleMean_nonneg fun S _ => abs_nonneg _) (fun j => ?_)
    (by simpa using L1.add L2)
  rw [← sampleMean_add]
  refine sampleMean_mono fun S _ => ?_
  rw [integral_empirical']
  exact abs_sub_le _ _ _

theorem conds_of_weakLimit (h : IsSampling n k) {A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s : ℝ}
    (hA : IsArray n A s) (H : WeakLimit n k A s) : Conds n k (fun j => shrunk (k j) (A j)) s := by
  have hs' := Real.sqrt_nonneg s
  have h1 := (weakLimit_back h hA H (K := 1 + 2 * √s) (by linarith) (by linarith)).conds
  refine h1.close h (fun j => shrunk_symm (hA.symm j)) ((back_close h hA H (K := 1 + 2 * √s)
    (by linarith)).congr fun j => ?_)
  rw [smul_smul, mul_inv_cancel₀ (h.frac_pos j).ne', one_smul]

/-- **The semicircle criterion.** -/
theorem weakLimit_iff (h : IsSampling n k) {A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s : ℝ}
    (hA : IsArray n A s) :
    WeakLimit n k A s ↔ RowCondition n A s ∧ EntryCondition n k A ∧ SpectralCondition n k A :=
  ⟨fun H => (conds_iff h hA.symm).1 (conds_of_weakLimit h hA H),
    fun H => weakLimit_of_conds h hA ((conds_iff h hA.symm).2 H)⟩

end SemicircleCriterionSparseRandomPrincipalSubmatrices

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.SpecNoise

/-!
# Removing rare indices from the sampled large part

The Gram matrix of the kept columns has mean at least `(1-c) D`, so by convexity its `p`-th power is not much
smaller than that of `D`. The `p`-th power is superadditive on positive semidefinite matrices, so the Gram matrix
of the removed columns is small. The factorization with the sign matrix carries both facts to the sampled matrix.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology

theorem mean_le_two {n k : ℕ} (a b : ℝ) {F G H : Finset (Fin n) → ℝ} (h : ∀ S, #S = k → F S ≤ a * G S + b * H S) :
    sampleMean k F ≤ a * sampleMean k G + b * sampleMean k H := by
  refine (sampleMean_mono h).trans (le_of_eq ?_)
  rw [sampleMean_add, sampleMean_mul_left, sampleMean_mul_left]

variable {t p : ℝ}

theorem Sm.smul {Q : SD t → ℝ} (h : Sm t p Q) {a : ℝ} (ha : 0 ≤ a) : Sm t p fun d => a * Q d := fun ε hε => by
  obtain ⟨C, c, k0, hC, hc, H⟩ := h (ε / (a + 1)) (by positivity)
  refine ⟨a * C, c, k0, by positivity, hc, fun d hd => (mul_le_mul_of_nonneg_left (H d hd) ha).trans ?_⟩
  have h5 : a * (ε / (a + 1) * d.pw p) ≤ ε * d.pw p := by
    have : a * (ε / (a + 1) * d.pw p) = a / (a + 1) * (ε * d.pw p) := by field_simp
    rw [this]
    exact mul_le_of_le_one_left (mul_nonneg hε.le (d.pw_nonneg p)) ((div_le_one (by linarith)).2 (by linarith))
  linarith

theorem Bd.smul {Q : SD t → ℝ} (h : Bd t p Q) {a : ℝ} (ha : 0 ≤ a) : Bd t p fun d => a * Q d := by
  obtain ⟨A, c, k0, hA, hc, H⟩ := h
  refine ⟨a * A, c, k0, by positivity, hc, fun d hd => ?_⟩
  have := mul_le_mul_of_nonneg_left (H d hd) ha
  linarith

/-- The `p`-th power of the sampled Gram matrix is bounded in mean. -/
theorem bd_gr (ht : 0 < t) (hp : 2 < p) : Bd t p fun d => sampleMean d.k fun S => Np p (d.gr S) := by
  refine (((sm_noise ht hp).bd.smul (a := 2 ^ p) (by positivity)).add (bd_pw.smul (a := 2 ^ p) (by positivity))).mono
    fun d => ?_
  have h := mean_le_two (n := d.n) (k := d.k) (2 ^ p) (2 ^ p) (F := fun S => Np p (d.gr S))
    (G := fun S => Np p (d.gr S - d.ab)) (H := fun _ => d.pw p) fun S _ => by
      have := Np_add_le (p := p) (by linarith) ((d.gr_symm S).sub d.ab_symm) d.ab_symm
      rwa [sub_add_cancel] at this
  rwa [sampleMean_const d.le] at h

namespace SD
variable (d : SD t)

theorem ind_split (S : Finset (Fin d.n)) (i : Fin d.n) : ind S i = ind (S \ d.R S) i + ind (d.R S) i := by
  have := d.sub S
  by_cases h : i ∈ d.R S
  · simp [ind, h, this h]
  · simp [ind, h]

theorem gr_split (S : Finset (Fin d.n)) : d.gr S = d.gr (S \ d.R S) + d.gr (d.R S) := by
  have h : gramw (ind S) d.col = gramw (fun i => ind (S \ d.R S) i + ind (d.R S) i) d.col := by
    congr 1; ext i; exact d.ind_split S i
  exact h.trans (gramw_add (ind (S \ d.R S)) (ind (d.R S)) d.col).symm

/-- The convexity lower bound for the kept columns. -/
theorem kept_ge (hp : 2 ≤ p) {c : ℝ} (hc1 : c ≤ 1)
    (h : ∀ i, sampleMean d.k (fun S => ind (d.R S) i) ≤ c * d.q) :
    (1 - c) ^ p * d.pw p ≤ sampleMean d.k fun S => Np p (d.gr (S \ d.R S)) := by
  have hc : (0 : ℝ) < d.n.choose d.k := choose_pos' d.le
  have hsum : ∑ _S ∈ (univ : Finset (Fin d.n)).powersetCard d.k, ((d.n.choose d.k : ℝ)⁻¹) = 1 := by
    rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  have h2 := spectralSum_avg_le ((univ : Finset (Fin d.n)).powersetCard d.k) (fun _ => (d.n.choose d.k : ℝ)⁻¹)
    (fun _ _ => (inv_pos.2 hc).le) hsum (A := fun S => d.gr (S \ d.R S))
    (fun U _ => d.gr_symm _) (convexOn_abs_rpow (p := p) (by linarith))
  set w : Fin d.n → ℝ := fun i => sampleMean d.k fun S => ind (S \ d.R S) i with hw
  have h3 : ∑ S ∈ (univ : Finset (Fin d.n)).powersetCard d.k, (d.n.choose d.k : ℝ)⁻¹ • d.gr (S \ d.R S) =
      gramw w d.col := by
    ext a b
    rw [Matrix.sum_apply]
    simp only [gr, Matrix.smul_apply, gramw, of_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [hw]; simp only [sampleMean, sum_div, sum_mul]
    exact sum_congr rfl fun U _ => by ring
  have h4 : ∀ i, (1 - c) * d.q ≤ w i := by
    intro i
    have h5 : sampleMean d.k (fun S => ind S i) = d.q := by
      have h6 := sampleMean_sum_mem (n := d.n) d.le fun j => if j = i then (1 : ℝ) else 0
      rw [sum_ite_eq' univ i, ite_eq_left (mem_univ i), mul_one] at h6
      rw [SD.q, frac, show ((d.k : ℝ) / d.n) = incP d.k d.n 1 by simp [incP], ← h6]
      exact sampleMean_congr fun S _ => by rw [sum_ite_eq', ind]
    have h6 : w i = d.q - sampleMean d.k fun S => ind (d.R S) i := by
      rw [← h5, ← sampleMean_sub, hw]
      exact sampleMean_congr fun S _ => by rw [d.ind_split S i]; ring
    rw [h6]; linarith [h i]
  have h5 : Np p ((1 - c) • d.ab) ≤ Np p (gramw w d.col) := by
    refine Np_mono (d.ab_symm.smul _) (gramw_symm _ _) (fun x => ?_) (fun x => ?_) hp
    · rw [quad_smul]; exact mul_nonneg (by linarith) (d.ab_nonneg x)
    · rw [quad_smul, ← d.gramw_q, quad_gramw, quad_gramw, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h4 i) (sq_nonneg _)
  rw [Np_smul d.ab_symm, abs_of_nonneg (by linarith)] at h5
  rw [h3] at h2
  refine h5.trans (h2.trans (le_of_eq ?_))
  rw [← mul_sum, sampleMean, div_eq_inv_mul]; rfl

end SD

/-- The Gram matrix of the removed columns is small. -/
theorem sm_removed (ht : 0 < t) (hp : 2 < p) :
    Sm t p fun d => sampleMean d.k fun S => Np p (d.gr (d.R S)) := by
  intro ε hε
  obtain ⟨A, hA, HA⟩ := Np_add_eps (p := p) (by linarith) (ε := ε / 3) (by positivity)
  obtain ⟨C, c, k0, hC, hc, H⟩ := (sm_noise ht hp).smul hA (ε / 3) (by positivity)
  obtain ⟨c1, hc1, hc1', hc1''⟩ : ∃ c1 : ℝ, 0 < c1 ∧ c1 ≤ 1 ∧ 1 - ε / 3 ≤ (1 - c1) ^ p := by
    have h1 : Tendsto (fun x : ℝ => (1 - x) ^ p) (𝓝 0) (𝓝 1) := by
      have h2 : ContinuousAt (fun x : ℝ => (1 - x) ^ p) 0 :=
        (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by simp))
      have h3 := h2.tendsto
      simpa using h3
    have h2 := h1.eventually_const_le (show 1 - ε / 3 < 1 by linarith)
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 h2
    refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, h3 ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact (min_le_left _ _).trans_lt (by linarith)
  refine ⟨C, min c c1, k0, hC, lt_min hc hc1, fun d hd => ?_⟩
  have h1 := H d (hd.mono (min_le_left _ _) le_rfl)
  have h2 := d.kept_ge hp.le hc1' (hd.mono (min_le_right _ _) le_rfl).2.2
  have h3 := mean_le_two (n := d.n) (k := d.k) 1 A (F := fun S => Np p (d.gr (d.R S)) + Np p (d.gr (S \ d.R S)))
    (G := fun _ => (1 + ε / 3) * d.pw p) (H := fun S => Np p (d.gr S - d.ab)) fun S _ => by
      have h4 := Np_add_ge (d.gr_symm (S \ d.R S)) (d.gr_symm (d.R S)) (d.gr_nonneg _) (d.gr_nonneg _) hp.le
      rw [← d.gr_split] at h4
      have h5 := HA _ d.ab (d.gr S - d.ab) d.ab_symm ((d.gr_symm S).sub d.ab_symm)
      rw [add_sub_cancel] at h5
      have h6 := (abs_le.1 h5).2
      change _ ≤ _ at h6
      simp only [SD.pw]
      linarith
  rw [sampleMean_const d.le, sampleMean_add] at h3
  have h7 := mul_le_mul_of_nonneg_right hc1'' (d.pw_nonneg p)
  linarith

theorem Np_gramw_mono {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {c c' : ι → ℝ}
    (v : ι → κ → ℝ) (h0 : ∀ i, 0 ≤ c i) (h : ∀ i, c i ≤ c' i) (hp : 2 ≤ p) :
    Np p (gramw c v) ≤ Np p (gramw c' v) := by
  refine Np_mono (gramw_symm _ _) (gramw_symm _ _) (quad_gramw_nonneg h0 v) (fun x => ?_) hp
  rw [quad_gramw, quad_gramw]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

theorem exists_delta (hp : 0 < p) {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ 2 ^ p * δ ^ p * A ≤ η := by
  obtain ⟨δ, hδ, h⟩ := exists_small_rpow' hp (δ := η / (2 ^ p * (A + 1))) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 ^ p * A)
  have h2 : 2 ^ p * A * (η / (2 ^ p * (A + 1))) = A / (A + 1) * η := by field_simp
  have h3 : A / (A + 1) * η ≤ η :=
    mul_le_of_le_one_left hη.le ((div_le_one (by linarith)).2 (by linarith))
  linarith

/-- **Removing the rare indices changes the sampled large part little.** -/
theorem sm_drop (ht : 0 < t) (hp : 2 < p) : Sm t p fun d => sampleMean d.k fun S =>
    Np p (pad S (d.q⁻¹ • d.big) - pad (S \ d.R S) (d.q⁻¹ • d.big)) := by
  refine sm_of (sm_removed ht hp) (bd_gr ht hp) fun η hη => ?_
  obtain ⟨δ, hδ, hδ'⟩ := exists_delta (p := p) (A := 4 ^ p) (by linarith) (by positivity) hη
  refine ⟨2 ^ p * δ⁻¹ ^ p, by positivity, fun d => mean_le_two _ _ fun S _ => ?_⟩
  have h := Np_conj_sub_le d.sg_symm d.sg_contr (d.am S) (d.am (S \ d.R S)) hδ (p := p) (by linarith)
  have g1 := d.am_gram S (S \ d.R S) (-1)
  have g2 := d.am_gram S (S \ d.R S) 1
  rw [neg_one_smul, ← sub_eq_add_neg] at g1
  rw [one_smul] at g2
  rw [d.am_conj, d.am_conj, g1, g2] at h
  have e1 : gramw (fun i => (ind S i + -1 * ind (S \ d.R S) i) ^ 2) d.col = d.gr (d.R S) := by
    rw [SD.gr]; congr 1; ext i
    rw [d.ind_split S i, show ind (S \ d.R S) i + ind (d.R S) i + -1 * ind (S \ d.R S) i = ind (d.R S) i by ring,
      sq, SD.ind_sq]
  have e2 : Np p (gramw (fun i => (ind S i + 1 * ind (S \ d.R S) i) ^ 2) d.col) ≤ 4 ^ p * Np p (d.gr S) := by
    have h1 := Np_gramw_mono (p := p) d.col (c := fun i => (ind S i + 1 * ind (S \ d.R S) i) ^ 2)
      (c' := fun i => 4 * ind S i) (fun i => sq_nonneg _) (fun i => by
        have h2 : ind (S \ d.R S) i ≤ ind S i := by
          rw [d.ind_split S i]; linarith [ind_nonneg (d.R S) i]
        have h3 := ind_nonneg (S \ d.R S) i
        have h4 := SD.ind_sq S i
        nlinarith) hp.le
    rw [← gramw_smul, Np_smul (gramw_symm _ _), abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
    exact h1
  rw [e1] at h
  have h1 := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 2 ^ p * δ ^ p)
  have h2 := mul_le_mul_of_nonneg_right hδ' (Np_nonneg (d.gr_symm S) p)
  linarith

/-- The Gram matrix of the kept columns is close to `|H|`. -/
theorem sm_kept (ht : 0 < t) (hp : 2 < p) :
    Sm t p fun d => sampleMean d.k fun S => Np p (d.gr (S \ d.R S) - d.ab) := by
  refine (((sm_noise ht hp).smul (a := 2 ^ p) (by positivity)).add
    ((sm_removed ht hp).smul (a := 2 ^ p) (by positivity))).mono fun d => mean_le_two _ _ fun S _ => ?_
  have h := Np_sub_le (p := p) (by linarith) ((d.gr_symm S).sub d.ab_symm) (d.gr_symm (d.R S))
  have e : d.gr S - d.ab - d.gr (d.R S) = d.gr (S \ d.R S) - d.ab := by rw [d.gr_split S]; abel
  rwa [e] at h

/-- **The `p`-th power of the kept large part is close to its limit value.** -/
theorem sm_power (ht : 0 < t) (hp : 2 < p) : Sm t p fun d => sampleMean d.k fun S =>
    |Np p (pad (S \ d.R S) (d.q⁻¹ • d.big)) - d.pw p| := by
  have hB : Bd t p fun d => (sampleMean d.k fun S => Np p (d.gr S)) + d.pw p := (bd_gr ht hp).add bd_pw
  refine sm_of (sm_kept ht hp) hB fun η hη => ?_
  obtain ⟨A, hA, HA⟩ := Np_add_eps (p := p) (by linarith) (ε := η / 2) (by positivity)
  obtain ⟨δ, hδ, hδ'⟩ := exists_delta (p := p) (A := 4 ^ p * A) (η := η / 2) (by linarith) (by positivity)
    (by positivity)
  refine ⟨A * (2 ^ p * δ⁻¹ ^ p), by positivity, fun d => ?_⟩
  rw [← sampleMean_const (n := d.n) d.le (d.pw p), ← sampleMean_add]
  refine mean_le_two _ _ fun S _ => ?_
  rw [sampleMean_const d.le]
  set S' := S \ d.R S with hS'
  have h1 : Np p (pad S' (d.q⁻¹ • d.big)) = Np p (d.grt S' * d.sg * (d.grt S')ᵀ) :=
    d.spec_pad S' (abs_zero_rpow (by linarith))
  have h2 : d.pw p = Np p (d.rt * d.sg * d.rtᵀ) := by rw [d.pw_eq, d.rt_symm.eq, d.rt_sg_rt]
  have h3 := HA _ (d.rt * d.sg * d.rtᵀ) (d.grt S' * d.sg * (d.grt S')ᵀ - d.rt * d.sg * d.rtᵀ)
    (isSymm_mul_mul d.sg_symm _) ((isSymm_mul_mul d.sg_symm _).sub (isSymm_mul_mul d.sg_symm _))
  rw [add_sub_cancel, ← h1, ← h2] at h3
  have h4 := Np_conj_sub_le d.sg_symm d.sg_contr (d.grt S') d.rt hδ (p := p) (by linarith)
  have s1 := (d.grt_symm S').sub d.rt_symm
  have s2 := (d.grt_symm S').add d.rt_symm
  rw [s1.eq, s2.eq] at h4
  have h5 := Np_sqrt_sub_le (d.grt_symm S') d.rt_symm (d.grt_nonneg S') d.rt_nonneg (p := p) (by linarith)
  rw [d.grt_mul, d.rt_mul_rt] at h5
  have h6 : Np p ((d.grt S' + d.rt) * (d.grt S' + d.rt)) ≤ 4 ^ p * (Np p (d.gr S) + d.pw p) := by
    have q1 : ∀ x, quad ((d.grt S' + d.rt) * (d.grt S' + d.rt)) x ≤ quad ((2 : ℝ) • (d.gr S' + d.ab)) x := by
      intro x
      have := quad_mul_transpose_nonneg (d.grt S' - d.rt) x
      rw [s1.eq] at this
      have e : (2 : ℝ) • (d.gr S' + d.ab) = (d.grt S' + d.rt) * (d.grt S' + d.rt) +
          (d.grt S' - d.rt) * (d.grt S' - d.rt) := by
        rw [← d.grt_mul, ← d.rt_mul_rt, two_smul]
        noncomm_ring
      rw [e, quad_add]; linarith
    have h7 := Np_mono (p := p) (mul_self_symm s2) (((d.gr_symm S').add d.ab_symm).smul (2 : ℝ))
      (fun x => by have := quad_mul_transpose_nonneg (d.grt S' + d.rt) x; rwa [s2.eq] at this) q1 hp.le
    rw [Np_smul ((d.gr_symm S').add d.ab_symm), abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h7
    have h8 := Np_add_le (p := p) (by linarith) (d.gr_symm S') d.ab_symm
    have h9 : Np p (d.gr S') ≤ Np p (d.gr S) :=
      Np_gramw_mono (p := p) d.col (ind_nonneg _) (fun i => by
        rw [d.ind_split S i]; linarith [ind_nonneg (d.R S) i]) hp.le
    have h10 := mul_le_mul_of_nonneg_left h8 (by positivity : (0 : ℝ) ≤ 2 ^ p)
    have h11 := mul_le_mul_of_nonneg_left h9 (by positivity : (0 : ℝ) ≤ 4 ^ p)
    have h12 : (4 : ℝ) ^ p = 2 ^ p * 2 ^ p := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h13 : Np p d.ab = d.pw p := rfl
    rw [h12] at h11 ⊢
    rw [h13] at h10
    linarith
  have hw : 0 ≤ Np p (d.gr S) + d.pw p := add_nonneg (Np_nonneg (d.gr_symm S) p) (d.pw_nonneg p)
  have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ A * (2 ^ p * δ⁻¹ ^ p))
  have h8 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ A * (2 ^ p * δ ^ p))
  have h9 := mul_le_mul_of_nonneg_right hδ' hw
  have h10 := mul_le_mul_of_nonneg_left h4 hA
  have h11 := mul_nonneg hη.le (Np_nonneg (d.gr_symm S) p)
  linarith

end SemicircleCriterionSparseRandomPrincipalSubmatrices

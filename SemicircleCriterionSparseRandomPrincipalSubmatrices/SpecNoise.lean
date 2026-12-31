/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.SpecPart

/-!
# The sampled Gram matrix is close to its mean

For the fixed sample size the Gram matrix of the sampled columns is an average of the Gram matrices of slightly
smaller subsets, rescaled. A convex function of it is therefore bounded by its mean at a smaller size, where the
independent selectors apply.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology

theorem exists_exc_le {η : ℝ} (hη : 0 < η) : ∃ k0 : ℕ, 1 ≤ k0 ∧ ∀ k, k0 ≤ k → exc k ≤ η := by
  have h := (exc_lim (k := fun j => j) tendsto_id).eventually_le_const hη
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  exact ⟨max N 1, le_max_right _ _, fun k hk => hN k ((le_max_left _ _).trans hk)⟩

/-- The indicator of a set is the mean of the scaled indicators of its `l`-subsets. -/
theorem sum_ind_powersetCard {ι : Type} [DecidableEq ι] {S : Finset ι} {l : ℕ} (hl : 1 ≤ l) (hS : l ≤ #S)
    (i : ι) : ∑ U ∈ S.powersetCard l, (((#S).choose l : ℝ)⁻¹ * ((#S : ℝ) / l * ind U i)) = ind S i := by
  have hc : (0 : ℝ) < (#S).choose l := by exact_mod_cast Nat.choose_pos hS
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  by_cases hi : i ∈ S
  · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    have hT : i ∉ S.erase i := notMem_erase i S
    have hST : insert i (S.erase i) = S := insert_erase hi
    have h1 : ∑ U ∈ S.powersetCard (l' + 1), ind U i = ((#S - 1).choose l' : ℝ) := by
      conv_lhs => rw [← hST, powersetCard_succ_insert hT]
      rw [sum_union, sum_eq_zero, zero_add, sum_image, sum_congr rfl fun U _ => by
        rw [ind, ite_eq_left (mem_insert_self i U)], sum_const, card_powersetCard, card_erase_of_mem hi]
      · simp
      · intro U hU V hV h
        have hU' : i ∉ U := fun h' => hT ((mem_powersetCard.1 hU).1 h')
        have hV' : i ∉ V := fun h' => hT ((mem_powersetCard.1 hV).1 h')
        rw [← erase_insert hU', ← erase_insert hV', h]
      · intro U hU
        rw [ind, ite_eq_right fun h' => hT ((mem_powersetCard.1 hU).1 h')]
      · rw [disjoint_left]
        intro U hU hU'
        obtain ⟨V, _, rfl⟩ := mem_image.1 hU'
        exact hT ((mem_powersetCard.1 hU).1 (mem_insert_self i V))
    have hcard : #S = (#S - 1) + 1 := by have := card_pos.2 ⟨i, hi⟩; omega
    have h2 : (#S : ℝ) * ((#S - 1).choose l' : ℝ) = ((#S).choose (l' + 1) : ℝ) * ((l' + 1 : ℕ) : ℝ) := by
      have := Nat.add_one_mul_choose_eq (#S - 1) l'
      rw [← hcard] at this
      exact_mod_cast this
    simp only [← mul_sum]
    rw [h1, ind, ite_eq_left hi]
    field_simp
    linarith
  · rw [ind, ite_eq_right hi]
    refine sum_eq_zero fun U hU => ?_
    rw [ind, ite_eq_right fun h' => hi ((mem_powersetCard.1 hU).1 h')]; ring

theorem trace_gramw' {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (c : ι → ℝ)
    (v : ι → κ → ℝ) : (gramw c v).trace = ∑ i, c i * (v i ⬝ᵥ v i) := by
  have := trace_gramw_mul c v 1
  rw [Matrix.mul_one] at this
  rw [this]
  exact sum_congr rfl fun i _ => by rw [quad_eq_dot, one_mulVec]

namespace SD
variable {t p : ℝ} (d : SD t)

/-- The centered Gram matrix for the probability `u`. -/
def noise (u : ℝ) (U : Finset (Fin d.n)) : Matrix (Fin d.n) (Fin d.n) ℝ := gramw (fun i => ind U i - u) d.col

theorem noise_symm (u : ℝ) (U : Finset (Fin d.n)) : (d.noise u U).IsSymm := gramw_symm _ _

/-- The comparison with a smaller size. -/
theorem noise_dom (hp : 1 ≤ p) {l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ d.k) (hk2 : (d.k : ℝ) ≤ 2 * l) {u γ : ℝ}
    (hγ : (d.k : ℝ) / l * u = d.q * (1 + γ)) :
    sampleMean d.k (fun S => Np p (d.gr S - d.ab)) ≤
      4 ^ p * sampleMean l (fun U => Np p (d.noise u U)) + 2 ^ p * |γ| ^ p * d.pw p := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hln : l ≤ d.n := hlk.trans d.le
  have h1 : ∀ S : Finset (Fin d.n), #S = d.k → Np p (d.gr S - d.ab) ≤
      (∑ U ∈ S.powersetCard l, Np p (((d.k : ℝ) / l) • d.gr U - d.ab)) / d.k.choose l := by
    intro S hS
    have hc : (0 : ℝ) < d.k.choose l := by exact_mod_cast Nat.choose_pos hlk
    have hsum : ∑ _U ∈ S.powersetCard l, ((d.k.choose l : ℝ)⁻¹) = 1 := by
      rw [sum_const, card_powersetCard, hS, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
    have h2 := spectralSum_avg_le (S.powersetCard l) (fun _ => (d.k.choose l : ℝ)⁻¹)
      (fun _ _ => (inv_pos.2 hc).le) hsum (A := fun U => ((d.k : ℝ) / l) • d.gr U - d.ab)
      (fun U _ => ((d.gr_symm U).smul _).sub d.ab_symm) (convexOn_abs_rpow hp)
    have h3 : ∑ U ∈ S.powersetCard l, (d.k.choose l : ℝ)⁻¹ • (((d.k : ℝ) / l) • d.gr U - d.ab) =
        d.gr S - d.ab := by
      simp only [smul_sub, sum_sub_distrib]
      rw [← sum_smul, hsum, one_smul]
      congr 1
      ext a b
      rw [Matrix.sum_apply]
      simp only [gr, Matrix.smul_apply, gramw, of_apply, smul_eq_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      have h4 := sum_ind_powersetCard hl (hlk.trans_eq hS.symm) i
      rw [hS] at h4
      rw [← h4, sum_mul]
      exact sum_congr rfl fun U _ => by ring
    rw [h3] at h2
    refine h2.trans (le_of_eq ?_)
    rw [← mul_sum, div_eq_inv_mul ((∑ U ∈ S.powersetCard l, Np p (((d.k : ℝ) / l) • d.gr U - d.ab)))]; rfl
  refine (sampleMean_mono h1).trans ?_
  rw [sampleMean_nested hlk d.le, ← sampleMean_mul_left,
    ← sampleMean_const (n := d.n) hln (2 ^ p * |γ| ^ p * d.pw p), ← sampleMean_add]
  refine sampleMean_mono fun U _ => ?_
  have h4 : ((d.k : ℝ) / l) • d.gr U - d.ab = ((d.k : ℝ) / l) • d.noise u U + γ • d.ab := by
    rw [← d.gramw_q, noise, gr, gramw_smul, gramw_smul, gramw_smul, gramw_sub, gramw_add]
    congr 1; ext i
    rw [mul_sub, hγ]; ring
  rw [h4]
  refine (Np_add_le hp ((d.noise_symm u U).smul _) (d.ab_symm.smul _)).trans ?_
  rw [Np_smul (d.noise_symm u U), Np_smul d.ab_symm, ← mul_assoc, ← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (Np_nonneg (d.noise_symm u U) p)) le_rfl
  rw [← Real.mul_rpow (by norm_num) (abs_nonneg _)]
  refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
  rw [abs_of_nonneg (by positivity)]
  have : (d.k : ℝ) / l ≤ 2 := by rw [div_le_iff₀ hl0]; exact hk2
  linarith

end SD

theorem exists_small_rpow' {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ ε ^ a ≤ δ :=
  ⟨δ ^ (1 / a), by positivity, by
    rw [← Real.rpow_mul hδ.le, one_div_mul_cancel ha.ne', Real.rpow_one]⟩

/-- The scalar interpolation between the first and the `p`-th power. -/
theorem pow_interp_one {p : ℝ} {m : ℕ} (hm1 : 1 ≤ m) (hm : (m : ℝ) < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → x ^ m ≤ ε * x ^ p + C * x := by
  have ha : 0 < p - m := by linarith
  set M : ℝ := (ε⁻¹) ^ (1 / (p - m)) with hM
  have hM0 : 0 < M := by positivity
  have hMa : M ^ (p - m) = ε⁻¹ := by
    rw [hM, ← Real.rpow_mul (inv_pos.2 hε).le, one_div_mul_cancel ha.ne', Real.rpow_one]
  refine ⟨M ^ (m - 1), by positivity, fun x hx => ?_⟩
  rcases le_total x M with h | h
  · have h1 : x ^ m = x ^ (m - 1) * x := by rw [← pow_succ]; congr 1; omega
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h (m - 1)) hx
    have h3 : 0 ≤ ε * x ^ p := by positivity
    rw [h1]; linarith
  · have hx0 : 0 < x := hM0.trans_le h
    have h1 : x ^ p = x ^ (p - m) * x ^ m := by
      rw [← Real.rpow_natCast x m, ← Real.rpow_add hx0]; congr 1; ring
    have h2 : ε⁻¹ ≤ x ^ (p - m) := by rw [← hMa]; exact Real.rpow_le_rpow hM0.le h ha.le
    have h3 : 1 ≤ ε * x ^ (p - m) := by
      have := mul_le_mul_of_nonneg_left h2 hε.le
      rwa [mul_inv_cancel₀ hε.ne'] at this
    have h4 : 0 ≤ M ^ (m - 1) * x := by positivity
    have h5 : 0 ≤ x ^ m := by positivity
    rw [h1]; nlinarith

/-- The independent selectors: the noise is small. -/
theorem noise_bern {t p : ℝ} (ht : 0 < t) (hp : 2 < p) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (d : SD t) (u : ℝ), 0 ≤ u → u ≤ d.q → d.q ≤ 1 / 2 →
      bern u (fun U => Np p (d.noise u U)) ≤ ε * d.pw p + C * d.tr := by
  set r : ℕ := ⌈p / 2⌉₊ - 1 with hr
  have hc1 : 1 < ⌈p / 2⌉₊ := Nat.lt_ceil.2 (by push_cast; linarith)
  have hrc : ((r + 1 : ℕ) : ℝ) = (⌈p / 2⌉₊ : ℝ) := by rw [hr]; congr 1; omega
  have hr1 : p / 2 ≤ ((r + 1 : ℕ) : ℝ) := by rw [hrc]; exact Nat.le_ceil _
  have hr2 : ((r + 1 : ℕ) : ℝ) < p := by
    rw [hrc]; have := Nat.ceil_lt_add_one (by linarith : 0 ≤ p / 2); linarith
  have hr3 : 2 ≤ r + 1 := by omega
  obtain ⟨C0, hC0, H0⟩ := rosenthal_centered 0
  obtain ⟨C1, hC1, H1⟩ := rosenthal_centered r
  obtain ⟨C2, hC2, H2⟩ := pow_interp_one (p := p) (m := r + 1) (by omega) hr2
    (ε := ε / (C1 * t ^ (r + 1) + 1)) (by positivity)
  refine ⟨C0 * (2 * t) + C1 * (t ^ (r + 1) * C2 + t ^ (2 * r + 1)), by positivity, fun d u h0 h1 h2 => ?_⟩
  have hu : u ≤ 1 / 2 := h1.trans h2
  have hu1 : u ≤ 1 := by linarith
  have hdot := d.col_dot_nonneg
  have hdot1 := d.col_dot_le
  have htr : u * ∑ i, d.col i ⬝ᵥ d.col i ≤ d.tr := by
    rw [← d.sum_col_dot]
    exact mul_le_mul_of_nonneg_right h1 (sum_nonneg fun i _ => hdot i)
  have hpt : ∀ U, Np p (d.noise u U) ≤ (d.noise u U ^ (2 * 0 + 2)).trace + (d.noise u U ^ (2 * r + 2)).trace := by
    intro U
    have hs := d.noise_symm u U
    have h3 := Np_interp (p := p) (q := ((2 * (r + 1) : ℕ) : ℝ)) hp.le (by push_cast at hr1 ⊢; linarith) hs
    have h4 := Np_even hs 1
    norm_num at h4
    rw [Np_even hs, h4, show 2 * (r + 1) = 2 * r + 2 by ring] at h3
    exact h3
  refine (bern_mono h0 hu1 hpt).trans ?_
  rw [bern_add]
  have b0 := H0 (Fin d.n) (Fin d.n) u h0 hu d.col
  have b1 := H1 (Fin d.n) (Fin d.n) u h0 hu d.col
  have s1 : ∀ m : ℕ, u * ∑ i, (d.col i ⬝ᵥ d.col i) ^ (m + 1) ≤ t ^ m * d.tr := by
    intro m
    calc _ ≤ u * ∑ i, t ^ m * (d.col i ⬝ᵥ d.col i) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) h0
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hdot i) (hdot1 i) m) (hdot i)
      _ = t ^ m * (u * ∑ i, d.col i ⬝ᵥ d.col i) := by rw [← mul_sum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htr (by positivity)
  have s2 : (gramw (fun i => u * (d.col i ⬝ᵥ d.col i)) d.col ^ (0 + 1)).trace ≤ t * d.tr := by
    rw [zero_add, pow_one, trace_gramw']
    have := s1 1
    rw [pow_one] at this
    refine le_trans (le_of_eq ?_) this
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  have s3 : (gramw (fun i => u * (d.col i ⬝ᵥ d.col i)) d.col ^ (r + 1)).trace ≤
      t ^ (r + 1) * ∑ a, |cut t (d.e.lam a)| ^ (r + 1) := by
    set M := gramw (fun i => u * (d.col i ⬝ᵥ d.col i)) d.col with hM
    have hMs : M.IsSymm := gramw_symm _ _
    have hM0 : ∀ x, 0 ≤ quad M x := quad_gramw_nonneg (fun i => mul_nonneg h0 (hdot i)) _
    have hle : ∀ x, quad M x ≤ quad (t • d.ab) x := by
      intro x
      rw [quad_smul, ← d.gramw_q, hM, quad_gramw, quad_gramw, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [mul_comm t]; exact mul_le_mul h1 (hdot1 i) (hdot i) d.q_pos.le
    have h3 := Np_mono hMs (d.ab_symm.smul t) hM0 hle (p := ((r + 1 : ℕ) : ℝ)) (by exact_mod_cast hr3)
    obtain ⟨eM⟩ := exists_eig hMs
    have h4 : Np ((r + 1 : ℕ) : ℝ) M = (M ^ (r + 1)).trace := by
      rw [← spectralSum_pow hMs, Np, eM.sum, eM.sum]
      refine sum_congr rfl fun a _ => ?_
      rw [Real.rpow_natCast, abs_of_nonneg (eM.lam_nonneg hM0 a)]
    rw [← h4]
    refine h3.trans (le_of_eq ?_)
    rw [Np_smul d.ab_symm, abs_of_pos ht, Real.rpow_natCast]
    congr 1
    rw [Np, SD.ab, d.e.spectralSum_fn, d.e.sum]
    exact sum_congr rfl fun a _ => by rw [abs_abs, Real.rpow_natCast]
  have s4 : ∑ a, |cut t (d.e.lam a)| ^ (r + 1) ≤ ε / (C1 * t ^ (r + 1) + 1) * d.pw p + C2 * d.tr := by
    have h3 : d.pw p = ∑ a, |cut t (d.e.lam a)| ^ p := by
      rw [SD.pw, Np, SD.ab, d.e.spectralSum_fn, d.e.sum]
      exact sum_congr rfl fun a _ => by rw [abs_abs]
    rw [h3, SD.tr, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun a _ => H2 _ (abs_nonneg _)
  have s5 := s1 1
  have s6 := s1 (2 * r + 1)
  rw [pow_one] at s5
  have t0 := mul_le_mul_of_nonneg_left (add_le_add s2 s5) hC0
  have t1 := mul_le_mul_of_nonneg_left (add_le_add (s3.trans (mul_le_mul_of_nonneg_left s4 (by positivity))) s6) hC1
  have hpw := d.pw_nonneg p
  have t2 : C1 * (t ^ (r + 1) * (ε / (C1 * t ^ (r + 1) + 1) * d.pw p)) ≤ ε * d.pw p := by
    have : C1 * (t ^ (r + 1) * (ε / (C1 * t ^ (r + 1) + 1) * d.pw p)) =
        C1 * t ^ (r + 1) / (C1 * t ^ (r + 1) + 1) * (ε * d.pw p) := by field_simp
    rw [this]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have b0' := b0.trans t0
  have b1' := b1.trans t1
  simp only [SD.noise]
  linarith

/-- **The sampled Gram matrix is close to its mean**, for the fixed sample size. -/
theorem sm_noise {t p : ℝ} (ht : 0 < t) (hp : 2 < p) :
    Sm t p fun d => sampleMean d.k fun S => Np p (d.gr S - d.ab) := by
  intro ε hε
  obtain ⟨C, hC, H⟩ := noise_bern ht hp (ε := ε / (4 * 4 ^ p)) (by positivity)
  obtain ⟨δ, hδ, hδ'⟩ := exists_small_rpow' (a := p) (δ := ε / (2 * 4 ^ p)) (by linarith) (by positivity)
  obtain ⟨k0, hk0, hk0'⟩ := exists_exc_le (η := min δ (1 / 4)) (lt_min hδ (by norm_num))
  refine ⟨2 * 4 ^ p * C, 1, max k0 16, by positivity, one_pos, fun d hd => ?_⟩
  have hk16 : 16 ≤ d.k := (le_max_right _ _).trans hd.1
  have he := hk0' d.k ((le_max_left _ _).trans hd.1)
  have he1 := he.trans (min_le_left _ _)
  have he2 := he.trans (min_le_right _ _)
  have he0 := exc_pos d.one_le
  set e := exc d.k with hed
  have hkR : (0 : ℝ) < d.k := by exact_mod_cast d.one_le
  have hn0 : (0 : ℝ) < d.n := by exact_mod_cast d.one_le.trans d.le
  have hq0 := d.q_pos
  have hqn : d.q * d.n = d.k := by rw [SD.q, frac]; field_simp
  set u := (1 - e) * d.q with hu
  have hu0 : 0 ≤ u := mul_nonneg (by linarith) hq0.le
  have huq : u ≤ d.q := mul_le_of_le_one_left hq0.le (by linarith)
  have hun : u * d.n = d.k - e * d.k := by rw [hu, mul_assoc, hqn]; ring
  have hsq := exc_sq d.one_le
  have h4 : (4 : ℝ) ≤ √(d.k : ℝ) := by
    rw [show (4 : ℝ) = √16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num]; simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hk16)
  obtain ⟨l, hln, hl1, hl2⟩ := exists_size (n := d.n) (u := u) (w := e * d.k) hu0
    (by linarith [hd.2.1]) (by positivity) (by
      rw [hun, mul_pow, sq (d.k : ℝ), ← mul_assoc, hsq]; nlinarith) (f := fun U => Np p (d.noise u U))
    fun U => Np_nonneg (d.noise_symm u U) p
  rw [hun, abs_le] at hl1
  have hlk : l ≤ d.k := by exact_mod_cast (by linarith [hl1.2] : (l : ℝ) ≤ d.k)
  have hk2 : (d.k : ℝ) ≤ 2 * l := by nlinarith [hl1.1]
  have hl0 : (0 : ℝ) < l := by linarith
  have hl : 1 ≤ l := by exact_mod_cast hl0
  set γ := (d.k : ℝ) / l * (1 - e) - 1 with hγ
  have hγ1 : |γ| ≤ 2 * e := by
    have h5 : γ = (d.k - e * d.k - l) / l := by rw [hγ]; field_simp
    rw [h5, abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
    have h6 : |(d.k : ℝ) - e * d.k - l| ≤ e * d.k := abs_le.2 ⟨by linarith [hl1.2], by linarith [hl1.1]⟩
    nlinarith
  have h5 := d.noise_dom (p := p) (by linarith) hl hlk hk2 (u := u) (γ := γ) (by rw [hu, hγ]; ring)
  have h6 := H d u hu0 huq hd.2.1
  have hpw := d.pw_nonneg p
  have h7 : 2 ^ p * |γ| ^ p ≤ ε / 2 := by
    rw [← Real.mul_rpow (by norm_num) (abs_nonneg _)]
    refine (Real.rpow_le_rpow (by positivity) (by linarith : 2 * |γ| ≤ 4 * δ) (by linarith)).trans ?_
    rw [Real.mul_rpow (by norm_num) hδ.le]
    refine (mul_le_mul_of_nonneg_left hδ' (by positivity)).trans (le_of_eq ?_)
    field_simp
  have h8 := mul_le_mul_of_nonneg_left (hl2.trans (mul_le_mul_of_nonneg_left h6 zero_le_two))
    (by positivity : (0 : ℝ) ≤ 4 ^ p)
  have h9 := mul_le_mul_of_nonneg_right h7 hpw
  have h10 : (4 : ℝ) ^ p * (2 * (ε / (4 * 4 ^ p) * d.pw p + C * d.tr)) =
      ε / 2 * d.pw p + 2 * 4 ^ p * C * d.tr := by
    have : (4 : ℝ) ^ p ≠ 0 := by positivity
    generalize (4 : ℝ) ^ p = w at this ⊢
    field_simp; ring
  rw [h10] at h8
  linarith

end SemicircleCriterionSparseRandomPrincipalSubmatrices

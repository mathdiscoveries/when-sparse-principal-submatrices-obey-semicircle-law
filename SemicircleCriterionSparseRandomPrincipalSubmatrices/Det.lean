/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Coef
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Residual

/-!
# Losses of positive functionals

A loss is built from a positive functional `N` on functions of the rescaled eigenvalue `y`, where the eigenvalue
itself is `a + √q y`. This covers one sample and the mean over all samples. For schedules of bounded loss the
factors are written in normalized form, and a compactness argument bounds their product.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Finset Filter Topology Polynomial

/-- The data of a loss. -/
structure Dat where
  q : ℝ
  a : ℝ
  κ : ℝ
  N : (ℝ → ℝ) →ₗ[ℝ] ℝ

namespace Dat

/-- The eigenvalue at the rescaled point `y`. -/
def lam (D : Dat) (y : ℝ) : ℝ := D.a + √D.q * y

/-- The functional is a mean over points whose eigenvalue lies in `[0,1]`. -/
structure OK (D : Dat) : Prop where
  q_pos : 0 < D.q
  q_le : D.q ≤ 1
  a_pos : 0 < D.a
  a_lt : D.a < 1
  κ_nonneg : 0 ≤ D.κ
  mono : ∀ f g : ℝ → ℝ, (∀ y, 0 ≤ D.lam y → D.lam y ≤ 1 → f y ≤ g y) → D.N f ≤ D.N g
  one : D.N (fun _ => 1) = 1

/-- The loss of a list of steps. -/
def loss (D : Dat) (m : ℕ) (w θ : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Icc 2 (m + 1), w i * D.q ^ (1 - (i : ℤ)) * (D.κ * res θ i 0 ^ 2 + D.N fun y => res θ i (D.lam y) ^ 2)

variable {D : Dat} (h : D.OK)
include h

theorem OK.nonneg {f : ℝ → ℝ} (hf : ∀ y, 0 ≤ D.lam y → D.lam y ≤ 1 → 0 ≤ f y) : 0 ≤ D.N f := by
  have := h.mono 0 f hf
  rwa [map_zero] at this

theorem OK.const (c : ℝ) : D.N (fun _ => c) = c := by
  have h1 : (fun _ : ℝ => c) = c • fun _ => 1 := by ext; simp
  rw [h1, map_smul, h.one, smul_eq_mul, mul_one]

theorem OK.mul (c : ℝ) (f : ℝ → ℝ) : D.N (fun y => c * f y) = c * D.N f := by
  have h1 : (fun y : ℝ => c * f y) = c • f := by ext; simp
  rw [h1, map_smul, smul_eq_mul]

theorem OK.add (f g : ℝ → ℝ) : D.N (fun y => f y + g y) = D.N f + D.N g := by
  have h1 : (fun y : ℝ => f y + g y) = f + g := rfl
  rw [h1, map_add]

theorem OK.term_nonneg (θ : ℕ → ℝ) (i : ℕ) : 0 ≤ D.κ * res θ i 0 ^ 2 + D.N fun y => res θ i (D.lam y) ^ 2 :=
  add_nonneg (mul_nonneg h.κ_nonneg (sq_nonneg _)) (h.nonneg fun _ _ _ => sq_nonneg _)

theorem OK.term_le {m : ℕ} {w θ : ℕ → ℝ} (hw : ∀ i ∈ Icc 2 (m + 1), 0 ≤ w i) {i : ℕ} (hi : i ∈ Icc 2 (m + 1)) :
    w i * D.q ^ (1 - (i : ℤ)) * (D.κ * res θ i 0 ^ 2 + D.N fun y => res θ i (D.lam y) ^ 2) ≤ D.loss m w θ :=
  single_le_sum (f := fun i => w i * D.q ^ (1 - (i : ℤ)) * (D.κ * res θ i 0 ^ 2 + D.N fun y => res θ i (D.lam y) ^ 2))
    (fun i hi => mul_nonneg (mul_nonneg (hw i hi) (zpow_nonneg h.q_pos.le _)) (h.term_nonneg θ i)) hi

theorem OK.loss_nonneg {m : ℕ} {w : ℕ → ℝ} (hw : ∀ i ∈ Icc 2 (m + 1), 0 ≤ w i) (θ : ℕ → ℝ) : 0 ≤ D.loss m w θ :=
  sum_nonneg fun i hi => mul_nonneg (mul_nonneg (hw i hi) (zpow_nonneg h.q_pos.le _)) (h.term_nonneg θ i)

theorem OK.r_pos : 0 < √D.q := Real.sqrt_pos.2 h.q_pos
theorem OK.r_le : √D.q ≤ 1 := Real.sqrt_le_one.2 h.q_le
theorem OK.r_sq : √D.q ^ 2 = D.q := Real.sq_sqrt h.q_pos.le

/-- Both parts of a weighted exit are bounded by the loss. -/
theorem OK.parts {m : ℕ} {w θ : ℕ → ℝ} (hw : ∀ i ∈ Icc 2 (m + 1), 0 ≤ w i) {i : ℕ} (hi : i ∈ Icc 2 (m + 1))
    (hwi : 0 < w i) {K : ℝ} (hK : D.loss m w θ ≤ K) :
    D.κ * D.q * res θ i 0 ^ 2 ≤ K / w i * D.q ^ i ∧ D.N (fun y => res θ i (D.lam y) ^ 2) ≤ K / w i * D.q ^ (i - 1) := by
  have h1 := (h.term_le hw hi (θ := θ)).trans hK
  have hq := h.q_pos
  have hi2 := (mem_Icc.1 hi).1
  have e : D.q ^ (1 - (i : ℤ)) = (D.q ^ (i - 1))⁻¹ := by
    rw [show (1 - (i : ℤ)) = -((i - 1 : ℕ) : ℤ) by push_cast [Nat.cast_sub (by omega : 1 ≤ i)]; ring, zpow_neg, zpow_natCast]
  have hp : 0 < D.q ^ (i - 1) := pow_pos hq _
  rw [e] at h1
  have h2 : D.κ * res θ i 0 ^ 2 + D.N (fun y => res θ i (D.lam y) ^ 2) ≤ K / w i * D.q ^ (i - 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hwi]
    have h3 := mul_le_mul_of_nonneg_right h1 hp.le
    have h4 : w i * (D.q ^ (i - 1))⁻¹ * (D.κ * res θ i 0 ^ 2 + D.N fun y => res θ i (D.lam y) ^ 2) * D.q ^ (i - 1) =
        (D.κ * res θ i 0 ^ 2 + D.N fun y => res θ i (D.lam y) ^ 2) * w i := by field_simp
    rwa [h4] at h3
  have h5 : 0 ≤ D.N fun y => res θ i (D.lam y) ^ 2 := h.nonneg fun _ _ _ => sq_nonneg _
  have h6 : 0 ≤ D.κ * res θ i 0 ^ 2 := mul_nonneg h.κ_nonneg (sq_nonneg _)
  refine ⟨?_, by linarith⟩
  have h7 : D.q ^ i = D.q ^ (i - 1) * D.q := by rw [← pow_succ]; congr 1; omega
  have h8 := mul_le_mul_of_nonneg_right (by linarith : D.κ * res θ i 0 ^ 2 ≤ K / w i * D.q ^ (i - 1)) hq.le
  rw [h7]; linarith

end Dat

/-! ## The limit -/

/-- A continuous cutoff equal to one on the support of the semicircle law. -/
def chi (s y : ℝ) : ℝ := max 0 (min 1 (2 * √s + 1 - |y|))

theorem chi_cont (s : ℝ) : Continuous (chi s) := by unfold chi; fun_prop
theorem chi_nonneg (s y : ℝ) : 0 ≤ chi s y := le_max_left _ _
theorem chi_le_one (s y : ℝ) : chi s y ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem chi_one {s y : ℝ} (h : |y| ≤ 2 * √s) : chi s y = 1 := by
  rw [chi, min_eq_left (by linarith), max_eq_right zero_le_one]
theorem chi_zero {s y : ℝ} (h : 2 * √s + 1 ≤ |y|) : chi s y = 0 := by
  rw [chi, max_eq_left ((min_le_right _ _).trans (by linarith))]

/-- A sequence of data that converges to the semicircle law. -/
structure Lim (D : ℕ → Dat) (α : ℝ) : Prop where
  ok : ∀ j, (D j).OK
  q : Tendsto (fun j => (D j).q) atTop (𝓝 0)
  a : Tendsto (fun j => (D j).a) atTop (𝓝 α)
  κ : Tendsto (fun j => (D j).κ * (D j).q) atTop (𝓝 α)
  T : ∀ u : ℕ, Tendsto (fun j => (D j).N fun y => chi (α * (1 - α)) y * y ^ u) atTop (𝓝 (smom (α * (1 - α)) u))

theorem Lim.comp {D : ℕ → Dat} {α : ℝ} (L : Lim D α) {φ : ℕ → ℕ} (hφ : StrictMono φ) : Lim (fun j => D (φ j)) α :=
  have h := hφ.tendsto_atTop
  ⟨fun j => L.ok _, L.q.comp h, L.a.comp h, L.κ.comp h, fun u => (L.T u).comp h⟩

theorem Lim.r {D : ℕ → Dat} {α : ℝ} (L : Lim D α) : Tendsto (fun j => √(D j).q) atTop (𝓝 0) := by
  have := (Real.continuous_sqrt.tendsto 0).comp L.q
  rwa [Real.sqrt_zero] at this

/-- The square of a nonzero polynomial has a positive integral. -/
theorem semi_sq_pos {s : ℝ} (hs : 0 < s) {P : ℝ[X]} (hP : P ≠ 0) : 0 < ∫ y, P.eval y ^ 2 ∂semicircle s := by
  rw [integral_semicircle hs]
  refine mul_pos (by positivity) (intervalIntegral.integral_pos (by norm_num) ?_ (fun u _ => by positivity) ?_)
  · exact (Continuous.continuousOn (by fun_prop))
  · have hs0 : 0 < 2 * √s := by positivity
    have h1 : ((fun u : ℝ => 2 * √s * u) '' Set.Ioo (-1 : ℝ) 1).Infinite :=
      (Set.Ioo_infinite (by norm_num)).image fun x _ y _ hxy => mul_left_cancel₀ hs0.ne' hxy
    obtain ⟨_, ⟨u, hu, rfl⟩, h2⟩ := h1.exists_notMem_finset P.roots.toFinset
    refine ⟨u, ⟨hu.1.le, hu.2.le⟩, mul_pos (Real.sqrt_pos.2 ?_) ?_⟩
    · nlinarith [hu.1, hu.2]
    · have h3 : P.eval (2 * √s * u) ≠ 0 := fun h => h2 (by rw [Multiset.mem_toFinset, mem_roots hP]; exact h)
      positivity

/-! ## Normalized factors -/

/-- The size of the factor of a step. -/
def sz (D : Dat) (θ : ℝ) : ℝ := max |1 - θ * (1 - D.a)| |θ * √D.q|

theorem factor_eq (D : Dat) (θ y : ℝ) : 1 - θ * (1 - D.lam y) = (1 - θ * (1 - D.a)) + θ * √D.q * y := by
  rw [Dat.lam]; ring

theorem sz_ge {D : Dat} (h : D.OK) (θ : ℝ) : √D.q / 2 ≤ sz D θ := by
  have hr := h.r_pos
  have h1 := le_max_left |1 - θ * (1 - D.a)| |θ * √D.q|
  have h2 := le_max_right |1 - θ * (1 - D.a)| |θ * √D.q|
  change _ ≤ sz D θ at h1
  change _ ≤ sz D θ at h2
  have h3 : √D.q ≤ √D.q * |1 - θ * (1 - D.a)| + |θ * √D.q| * (1 - D.a) := by
    have h4 : √D.q = √D.q * (1 - θ * (1 - D.a)) + θ * √D.q * (1 - D.a) := by ring
    have h5 := abs_add_le (√D.q * (1 - θ * (1 - D.a))) (θ * √D.q * (1 - D.a))
    rw [← h4, abs_mul √D.q, abs_mul (θ * √D.q), abs_of_pos hr, abs_of_pos (by linarith [h.a_lt] : 0 < 1 - D.a)] at h5
    exact h5
  have h6 := mul_le_mul h.r_le h1 (abs_nonneg _) zero_le_one
  have h7 := mul_le_mul_of_nonneg_left h2 (by linarith [h.a_lt] : 0 ≤ 1 - D.a)
  have h8 : (1 - D.a) * sz D θ ≤ sz D θ := by
    have : 0 ≤ sz D θ := (abs_nonneg _).trans h1
    nlinarith [h.a_pos]
  linarith

theorem sz_pos {D : Dat} (h : D.OK) (θ : ℝ) : 0 < sz D θ := (by linarith [h.r_pos] : 0 < √D.q / 2).trans_le (sz_ge h θ)

/-- **The product of the sizes is bounded** along a subsequence, for schedules of bounded loss. -/
theorem prod_sz {D : ℕ → Dat} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (L : Lim D α) {m : ℕ} (hm : 1 ≤ m) {w : ℕ → ℝ}
    (hw : ∀ i ∈ Icc 2 (m + 1), 0 ≤ w i) (hw1 : 0 < w (m + 1)) {θ : ℕ → ℕ → ℝ} {K : ℝ} (hK : ∀ j, (D j).loss m w (θ j) ≤ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
      ∏ b ∈ range (m + 1), sz (D (φ j)) (θ (φ j) b) ≤ C * √(D (φ j)).q ^ m := by
  have hs : 0 < α * (1 - α) := mul_pos hα.1 (by linarith [hα.2])
  set s := α * (1 - α) with hsd
  set u : ℕ → ℕ → ℝ × ℝ := fun j b => ((1 - θ j b * (1 - (D j).a)) / sz (D j) (θ j b),
    θ j b * √(D j).q / sz (D j) (θ j b)) with hu
  have hu1 : ∀ j b, |(u j b).1| ≤ 1 ∧ |(u j b).2| ≤ 1 ∧ max |(u j b).1| |(u j b).2| = 1 := fun j b => by
    have h1 := sz_pos (L.ok j) (θ j b)
    have h2 : |(u j b).1| = |1 - θ j b * (1 - (D j).a)| / sz (D j) (θ j b) := by rw [hu]; simp only [abs_div, abs_of_pos h1]
    have h3 : |(u j b).2| = |θ j b * √(D j).q| / sz (D j) (θ j b) := by rw [hu]; simp only [abs_div, abs_of_pos h1]
    have h4 : max (|1 - θ j b * (1 - (D j).a)| / sz (D j) (θ j b)) (|θ j b * √(D j).q| / sz (D j) (θ j b)) = 1 := by
      rw [max_div_div_right h1.le]; exact div_self h1.ne'
    rw [h2, h3, h4, div_le_one h1, div_le_one h1]
    exact ⟨le_max_left _ _, le_max_right _ _, rfl⟩
  have hK1 : IsCompact (Set.pi Set.univ fun _ : ℕ => Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc.prod isCompact_Icc
  obtain ⟨u0, _, φ, hφ, hlim⟩ := hK1.tendsto_subseq (x := u) fun j b _ =>
    ⟨abs_le.1 (hu1 j b).1, abs_le.1 (hu1 j b).2.1⟩
  have hl : ∀ b, Tendsto (fun j => u (φ j) b) atTop (𝓝 (u0 b)) := fun b => (tendsto_pi_nhds.1 hlim) b
  have hl1 : ∀ b, Tendsto (fun j => (u (φ j) b).1) atTop (𝓝 (u0 b).1) := fun b => (continuous_fst.tendsto _).comp (hl b)
  have hl2 : ∀ b, Tendsto (fun j => (u (φ j) b).2) atTop (𝓝 (u0 b).2) := fun b => (continuous_snd.tendsto _).comp (hl b)
  have hmax : ∀ b, max |(u0 b).1| |(u0 b).2| = 1 := fun b => by
    refine tendsto_nhds_unique ((hl1 b).abs.max (hl2 b).abs) ?_
    simp only [(hu1 _ _).2.2]; exact tendsto_const_nhds
  set P : ℕ → ℝ[X] := fun j => ∏ b ∈ range (m + 1), (C (u (φ j) b).1 + C (u (φ j) b).2 * X) with hP
  set P0 : ℝ[X] := ∏ b ∈ range (m + 1), (C (u0 b).1 + C (u0 b).2 * X) with hP0
  have hPl : CL atTop P P0 := CL.prod _ fun b _ => CL.affine (hl1 b) (hl2 b)
  have hP00 : P0 ≠ 0 := prod_ne_zero_iff.2 fun b _ h0 => by
    have h1 := congrArg (fun p : ℝ[X] => p.coeff 0) h0
    have h2 := congrArg (fun p : ℝ[X] => p.coeff 1) h0
    simp [coeff_X] at h1
    simp [coeff_X, coeff_C] at h2
    have := hmax b
    rw [h1, h2] at this
    simp at this
  have hdeg : ∀ j, (P j ^ 2).natDegree < 2 * (m + 1) + 1 := fun j => by
    refine Nat.lt_succ_of_le (natDegree_pow_le.trans (Nat.mul_le_mul_left 2 ?_))
    refine (natDegree_prod_le _ _).trans ((sum_le_sum fun b _ => ?_).trans (by simp : ∑ _b ∈ range (m + 1), 1 ≤ m + 1))
    rw [add_comm]; exact natDegree_linear_le
  have L' := L.comp hφ
  have hN : Tendsto (fun j => (D (φ j)).N fun y => chi s y * (P j ^ 2).eval y) atTop
      (𝓝 (∫ y, P0.eval y ^ 2 ∂semicircle s)) := by
    have h1 := CL.fun_lim (N := fun j => (D (φ j)).N) (φ := fun _ => chi s) (P := fun j => P j ^ 2) (P0 := P0 ^ 2)
      (by simp only [pow_two]; exact hPl.mul hPl) hdeg (τ := smom s) fun u _ => L'.T u
    rw [← semi_poly' hs (P0 ^ 2)] at h1
    · simpa only [eval_pow] using h1
    · refine Nat.lt_succ_of_le (natDegree_pow_le.trans (Nat.mul_le_mul_left 2 ?_))
      refine (natDegree_prod_le _ _).trans ((sum_le_sum fun b _ => ?_).trans (by simp : ∑ _b ∈ range (m + 1), 1 ≤ m + 1))
      rw [add_comm]; exact natDegree_linear_le
  set c0 := ∫ y, P0.eval y ^ 2 ∂semicircle s with hc0
  have hc0' : 0 < c0 := semi_sq_pos hs hP00
  have hK0 : 0 ≤ K := ((L.ok 0).loss_nonneg hw _).trans (hK 0)
  refine ⟨φ, hφ, √(2 * K / (w (m + 1) * c0)) + 1, by positivity, ?_⟩
  filter_upwards [hN.eventually_const_le (by linarith : c0 / 2 < c0)] with j hj
  have hok := L'.ok j
  set Dj := D (φ j) with hDj
  set th := θ (φ j) with hth
  set Q := ∏ b ∈ range (m + 1), sz Dj (th b) with hQ
  have hQ0 : 0 < Q := prod_pos fun b _ => sz_pos hok _
  have h1 : ∀ y, res th (m + 1) (Dj.lam y) = Q * (P j).eval y := by
    intro y
    rw [res, hQ, hP, eval_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun b _ => ?_
    have h2 := (sz_pos hok (th b)).ne'
    rw [factor_eq]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    show _ = sz Dj (th b) * ((1 - th b * (1 - Dj.a)) / sz Dj (th b) + th b * √Dj.q / sz Dj (th b) * y)
    field_simp
  have h2 := (hok.parts hw (mem_Icc.2 ⟨by omega, le_rfl⟩ : m + 1 ∈ Icc 2 (m + 1)) hw1 (hK (φ j))).2
  have h3 : (fun y => res th (m + 1) (Dj.lam y) ^ 2) = fun y => Q ^ 2 * (P j ^ 2).eval y := by
    ext y; rw [h1, eval_pow]; ring
  change Dj.N (fun y => res th (m + 1) (Dj.lam y) ^ 2) ≤ _ at h2
  rw [h3, hok.mul, add_tsub_cancel_right] at h2
  have h4 : c0 / 2 ≤ Dj.N fun y => (P j ^ 2).eval y := hj.trans (hok.mono _ _ fun y _ _ => by
    rw [eval_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (chi_le_one _ _))
  have h5 : Q ^ 2 * (c0 / 2) ≤ K / w (m + 1) * Dj.q ^ m := (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)).trans h2
  have h6 : Q ^ 2 ≤ 2 * K / (w (m + 1) * c0) * (√Dj.q ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm m, pow_mul, hok.r_sq]
    have h7 : 2 * K / (w (m + 1) * c0) * Dj.q ^ m = K / w (m + 1) * Dj.q ^ m / (c0 / 2) := by field_simp
    rw [h7, le_div_iff₀ (by linarith)]; exact h5
  have hr : 0 < √Dj.q ^ m := pow_pos hok.r_pos _
  have h8 : Q ≤ √(2 * K / (w (m + 1) * c0)) * √Dj.q ^ m := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt (by positivity)]; exact h6
  linarith

end SemicircleCriterionSparseRandomPrincipalSubmatrices

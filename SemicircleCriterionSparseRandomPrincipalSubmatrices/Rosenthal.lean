/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Pad
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Bern
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Trace powers of random sums of rank-one matrices

Upper bounds for the expected trace of a power of `∑_{i ∈ S} v_i v_iᵀ`, with and without centering, for
independent selectors. The induction is on one summand: a power of a rank-one perturbation is expanded by
the last visit to the perturbation, and the moments of the unperturbed matrix are compared by power means.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ## A scalar recursion -/

theorem geom_step (ρ c : ℝ) (N : ℕ) :
    ∑ j ∈ range N, (c * (ρ + c) ^ j) * (c * ρ ^ (N - 1 - j)) = c * ((ρ + c) ^ N - ρ ^ N) := by
  have := (Commute.all (ρ + c) ρ).geom_sum₂_mul N
  rw [add_sub_cancel_left] at this
  rw [← this, sum_mul, mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem rec_bound {β x : ℕ → ℝ} {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ) {L : ℕ}
    (hβ : ∀ s ≤ L, |β s| ≤ c * ρ ^ s) (hx : ∀ N, x N = β N + ∑ j ∈ range N, x j * β (N - 1 - j)) :
    ∀ N ≤ L + 1, |x N - β N| ≤ c * ((ρ + c) ^ N - ρ ^ N) ∧ (N ≤ L → |x N| ≤ c * (ρ + c) ^ N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have h1 : |x N - β N| ≤ c * ((ρ + c) ^ N - ρ ^ N) := by
      rw [hx N, add_sub_cancel_left, ← geom_step]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
      have hj' := mem_range.1 hj
      rw [abs_mul]
      exact mul_le_mul ((ih j hj' (by omega)).2 (by omega)) (hβ _ (by omega)) (abs_nonneg _)
        (mul_nonneg hc (pow_nonneg (add_nonneg hρ hc) _))
    refine ⟨h1, fun hL => ?_⟩
    have h2 := hβ N hL
    calc |x N| = |(x N - β N) + β N| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = _ := by ring

theorem add_pow_le_two (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (N : ℕ) :
    (a + b) ^ N ≤ 2 ^ N * (a ^ N + b ^ N) := by
  have h1 : a + b ≤ 2 * max a b := by
    linarith [le_max_left a b, le_max_right a b]
  calc (a + b) ^ N ≤ (2 * max a b) ^ N := pow_le_pow_left₀ (add_nonneg ha hb) h1 N
    _ = 2 ^ N * max a b ^ N := mul_pow _ _ _
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases max_choice a b with h | h <;> rw [h]
      · linarith [pow_nonneg hb N]
      · linarith [pow_nonneg ha N]

theorem pow_sub_pow_le (ρ c : ℝ) (hρ : 0 ≤ ρ) (hc : 0 ≤ c) (N : ℕ) :
    (ρ + c) ^ (N + 1) - ρ ^ (N + 1) ≤ (N + 1) * c * (ρ + c) ^ N := by
  have := (Commute.all (ρ + c) ρ).geom_sum₂_mul (N + 1)
  rw [add_sub_cancel_left] at this
  rw [← this]
  have h : ∑ i ∈ range (N + 1), (ρ + c) ^ i * ρ ^ (N + 1 - 1 - i) ≤
      ∑ i ∈ range (N + 1), (ρ + c) ^ N := by
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.1 hi
    calc (ρ + c) ^ i * ρ ^ (N + 1 - 1 - i) ≤ (ρ + c) ^ i * (ρ + c) ^ (N + 1 - 1 - i) := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ (by linarith) _) ?_
          exact pow_nonneg (add_nonneg hρ hc) _
      _ = _ := by rw [← pow_add]; congr 1; omega
  rw [sum_const, card_range, nsmul_eq_mul] at h
  push_cast at h
  calc _ ≤ (N + 1) * (ρ + c) ^ N * c := mul_le_mul_of_nonneg_right h hc
    _ = _ := by ring

/-- Power means: a radius `ρ` that matches the moment of order `L` dominates all lower moments. -/
theorem exists_radius {w y : ι → ℝ} (hw : ∀ a, 0 ≤ w a) (hy : ∀ a, 0 ≤ y a) (L : ℕ) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ (∑ a, w a) * ρ ^ L = ∑ a, w a * y a ^ L ∧
      ∀ s ≤ L, ∑ a, w a * y a ^ s ≤ (∑ a, w a) * ρ ^ s := by
  set c := ∑ a, w a with hc
  have hc0 : 0 ≤ c := sum_nonneg fun a _ => hw a
  rcases hc0.eq_or_lt with h | h
  · have hz : ∀ a, w a = 0 := fun a =>
      (sum_eq_zero_iff_of_nonneg fun a _ => hw a).1 h.symm a (mem_univ a)
    exact ⟨0, le_rfl, by simp [← h, hz], fun s _ => by simp [hz, ← h]⟩
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · refine ⟨0, le_rfl, by simp [hc], fun s hs => ?_⟩
    rw [Nat.le_zero.1 hs]; simp [hc]
  set m := ∑ a, w a / c * y a ^ L with hm
  have hm0 : 0 ≤ m := sum_nonneg fun a _ => mul_nonneg (div_nonneg (hw a) hc0) (pow_nonneg (hy a) _)
  have hmc : c * m = ∑ a, w a * y a ^ L := by
    rw [hm, mul_sum]; exact sum_congr rfl fun a _ => by field_simp
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  refine ⟨m ^ (L : ℝ)⁻¹, by positivity, ?_, fun s hs => ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hm0, inv_mul_cancel₀ hL'.ne', Real.rpow_one, hmc]
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · simp [hc]
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs0
  have hr : (1 : ℝ) ≤ L / s := by rw [le_div_iff₀ hs', one_mul]; exact_mod_cast hs
  have h1 := Real.rpow_arith_mean_le_arith_mean_rpow univ (fun a => w a / c) (fun a => y a ^ s)
    (fun a _ => div_nonneg (hw a) hc0) (by rw [← sum_div, div_self h.ne'])
    (fun a _ => pow_nonneg (hy a) s) hr
  have h2 : ∑ a, w a / c * (y a ^ s) ^ ((L : ℝ) / s) = m := by
    refine sum_congr rfl fun a _ => ?_
    rw [← Real.rpow_natCast (y a) s, ← Real.rpow_mul (hy a), mul_div_cancel₀ _ hs'.ne',
      Real.rpow_natCast]
  rw [h2] at h1
  have h3 : 0 ≤ ∑ a, w a / c * y a ^ s :=
    sum_nonneg fun a _ => mul_nonneg (div_nonneg (hw a) hc0) (pow_nonneg (hy a) _)
  have h4 : ∑ a, w a / c * y a ^ s ≤ m ^ ((s : ℝ) / L) := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg h3 _) h1 (by positivity : (0 : ℝ) ≤ s / L)
    rwa [← Real.rpow_mul h3, div_mul_div_cancel₀ hs'.ne', div_self hL'.ne', Real.rpow_one] at this
  have h5 : (m ^ (L : ℝ)⁻¹) ^ s = m ^ ((s : ℝ) / L) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0]; congr 1; ring
  rw [h5]
  calc ∑ a, w a * y a ^ s = c * ∑ a, w a / c * y a ^ s := by
        rw [mul_sum]; exact sum_congr rfl fun a _ => by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hc0

/-! ## Rank-one perturbations -/

theorem Eig.quad_pow {T : Matrix ι ι ℝ} (e : Eig T) (m : ℕ) (x : ι → ℝ) :
    quad (T ^ m) x = ∑ a, (e.u a ⬝ᵥ x) ^ 2 * e.lam a ^ m := by
  have : T ^ m = e.fn fun y => y ^ m := by
    ext i j; rw [e.pow]; rfl
  rw [this, e.quad_fn]

theorem quad_pow_even_nonneg {T : Matrix ι ι ℝ} (hT : T.IsSymm) (m : ℕ) (x : ι → ℝ) :
    0 ≤ quad (T ^ (2 * m)) x := by
  obtain ⟨e⟩ := exists_eig hT
  rw [e.quad_pow]
  exact sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (by rw [pow_mul]; positivity)

theorem quad_pow_nonneg {T : Matrix ι ι ℝ} (hT : T.IsSymm) (h : ∀ x, 0 ≤ quad T x) (m : ℕ)
    (x : ι → ℝ) : 0 ≤ quad (T ^ m) x := by
  obtain ⟨e⟩ := exists_eig hT
  rw [e.quad_pow]
  exact sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (pow_nonneg (e.lam_nonneg h a) _)

/-- The moments of `M` at the vector `v` have a common radius. -/
theorem quad_radius {M : Matrix ι ι ℝ} (hM : M.IsSymm) (v : ι → ℝ) (L : ℕ)
    (hL : Even L ∨ ∀ x, 0 ≤ quad M x) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ (v ⬝ᵥ v) * ρ ^ L = quad (M ^ L) v ∧
      ∀ s ≤ L, |quad (M ^ s) v| ≤ (v ⬝ᵥ v) * ρ ^ s := by
  obtain ⟨e⟩ := exists_eig hM
  obtain ⟨ρ, h0, h1, h2⟩ := exists_radius (w := fun a => (e.u a ⬝ᵥ v) ^ 2) (y := fun a => |e.lam a|)
    (fun a => sq_nonneg _) (fun a => abs_nonneg _) L
  rw [e.parseval] at h1 h2
  refine ⟨ρ, h0, ?_, fun s hs => ?_⟩
  · rw [h1, e.quad_pow]
    refine sum_congr rfl fun a _ => ?_
    rcases hL with hL | hL
    · rw [hL.pow_abs]
    · rw [abs_of_nonneg (e.lam_nonneg hL a)]
  · refine le_trans ?_ (h2 s hs)
    rw [e.quad_pow]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_pow]

/-- The rank-one matrix `v vᵀ`. -/
def rk1 (v : κ → ℝ) : Matrix κ κ ℝ := Matrix.of fun a b => v a * v b

theorem quad_mul_rk1_mul (A B : Matrix κ κ ℝ) (v : κ → ℝ) :
    quad (A * rk1 v * B) v = quad A v * quad B v := by
  have h1 : ∀ x, rk1 v *ᵥ x = (v ⬝ᵥ x) • v := by
    intro x; ext a
    simp only [rk1, mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
    exact sum_congr rfl fun b _ => by ring
  rw [quad_eq_dot, ← mulVec_mulVec, ← mulVec_mulVec, h1, mulVec_smul, dotProduct_smul, smul_eq_mul,
    quad_eq_dot, quad_eq_dot, mul_comm]

theorem add_rk1_pow (M : Matrix κ κ ℝ) (v : κ → ℝ) (N : ℕ) : (M + rk1 v) ^ N =
    M ^ N + ∑ j ∈ range N, (M + rk1 v) ^ j * rk1 v * M ^ (N - 1 - j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, mul_add]
    conv_lhs => rw [ih]
    rw [add_mul, ← pow_succ, sum_range_succ, add_tsub_cancel_right, Nat.sub_self, pow_zero, mul_one,
      sum_mul, ← ih, add_assoc]
    congr 2
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    rw [Matrix.mul_assoc _ (M ^ _) M, ← pow_succ]
    congr 2; omega

theorem isSymm_pow {M : Matrix κ κ ℝ} (hM : M.IsSymm) (N : ℕ) : (M ^ N).IsSymm := by
  rw [Matrix.IsSymm, transpose_pow, hM.eq]

theorem quad_rk1_rec (M : Matrix κ κ ℝ) (v : κ → ℝ) (N : ℕ) :
    quad ((M + rk1 v) ^ N) v = quad (M ^ N) v +
      ∑ j ∈ range N, quad ((M + rk1 v) ^ j) v * quad (M ^ (N - 1 - j)) v := by
  conv_lhs => rw [add_rk1_pow]
  rw [quad_add, quad_sum]
  congr 1
  exact sum_congr rfl fun j _ =>
    quad_mul_rk1_mul _ _ v

/-- One summand is added to a positive semidefinite matrix. -/
theorem quad_rk1_psd {M : Matrix κ κ ℝ} (hM : M.IsSymm) (h0 : ∀ x, 0 ≤ quad M x) (v : κ → ℝ)
    (N : ℕ) : quad ((M + rk1 v) ^ N) v ≤ 2 ^ N * (quad (M ^ N) v + (v ⬝ᵥ v) ^ (N + 1)) := by
  have hc : 0 ≤ v ⬝ᵥ v := sum_nonneg fun i _ => mul_self_nonneg _
  obtain ⟨ρ, hρ, h1, h2⟩ := quad_radius hM v N (Or.inr h0)
  have := (rec_bound hc hρ h2 (quad_rk1_rec M v) N (by omega)).2 le_rfl
  refine ((le_abs_self _).trans this).trans ?_
  calc _ ≤ v ⬝ᵥ v * (2 ^ N * (ρ ^ N + (v ⬝ᵥ v) ^ N)) :=
        mul_le_mul_of_nonneg_left (add_pow_le_two _ _ hρ hc N) hc
    _ = _ := by rw [← h1]; ring

/-- One summand is added to a symmetric matrix: the change of an odd power. -/
theorem quad_rk1_odd {M : Matrix κ κ ℝ} (hM : M.IsSymm) (v : κ → ℝ) (r : ℕ) :
    |quad ((M + rk1 v) ^ (2 * r + 1)) v - quad (M ^ (2 * r + 1)) v| ≤
      (2 * r + 1) * 2 ^ (2 * r) * ((v ⬝ᵥ v) * quad (M ^ (2 * r)) v + (v ⬝ᵥ v) ^ (2 * r + 2)) := by
  have hc : 0 ≤ v ⬝ᵥ v := sum_nonneg fun i _ => mul_self_nonneg _
  obtain ⟨ρ, hρ, h1, h2⟩ := quad_radius hM v (2 * r) (Or.inl (even_two_mul r))
  have := (rec_bound hc hρ h2 (quad_rk1_rec M v) (2 * r + 1) le_rfl).1
  refine this.trans ?_
  have h3 := pow_sub_pow_le ρ _ hρ hc (2 * r)
  have h4 := add_pow_le_two _ _ hρ hc (2 * r)
  push_cast at h3
  calc _ ≤ v ⬝ᵥ v * ((2 * r + 1) * (v ⬝ᵥ v) * (2 ^ (2 * r) * (ρ ^ (2 * r) + (v ⬝ᵥ v) ^ (2 * r)))) :=
        mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))) hc
    _ = _ := by rw [← h1]; ring

/-! ## Weighted sums of rank-one matrices -/

/-- `∑_i c_i v_i v_iᵀ`. -/
def gramw (c : ι → ℝ) (v : ι → κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun a b => ∑ i, c i * (v i a * v i b)

theorem gramw_symm (c : ι → ℝ) (v : ι → κ → ℝ) : (gramw c v).IsSymm := by
  ext a b
  simp only [gramw, transpose_apply, Matrix.of_apply]
  exact sum_congr rfl fun i _ => by ring

theorem trace_gramw_mul (c : ι → ℝ) (v : ι → κ → ℝ) (M : Matrix κ κ ℝ) :
    (gramw c v * M).trace = ∑ i, c i * quad M (v i) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, gramw, Matrix.of_apply, sum_mul, quad,
    mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset κ)) (t := (univ : Finset ι))]
  refine sum_congr rfl fun i _ => ?_
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem quad_gramw (c : ι → ℝ) (v : ι → κ → ℝ) (x : κ → ℝ) :
    quad (gramw c v) x = ∑ i, c i * (v i ⬝ᵥ x) ^ 2 := by
  have : ∀ i, c i * (v i ⬝ᵥ x) ^ 2 = ∑ a, ∑ b, x a * (c i * (v i a * v i b)) * x b := by
    intro i
    rw [sq, dotProduct, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by ring
  simp only [this, quad, gramw, Matrix.of_apply, mul_sum, sum_mul]
  rw [sum_comm (s := (univ : Finset ι))]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]

theorem quad_gramw_nonneg {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (v : ι → κ → ℝ) (x : κ → ℝ) :
    0 ≤ quad (gramw c v) x := by
  rw [quad_gramw]; exact sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)

theorem gramw_smul (t : ℝ) (c : ι → ℝ) (v : ι → κ → ℝ) :
    t • gramw c v = gramw (fun i => t * c i) v := by
  ext a b
  simp only [gramw, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem gramw_add (c c' : ι → ℝ) (v : ι → κ → ℝ) :
    gramw c v + gramw c' v = gramw (fun i => c i + c' i) v := by
  ext a b
  simp only [gramw, Matrix.add_apply, Matrix.of_apply, ← sum_add_distrib, add_mul]

theorem gramw_sub (c c' : ι → ℝ) (v : ι → κ → ℝ) :
    gramw c v - gramw c' v = gramw (fun i => c i - c' i) v := by
  ext a b
  simp only [gramw, Matrix.sub_apply, Matrix.of_apply, ← sum_sub_distrib, sub_mul]

/-- The indicator of membership in `S`. -/
def ind (S : Finset ι) (i : ι) : ℝ := if i ∈ S then 1 else 0

theorem ind_nonneg (S : Finset ι) (i : ι) : 0 ≤ ind S i := by rw [ind]; split_ifs <;> simp

theorem gramw_insert (S : Finset ι) (c : ι → ℝ) (v : ι → κ → ℝ) (i : ι) :
    gramw (fun l => ind (insert i S) l - c l) v =
      gramw (fun l => ind (S.erase i) l - c l) v + rk1 (v i) := by
  ext a b
  simp only [gramw, Matrix.add_apply, Matrix.of_apply, rk1]
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase (a := i) _ (fun l =>
    (ind (S.erase i) l - c l) * (v l a * v l b)) (mem_univ i)]
  have : ∑ l ∈ univ.erase i, (ind (insert i S) l - c l) * (v l a * v l b) =
      ∑ l ∈ univ.erase i, (ind (S.erase i) l - c l) * (v l a * v l b) := by
    refine sum_congr rfl fun l hl => ?_
    have := (mem_erase.1 hl).1
    simp [ind, this]
  rw [this]
  simp only [ind, mem_insert_self, ite_true, notMem_erase, ite_false]
  ring

/-! ## Young's inequality for traces -/

theorem young_pow {x y ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hε : 0 < ε) (r : ℕ) :
    x * y ^ r ≤ ε * y ^ (r + 1) + ε⁻¹ ^ r * x ^ (r + 1) := by
  rcases le_total x (ε * y) with h | h
  · have h1 := mul_le_mul_of_nonneg_right h (pow_nonneg hy r)
    have h2 : 0 ≤ ε⁻¹ ^ r * x ^ (r + 1) := by positivity
    calc x * y ^ r ≤ ε * y * y ^ r := h1
      _ = ε * y ^ (r + 1) := by ring
      _ ≤ _ := by linarith
  · have h1 : y ≤ ε⁻¹ * x := by rw [le_inv_mul_iff₀ hε]; exact h
    have h2 : 0 ≤ ε * y ^ (r + 1) := by positivity
    calc x * y ^ r ≤ x * (ε⁻¹ * x) ^ r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h1 r) hx
      _ = ε⁻¹ ^ r * x ^ (r + 1) := by rw [mul_pow]; ring
      _ ≤ _ := by linarith

theorem trace_young {A G : Matrix κ κ ℝ} (hA : A.IsSymm) (hG : G.IsSymm) (hA0 : ∀ x, 0 ≤ quad A x)
    (hG0 : ∀ x, 0 ≤ quad G x) {ε : ℝ} (hε : 0 < ε) (r : ℕ) :
    (A * G ^ r).trace ≤ ε * (G ^ (r + 1)).trace + ε⁻¹ ^ r * (A ^ (r + 1)).trace := by
  obtain ⟨x, y, w, hw, h1, h2, hx, hy, ht, -⟩ := exists_overlap hA hG
  obtain ⟨e⟩ := exists_eig hA
  obtain ⟨e'⟩ := exists_eig hG
  have hx0 : ∀ a, 0 ≤ x a := by
    intro a
    have h3 := hx fun t => if t < 0 then 1 else 0
    rw [e.sum, sum_eq_zero fun a _ => by simp [e.lam_nonneg hA0 a]] at h3
    have := (sum_eq_zero_iff_of_nonneg (fun a _ => by split_ifs <;> simp)).1 h3.symm a (mem_univ a)
    by_contra hcon
    simp [not_le.1 hcon] at this
  have hy0 : ∀ a, 0 ≤ y a := by
    intro a
    have h3 := hy fun t => if t < 0 then 1 else 0
    rw [e'.sum, sum_eq_zero fun a _ => by simp [e'.lam_nonneg hG0 a]] at h3
    have := (sum_eq_zero_iff_of_nonneg (fun a _ => by split_ifs <;> simp)).1 h3.symm a (mem_univ a)
    by_contra hcon
    simp [not_le.1 hcon] at this
  have h3 := ht 1 r
  rw [pow_one] at h3
  rw [h3, ← spectralSum_pow hA, ← spectralSum_pow hG, hx, hy]
  calc ∑ a, ∑ b, w a b * (x a ^ 1 * y b ^ r)
      ≤ ∑ a, ∑ b, (ε * (w a b * y b ^ (r + 1)) + ε⁻¹ ^ r * (w a b * x a ^ (r + 1))) := by
        refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
        have := mul_le_mul_of_nonneg_left (young_pow (hx0 a) (hy0 b) hε r) (hw a b)
        rw [pow_one]; linarith
    _ = _ := by
        simp only [sum_add_distrib, ← mul_sum]
        rw [sum_comm]
        simp only [← sum_mul, h1, h2, one_mul]

/-! ## Expected trace powers -/

theorem bern_erase_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) (i : ι) {f : Finset ι → ℝ}
    (hf : ∀ S, 0 ≤ f S) : bern u (fun S => f (S.erase i)) ≤ 2 * bern u f := by
  have h2 := bern_notMem u i f
  have h3 : bern u (fun S => if i ∈ S then 0 else f S) ≤ bern u f :=
    bern_mono h0 (by linarith) fun S => by split_ifs; exacts [hf S, le_rfl]
  have h4 : 0 ≤ bern u fun S => f (S.erase i) := bern_nonneg h0 (by linarith) fun S => hf _
  nlinarith

theorem trace_gramw_pow (c : ι → ℝ) (v : ι → κ → ℝ) (r : ℕ) :
    (gramw c v ^ (r + 1)).trace = ∑ i, c i * quad (gramw c v ^ r) (v i) := by
  rw [pow_succ', trace_gramw_mul]

/-- The positive case: the expected trace of `(∑_{i ∈ S} v_i v_iᵀ)^(r+1)`. -/
theorem rosenthal_psd (r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (u : ℝ), 0 ≤ u → u ≤ 1 / 2 → ∀ v : ι → κ → ℝ,
    bern u (fun S => (gramw (ind S) v ^ (r + 1)).trace) ≤
      C * ((gramw (fun _ => u) v ^ (r + 1)).trace + u * ∑ i, (v i ⬝ᵥ v i) ^ (r + 1)) := by
  set K : ℝ := 2 ^ (r + 1) with hK
  have hK0 : 0 < K := by positivity
  set ε : ℝ := (2 * K)⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨2 * K * ε⁻¹ ^ r + 2 * K, by positivity, fun ι κ _ _ _ _ u h0 h1 v => ?_⟩
  have h1' : u ≤ 1 := by linarith
  have hpsd : ∀ S : Finset ι, ∀ x, 0 ≤ quad (gramw (ind S) v) x := fun S x =>
    quad_gramw_nonneg (ind_nonneg S) v x
  have hins : ∀ (S : Finset ι) i, gramw (ind (insert i S)) v = gramw (ind (S.erase i)) v + rk1 (v i) := by
    intro S i
    simpa using gramw_insert S (fun _ => 0) v i
  have hn : ∀ i, 0 ≤ (v i ⬝ᵥ v i) ^ (r + 1) := fun i =>
    pow_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) _
  have e1 : bern u (fun S => (gramw (ind S) v ^ (r + 1)).trace) =
      u * ∑ i, bern u fun S => quad (gramw (ind (insert i S)) v ^ r) (v i) := by
    rw [← bern_sum_mem u fun i S => quad (gramw (ind S) v ^ r) (v i)]
    congr 1; ext S
    rw [trace_gramw_pow]
    simp [ind, sum_ite_mem]
  have e2 : ∀ i, bern u (fun S => quad (gramw (ind (insert i S)) v ^ r) (v i)) ≤
      K * bern u (fun S => quad (gramw (ind S) v ^ r) (v i)) + K * (v i ⬝ᵥ v i) ^ (r + 1) := by
    intro i
    have a1 : bern u (fun S => quad (gramw (ind (insert i S)) v ^ r) (v i)) ≤
        bern u fun S => 2 ^ r * quad (gramw (ind (S.erase i)) v ^ r) (v i) +
          2 ^ r * (v i ⬝ᵥ v i) ^ (r + 1) := by
      refine bern_mono h0 h1' fun S => ?_
      rw [hins, ← mul_add]
      exact quad_rk1_psd (gramw_symm _ _) (hpsd _) _ _
    rw [bern_add, bern_const, bern_mul_left] at a1
    have a2 := bern_erase_le h0 h1 i (f := fun S => quad (gramw (ind S) v ^ r) (v i))
      fun S => quad_pow_nonneg (gramw_symm _ _) (hpsd S) r _
    have a3 : (0 : ℝ) < 2 ^ r := by positivity
    have a4 := mul_le_mul_of_nonneg_left a2 a3.le
    have a5 : K = 2 * 2 ^ r := by rw [hK, pow_succ]; ring
    rw [a5]
    nlinarith [mul_nonneg a3.le (hn i)]
  have e3 : ∀ S : Finset ι, ∑ i, u * quad (gramw (ind S) v ^ r) (v i) ≤
      ε * (gramw (ind S) v ^ (r + 1)).trace + ε⁻¹ ^ r * (gramw (fun _ => u) v ^ (r + 1)).trace := by
    intro S
    rw [← trace_gramw_mul]
    exact trace_young (gramw_symm _ _) (gramw_symm _ _) (quad_gramw_nonneg (fun _ => h0) v) (hpsd S)
      hε0 r
  have e4 := bern_mono h0 h1' e3
  rw [bern_add, bern_mul_left, bern_const, bern_sum] at e4
  simp only [bern_mul_left] at e4
  set X := bern u (fun S => (gramw (ind S) v ^ (r + 1)).trace) with hX
  set Y := (gramw (fun _ => u) v ^ (r + 1)).trace with hY
  have hY0 : 0 ≤ Y := by
    rw [hY, trace_gramw_pow]
    exact sum_nonneg fun i _ => mul_nonneg h0
      (quad_pow_nonneg (gramw_symm _ _) (quad_gramw_nonneg (fun _ => h0) v) r _)
  have e5 : X ≤ K * ∑ i, u * bern u (fun S => quad (gramw (ind S) v ^ r) (v i)) +
      K * (u * ∑ i, (v i ⬝ᵥ v i) ^ (r + 1)) := by
    rw [e1]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => e2 i) h0).trans_eq ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]; ring
  have e6 := mul_le_mul_of_nonneg_left e4 hK0.le
  have e7 : K * ε = 1 / 2 := by rw [hε]; field_simp
  have hZ : 0 ≤ u * ∑ i, (v i ⬝ᵥ v i) ^ (r + 1) := mul_nonneg h0 (sum_nonneg fun i _ => hn i)
  set Z := u * ∑ i, (v i ⬝ᵥ v i) ^ (r + 1) with hZ'
  have e8 : K * (ε * X + ε⁻¹ ^ r * Y) = 1 / 2 * X + K * ε⁻¹ ^ r * Y := by rw [mul_add, ← mul_assoc, e7]; ring
  rw [e8] at e6
  have e9 : X ≤ 2 * K * ε⁻¹ ^ r * Y + 2 * K * Z := by linarith
  have : 0 ≤ K * ε⁻¹ ^ r * Z := by positivity
  have : 0 ≤ K * Y := by positivity
  nlinarith

/-- The centered case: the expected trace of `(∑_{i ∈ S} v_i v_iᵀ - u ∑_i v_i v_iᵀ)^(2r+2)`. -/
theorem rosenthal_centered (r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (u : ℝ), 0 ≤ u → u ≤ 1 / 2 → ∀ v : ι → κ → ℝ,
    bern u (fun S => (gramw (fun i => ind S i - u) v ^ (2 * r + 2)).trace) ≤
      C * ((gramw (fun i => u * (v i ⬝ᵥ v i)) v ^ (r + 1)).trace +
        u * ∑ i, (v i ⬝ᵥ v i) ^ (2 * r + 2)) := by
  set K : ℝ := 2 * ((2 * r + 1) * 2 ^ (2 * r)) with hK
  have hK0 : 0 < K := by positivity
  set ε : ℝ := (2 * K)⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨2 * K * ε⁻¹ ^ r + 2 * K, by positivity, fun ι κ _ _ _ _ u h0 h1 v => ?_⟩
  have h1' : u ≤ 1 := by linarith
  have hc : ∀ i, 0 ≤ v i ⬝ᵥ v i := fun i => sum_nonneg fun _ _ => mul_self_nonneg _
  set D : Finset ι → Matrix κ κ ℝ := fun S => gramw (fun i => ind S i - u) v with hD
  have hDs : ∀ S, (D S).IsSymm := fun S => gramw_symm _ _
  have hins : ∀ (S : Finset ι) i, D (insert i S) = D (S.erase i) + rk1 (v i) := fun S i =>
    gramw_insert S (fun _ => u) v i
  have e1 : bern u (fun S => (D S ^ (2 * r + 2)).trace) =
      ∑ i, u * (1 - u) * bern u fun S =>
        (quad (D (insert i S) ^ (2 * r + 1)) (v i) - quad (D (S.erase i) ^ (2 * r + 1)) (v i)) := by
    have : ∀ S, (D S ^ (2 * r + 2)).trace = ∑ i, (ind S i - u) * quad (D S ^ (2 * r + 1)) (v i) :=
      fun S => trace_gramw_pow _ _ _
    simp only [this]
    rw [bern_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [bern_split u i, bern_sub]
    simp only [ind, mem_insert_self, ite_true, notMem_erase, ite_false, bern_mul_left]
    ring
  have e2 : ∀ i, u * (1 - u) * bern u (fun S =>
        (quad (D (insert i S) ^ (2 * r + 1)) (v i) - quad (D (S.erase i) ^ (2 * r + 1)) (v i))) ≤
      K * (u * (v i ⬝ᵥ v i) * bern u (fun S => quad (D S ^ (2 * r)) (v i))) +
        K * (u * (v i ⬝ᵥ v i) ^ (2 * r + 2)) := by
    intro i
    set c := v i ⬝ᵥ v i
    have a1 : bern u (fun S =>
        (quad (D (insert i S) ^ (2 * r + 1)) (v i) - quad (D (S.erase i) ^ (2 * r + 1)) (v i))) ≤
        bern u fun S => ((2 * r + 1) * 2 ^ (2 * r) * c) * quad (D (S.erase i) ^ (2 * r)) (v i) +
          (2 * r + 1) * 2 ^ (2 * r) * c ^ (2 * r + 2) := by
      refine bern_mono h0 h1' fun S => ?_
      rw [hins]
      refine (le_abs_self _).trans ((quad_rk1_odd (hDs _) (v i) r).trans_eq ?_)
      ring
    rw [bern_add, bern_const, bern_mul_left] at a1
    have a2 := bern_erase_le h0 h1 i (f := fun S => quad (D S ^ (2 * r)) (v i))
      fun S => quad_pow_even_nonneg (hDs S) r _
    have a3 : 0 ≤ bern u fun S => quad (D S ^ (2 * r)) (v i) :=
      bern_nonneg h0 h1' fun S => quad_pow_even_nonneg (hDs S) r _
    have hci : 0 ≤ c := hc i
    set F := bern u fun S => quad (D S ^ (2 * r)) (v i)
    set k : ℝ := (2 * r + 1) * 2 ^ (2 * r) with hk
    have hk0 : 0 ≤ k := by positivity
    have a4 : k * c * bern u (fun S => quad (D (S.erase i) ^ (2 * r)) (v i)) ≤ k * c * (2 * F) :=
      mul_le_mul_of_nonneg_left a2 (by positivity)
    have a5 : 0 ≤ k * c * (2 * F) + k * c ^ (2 * r + 2) := by positivity
    calc _ ≤ u * (1 - u) * (k * c * (2 * F) + k * c ^ (2 * r + 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg h0 (by linarith))
      _ ≤ u * 1 * (k * c * (2 * F) + k * c ^ (2 * r + 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ a5
          exact mul_le_mul_of_nonneg_left (by linarith) h0
      _ ≤ _ := by
          rw [hK]
          have : 0 ≤ u * (k * c ^ (2 * r + 2)) := by positivity
          nlinarith
  have hsq : ∀ S, D S ^ (2 * r) = (D S * D S) ^ r := fun S => by rw [pow_mul, sq]
  have hsq' : ∀ S, D S ^ (2 * r + 2) = (D S * D S) ^ (r + 1) := fun S => by
    rw [show 2 * r + 2 = 2 * (r + 1) by ring, pow_mul, sq]
  have hq : ∀ S x, 0 ≤ quad (D S * D S) x := fun S x => by
    have := quad_pow_even_nonneg (hDs S) 1 x
    rwa [mul_one, sq] at this
  have e3 : ∀ S : Finset ι, ∑ i, u * (v i ⬝ᵥ v i) * quad (D S ^ (2 * r)) (v i) ≤
      ε * (D S ^ (2 * r + 2)).trace +
        ε⁻¹ ^ r * (gramw (fun i => u * (v i ⬝ᵥ v i)) v ^ (r + 1)).trace := by
    intro S
    rw [← trace_gramw_mul, hsq, hsq']
    exact trace_young (gramw_symm _ _) (mul_self_symm (hDs S))
      (quad_gramw_nonneg (fun i => mul_nonneg h0 (hc i)) v) (hq S) hε0 r
  have e4 := bern_mono h0 h1' e3
  rw [bern_add, bern_mul_left, bern_const, bern_sum] at e4
  simp only [bern_mul_left] at e4
  set X := bern u (fun S => (D S ^ (2 * r + 2)).trace) with hX
  set Y := (gramw (fun i => u * (v i ⬝ᵥ v i)) v ^ (r + 1)).trace with hY
  have hY0 : 0 ≤ Y := by
    rw [hY, trace_gramw_pow]
    exact sum_nonneg fun i _ => mul_nonneg (mul_nonneg h0 (hc i)) (quad_pow_nonneg (gramw_symm _ _)
      (quad_gramw_nonneg (fun i => mul_nonneg h0 (hc i)) v) r _)
  have e5 : X ≤ K * ∑ i, u * (v i ⬝ᵥ v i) * bern u (fun S => quad (D S ^ (2 * r)) (v i)) +
      K * (u * ∑ i, (v i ⬝ᵥ v i) ^ (2 * r + 2)) := by
    rw [e1]
    refine (sum_le_sum fun i _ => e2 i).trans_eq ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have e6 := mul_le_mul_of_nonneg_left e4 hK0.le
  have e7 : K * ε = 1 / 2 := by rw [hε]; field_simp
  have hZ : 0 ≤ u * ∑ i, (v i ⬝ᵥ v i) ^ (2 * r + 2) :=
    mul_nonneg h0 (sum_nonneg fun i _ => pow_nonneg (hc i) _)
  set Z := u * ∑ i, (v i ⬝ᵥ v i) ^ (2 * r + 2) with hZ'
  have e8 : K * (ε * X + ε⁻¹ ^ r * Y) = 1 / 2 * X + K * ε⁻¹ ^ r * Y := by
    rw [mul_add, ← mul_assoc, e7]; ring
  rw [e8] at e6
  have e9 : X ≤ 2 * K * ε⁻¹ ^ r * Y + 2 * K * Z := by linarith
  have : 0 ≤ K * ε⁻¹ ^ r * Z := by positivity
  have : 0 ≤ K * Y := by positivity
  nlinarith

end SemicircleCriterionSparseRandomPrincipalSubmatrices

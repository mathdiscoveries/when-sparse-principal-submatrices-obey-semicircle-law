/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Edges
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.SepMean

/-!
# No marked pair in a sample of fixed size

Each pair `i < l` is marked independently with a probability `z i l`. If the neighbors of every pair are rare at the
sampling rate, the probability that a uniform `k`-sample contains no marked pair is close to `exp (-q² ∑_{i<l} z i l)`.
This file has the upper bound `edges_up` and the lower bound `edges_lo`. `EntryLap.lean` uses them to show that, for
`p > 2`, a fixed `t > 0` and under (R), (E), (F) and bounded row energies,
`E exp (-t Z) - exp (-q² ∑_{i<l} (1 - exp (-2 t |C_il|^p / k)))` tends to zero for `Z = Z_p(S)`. There the entries above a
slow level form a graph of small degree, and the others have a vanishing mean sum.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Finset Filter Topology Matrix

/-- The pairs `i < l`. -/
def upper (n : ℕ) : Finset (Fin n × Fin n) := univ.filter fun e => e.1 < e.2

theorem sum_upper {n : ℕ} (f : Fin n → Fin n → ℝ) :
    ∑ e ∈ upper n, f e.1 e.2 = ∑ i, ∑ l, if i < l then f i l else 0 := by
  rw [upper, sum_filter, ← univ_product_univ, sum_product]

theorem up_scalar {δ η : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 8) (h2 : 0 ≤ η) (h3 : η ≤ 1 / 8) :
    0 ≤ 1 - (1 - δ) ^ 2 * (1 - η) ∧ 1 - (1 - δ) ^ 2 * (1 - η) ≤ 3 * δ + η := by
  constructor <;> nlinarith [mul_nonneg h0 h2, sq_nonneg δ, mul_nonneg (sq_nonneg δ) h2, mul_nonneg h0 (by linarith : 0 ≤ 1 / 8 - δ)]

theorem lo_scalar {δ x : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 8) (h2 : 0 ≤ x) :
    0 ≤ (1 + 8 * x) * (1 + δ) ^ 2 - 1 ∧ (1 + 8 * x) * (1 + δ) ^ 2 - 1 ≤ 3 * δ + 32 * x := by
  have h5 : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith
  have h6 : (1 + δ) ^ 2 ≤ 4 := by nlinarith
  have h7 : 1 ≤ (1 + δ) ^ 2 := by nlinarith
  have h8 := mul_le_mul_of_nonneg_left h6 h2
  have h9 := mul_le_mul_of_nonneg_left h7 h2
  constructor <;> linarith

theorem size_rate {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {c : ℝ} (hc : c ≤ 2) :
    c * frac k n * n / (exc k * k) ^ 2 ≤ 2 / √(k : ℝ) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hk.trans hkn
  have hd2 := exc_sq hk
  have hqn : frac k n * n = k := by rw [frac]; field_simp
  have hs0 : 0 < √(k : ℝ) := Real.sqrt_pos.2 hkR
  have hss : √(k : ℝ) * √(k : ℝ) = k := Real.mul_self_sqrt hkR.le
  rw [mul_assoc, hqn, show (exc k * k) ^ 2 = √(k : ℝ) * k by rw [← hd2]; ring,
    div_le_div_iff₀ (by positivity) hs0]
  have := mul_le_mul_of_nonneg_right hc (mul_nonneg hkR.le hs0.le)
  linarith

/-- The neighbors of the edges are rare at the sampling rate `u`. -/
def Rare {n : ℕ} (u η : ℝ) (z : Fin n → Fin n → ℝ) : Prop :=
  ∀ e ∈ upper n, ∃ M : Finset (Fin n), u * #M ≤ η ∧ ∀ e' ∈ upper n, e' ≠ e → z e'.1 e'.2 ≠ 0 →
    (e'.1 = e.1 ∨ e'.1 = e.2 ∨ e'.2 = e.1 ∨ e'.2 = e.2) →
    (e'.1 ∈ M ∧ e'.1 ≠ e.1 ∧ e'.1 ≠ e.2) ∨ (e'.2 ∈ M ∧ e'.2 ≠ e.1 ∧ e'.2 ≠ e.2)

theorem Rare.mono {n : ℕ} {u v η : ℝ} {z : Fin n → Fin n → ℝ} (h : Rare v η z) (huv : u ≤ v) : Rare u η z :=
  fun e he => let ⟨M, h1, h2⟩ := h e he
    ⟨M, (mul_le_mul_of_nonneg_right huv (Nat.cast_nonneg _)).trans h1, h2⟩

theorem edges_up {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {z : Fin n → Fin n → ℝ} (hz0 : ∀ i l, 0 ≤ z i l)
    (hz1 : ∀ i l, z i l ≤ 1) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 8) (he : exc k ≤ 1 / 8) (hq : frac k n ≤ 1 / 4)
    (hM : Rare (2 * frac k n) η z) :
    sampleMean k (keepProd z (upper n)) ≤ Real.exp (-(frac k n ^ 2 * ∑ e ∈ upper n, z e.1 e.2)) +
      2 * (3 * exc k + η) + 2 / √(k : ℝ) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hk.trans hkn
  have hq0 := frac_pos' hk hkn
  have hd0 := exc_pos hk
  have h6 := size_rate hk hkn (c := 1 - exc k) (by linarith)
  have hqn : frac k n * n = k := by rw [frac]; field_simp
  generalize frac k n = q at *
  generalize exc k = δ at *
  have hz : 0 ≤ ∑ e ∈ upper n, z e.1 e.2 := sum_nonneg fun e _ => hz0 _ _
  have hne : ∀ e ∈ upper n, e.1 ≠ e.2 := fun e he => ((mem_filter.1 he).2).ne
  have hu0 : 0 ≤ (1 - δ) * q := mul_nonneg (by linarith) hq0.le
  have hu2 : (1 - δ) * q ≤ q := mul_le_of_le_one_left hq0.le (by linarith)
  have hu1 : (1 - δ) * q ≤ 1 := by linarith
  have h1 := (size_sandwich hkn (keepProd_nonneg hz0 hz1 (upper n)) (keepProd_le_one hz0 hz1 (upper n))
    (fun S S' h => keepProd_anti hz0 hz1 (upper n) h) hu0 hu1 (w := δ * k) (by positivity)).1
    (by rw [mul_assoc, hqn]; linarith)
  have h2 := (bern_keepProd hz0 hz1 hu0 hu1 hη0 (upper n) hne (hM.mono (by linarith)) (by linarith)).2
  have h3 := prod_le_exp (upper n) (fun e => ((1 - δ) * q) ^ 2 * (1 - η) * z e.1 e.2) fun e _ => by
    have h4 : ((1 - δ) * q) ^ 2 ≤ 1 := pow_le_one₀ hu0 hu1
    have h5 : ((1 - δ) * q) ^ 2 * (1 - η) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ 1 - η); linarith
    have h7 := mul_le_mul_of_nonneg_right h5 (hz0 e.1 e.2)
    linarith [hz1 e.1 e.2]
  have h4 : ∑ e ∈ upper n, ((1 - δ) * q) ^ 2 * (1 - η) * z e.1 e.2 =
      (1 - δ) ^ 2 * (1 - η) * (q ^ 2 * ∑ e ∈ upper n, z e.1 e.2) := by rw [← mul_sum]; ring
  rw [h4] at h3
  obtain ⟨a1, a2⟩ := up_scalar hd0.le he hη0 hη
  have h5 := (abs_le.1 (exp_scale (l := q ^ 2 * ∑ e ∈ upper n, z e.1 e.2) (by positivity)
    (a := (1 - δ) ^ 2 * (1 - η)) (by linarith))).2
  rw [abs_of_nonneg a1] at h5
  linarith

theorem edges_lo {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {z : Fin n → Fin n → ℝ} (hz0 : ∀ i l, 0 ≤ z i l)
    (hz1 : ∀ i l, z i l ≤ 1) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 8) (he : exc k ≤ 1 / 8) (hq : frac k n ≤ 1 / 4)
    (hM : Rare (2 * frac k n) η z) :
    Real.exp (-(frac k n ^ 2 * ∑ e ∈ upper n, z e.1 e.2)) - 2 * (3 * exc k + 32 * frac k n ^ 2) - 2 / √(k : ℝ) ≤
      sampleMean k (keepProd z (upper n)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hk.trans hkn
  have hq0 := frac_pos' hk hkn
  have hd0 := exc_pos hk
  have h6 := size_rate hk hkn (c := 1 + exc k) (by linarith)
  have hqn : frac k n * n = k := by rw [frac]; field_simp
  generalize frac k n = q at *
  generalize exc k = δ at *
  have hz : 0 ≤ ∑ e ∈ upper n, z e.1 e.2 := sum_nonneg fun e _ => hz0 _ _
  have hne : ∀ e ∈ upper n, e.1 ≠ e.2 := fun e he => ((mem_filter.1 he).2).ne
  have hq2 : q ^ 2 ≤ 1 / 16 := by nlinarith
  have hu0 : 0 ≤ (1 + δ) * q := mul_nonneg (by linarith) hq0.le
  have hu2 : (1 + δ) * q ≤ 2 * q := mul_le_mul_of_nonneg_right (by linarith) hq0.le
  have hu1 : (1 + δ) * q ≤ 1 := by linarith
  have h1 := (size_sandwich hkn (keepProd_nonneg hz0 hz1 (upper n)) (keepProd_le_one hz0 hz1 (upper n))
    (fun S S' h => keepProd_anti hz0 hz1 (upper n) h) hu0 hu1 (w := δ * k) (by positivity)).2
    (by rw [mul_assoc, hqn]; linarith)
  have h2 := (bern_keepProd hz0 hz1 hu0 hu1 hη0 (upper n) hne (hM.mono hu2) (by linarith)).1
  have hsq : ((1 + δ) * q) ^ 2 ≤ 4 * q ^ 2 := by
    have := pow_le_pow_left₀ hu0 hu2 2
    rw [mul_pow 2 q] at this; linarith
  have h3 := exp_le_prod (upper n) (fun e => ((1 + δ) * q) ^ 2 * z e.1 e.2) (c := 4 * q ^ 2) (by linarith)
    (fun e _ => mul_nonneg (sq_nonneg _) (hz0 _ _)) fun e _ =>
      (mul_le_of_le_one_right (sq_nonneg _) (hz1 _ _)).trans hsq
  have h4 : (1 + 2 * (4 * q ^ 2)) * ∑ e ∈ upper n, ((1 + δ) * q) ^ 2 * z e.1 e.2 =
      (1 + 8 * q ^ 2) * (1 + δ) ^ 2 * (q ^ 2 * ∑ e ∈ upper n, z e.1 e.2) := by rw [← mul_sum]; ring
  rw [h4] at h3
  obtain ⟨a1, a2⟩ := lo_scalar hd0.le he (sq_nonneg q)
  have h5 := (abs_le.1 (exp_scale (l := q ^ 2 * ∑ e ∈ upper n, z e.1 e.2) (by positivity)
    (a := (1 + 8 * q ^ 2) * (1 + δ) ^ 2) (by linarith))).1
  rw [abs_of_nonpos (by linarith)] at h5
  linarith


end SemicircleCriterionSparseRandomPrincipalSubmatrices

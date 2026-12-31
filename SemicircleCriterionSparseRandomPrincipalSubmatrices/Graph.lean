/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Bern
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Pad
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Fixed

/-!
# Sparse graphs of large entries

The `p`-th power of the spectrum of a weighted graph is bounded through its degrees, and the number of sampled
neighbours of a sampled edge has small moments when the degrees are small compared with `1/q`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sum_rpow_card (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) {a : ℝ} (ha : 1 ≤ a) :
    (∑ i ∈ s, f i) ^ a ≤ (#s : ℝ) ^ (a - 1) * ∑ i ∈ s, f i ^ a :=
  Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg s ha hf

/-- The degree bound for the `p`-th power of the spectrum. The degrees are the numbers of nonzero
entries in the rows. -/
theorem Np_le_degree {W : Matrix ι ι ℝ} (hW : W.IsSymm) {p : ℝ} (hp : 2 ≤ p) :
    Np p W ≤ ∑ i, ∑ j, (#(univ.filter fun l => W i l ≠ 0) : ℝ) ^ (p / 2) *
      (#(univ.filter fun l => W j l ≠ 0) : ℝ) ^ (p / 2 - 1) * |W i j| ^ p := by
  set d : ι → ℝ := fun i => (#(univ.filter fun l => W i l ≠ 0) : ℝ) with hd
  have hd0 : ∀ i, 0 ≤ d i := fun i => Nat.cast_nonneg _
  have hp2 : 1 ≤ p / 2 := by linarith
  set c : ι → ℝ := fun j => ∑ i, d i * W i j ^ 2 with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j => sum_nonneg fun i _ => mul_nonneg (hd0 i) (sq_nonneg _)
  obtain ⟨e⟩ := exists_eig hW
  have h1 : ∀ a, (e.lam a ^ 2) ≤ ∑ j, e.u a j ^ 2 * c j := by
    intro a
    have h2 : ∀ i, ∑ j, W i j * e.u a j = e.lam a * e.u a i := by
      intro i
      have h3 : ∀ j, W i j * e.u a j = ∑ b, e.lam b * e.u b i * (e.u b j * e.u a j) := fun j => by
        rw [e.eq, sum_mul]; exact sum_congr rfl fun b _ => by ring
      simp only [h3]
      rw [sum_comm]
      simp only [← mul_sum, e.orth, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    have h4 : ∀ i, (e.lam a * e.u a i) ^ 2 ≤ ∑ j, d i * W i j ^ 2 * e.u a j ^ 2 := by
      intro i
      rw [← h2 i, ← sum_filter_add_sum_filter_not univ (fun l => W i l ≠ 0) fun j => W i j * e.u a j,
        sum_eq_zero (s := univ.filter fun l => ¬W i l ≠ 0) fun j hj => by
          rw [not_not.1 (mem_filter.1 hj).2, zero_mul], add_zero]
      have h6 := sum_mul_sq_le_sq_mul_sq (univ.filter fun l => W i l ≠ 0) (fun _ => (1 : ℝ))
        fun j => W i j * e.u a j
      simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h6
      refine h6.trans ?_
      · rw [mul_sum]
        refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ =>
          mul_nonneg (hd0 i) (sq_nonneg _)).trans (le_of_eq (sum_congr rfl fun j _ => by ring))
    have h5 : e.lam a ^ 2 = ∑ i, (e.lam a * e.u a i) ^ 2 := by
      have := e.orth a a
      rw [ite_eq_left rfl] at this
      simp only [mul_pow, ← mul_sum, sq (e.u a _)]
      rw [this, mul_one]
    rw [h5]
    refine (sum_le_sum fun i _ => h4 i).trans (le_of_eq ?_)
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [hc, mul_sum]; exact sum_congr rfl fun i _ => by ring
  have h2 : Np p W ≤ ∑ j, c j ^ (p / 2) := by
    rw [Np, e.sum]
    calc _ ≤ ∑ a, ∑ j, e.u a j ^ 2 * c j ^ (p / 2) := by
          refine sum_le_sum fun a _ => ?_
          rw [abs_rpow_eq_sq]
          refine (Real.rpow_le_rpow (sq_nonneg _) (h1 a) (by linarith)).trans ?_
          refine Real.rpow_arith_mean_le_arith_mean_rpow univ _ _ (fun j _ => sq_nonneg _) ?_
            (fun j _ => hc0 j) hp2
          have := e.orth a a
          rw [ite_eq_left rfl] at this
          rw [← this]; exact sum_congr rfl fun j _ => sq _
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [← sum_mul]
          have := e.compl j j
          rw [ite_eq_left rfl] at this
          simp only [sq, this, one_mul]
  refine h2.trans ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  have h3 : c j = ∑ i ∈ univ.filter (fun l => W j l ≠ 0), d i * W i j ^ 2 := by
    rw [hc, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · rw [← hW.apply, not_not.1 h]; simp
  rw [h3]
  refine (sum_rpow_card _ _ (fun i _ => mul_nonneg (hd0 i) (sq_nonneg _)) hp2).trans ?_
  rw [mul_sum]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => by
    have := hd0 i; positivity).trans (sum_le_sum fun i _ => ?_)
  rw [Real.mul_rpow (hd0 i) (sq_nonneg _), ← abs_rpow_eq_sq]
  exact le_of_eq (by ring)

/-! ## The number of sampled neighbours -/

/-- The moments of the size of the sampled part of a set with small mean. -/
theorem bern_count_moment (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (u : ℝ)
    (M : Finset ι), 0 ≤ u → u ≤ 1 → u * #M ≤ 1 →
      bern u (fun S => (#(M ∩ S) : ℝ) ^ (m + 1)) ≤ C * (u * #M) := by
  induction m with
  | zero =>
    refine ⟨1, zero_le_one, fun ι _ _ u M h0 h1 h => le_of_eq ?_⟩
    have e1 : (fun S : Finset ι => (#(M ∩ S) : ℝ) ^ (0 + 1)) = fun S => ∑ i ∈ S, if i ∈ M then 1 else 0 := by
      ext S; rw [sum_boole, zero_add, pow_one, inter_comm, filter_mem_eq_inter]
    rw [e1, bern_sum_mem]
    simp [bern_const, sum_ite_mem]
  | succ m ih =>
    obtain ⟨C, hC, H⟩ := ih
    refine ⟨2 ^ (m + 1) * (1 + C), by positivity, fun ι _ _ u M h0 h1 h => ?_⟩
    have e1 : (fun S : Finset ι => (#(M ∩ S) : ℝ) ^ (m + 1 + 1)) =
        fun S => ∑ i ∈ S, if i ∈ M then (#(M ∩ S) : ℝ) ^ (m + 1) else 0 := by
      ext S
      rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, inter_comm S M, pow_succ, mul_comm]
    rw [e1, bern_sum_mem]
    have h2 : ∀ i, bern u (fun S => if i ∈ M then (#(M ∩ insert i S) : ℝ) ^ (m + 1) else 0) ≤
        if i ∈ M then 2 ^ (m + 1) * (1 + C) else 0 := by
      intro i
      split_ifs with hi
      · have h3 : ∀ S : Finset ι, (#(M ∩ insert i S) : ℝ) ^ (m + 1) ≤
            2 ^ (m + 1) * (1 + (#(M ∩ S) : ℝ) ^ (m + 1)) := by
          intro S
          have h4 : (#(M ∩ insert i S) : ℝ) ≤ 1 + #(M ∩ S) := by
            rw [inter_insert_of_mem hi]
            have := card_insert_le i (M ∩ S)
            have : (#(insert i (M ∩ S)) : ℝ) ≤ #(M ∩ S) + 1 := by exact_mod_cast this
            linarith
          have hx : (0 : ℝ) ≤ #(M ∩ S) := Nat.cast_nonneg _
          refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h4 _).trans ?_
          generalize (#(M ∩ S) : ℝ) = x at hx
          rcases le_total x 1 with h5 | h5
          · refine (pow_le_pow_left₀ (by linarith) (by linarith : 1 + x ≤ 2) _).trans ?_
            have : 0 ≤ x ^ (m + 1) := by positivity
            nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (m + 1)]
          · refine (pow_le_pow_left₀ (by linarith) (by linarith : 1 + x ≤ 2 * x) _).trans ?_
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        refine (bern_mono h0 h1 h3).trans ?_
        rw [bern_mul_left, bern_add, bern_const]
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ((H ι u M h0 h1 h).trans ?_)) (by positivity)
        exact mul_le_of_le_one_right hC h
      · rw [bern_const]
    calc _ ≤ u * ∑ i, if i ∈ M then 2 ^ (m + 1) * (1 + C) else 0 :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h2 i) h0
      _ = _ := by rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]; ring

end

/-- The same moments for the uniform `k`-subset, on the event that a given pair is sampled. -/
theorem pair_count_moment (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n k : ℕ), 1 ≤ k → k ≤ n → ∀ (i l : Fin n)
    (M : Finset (Fin n)), i ≠ l → i ∉ M → l ∉ M → 4 * frac k n ≤ 1 → 4 * (frac k n * #M) ≤ 1 →
      sampleMean k (fun S => if i ∈ S ∧ l ∈ S then (#(M ∩ S) : ℝ) ^ (m + 1) else 0) ≤
        C * (frac k n ^ 2 * (frac k n * #M)) := by
  obtain ⟨C, hC, H⟩ := bern_count_moment m
  refine ⟨2 * (4 ^ 2 * (C * 4)), by positivity, fun n k hk hkn i l M hil hi hl hq hM => ?_⟩
  have hq0 : 0 ≤ frac k n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1 := sampleMean_le_bern hkn (by omega) (f := fun S : Finset (Fin n) =>
    if i ∈ S ∧ l ∈ S then (#(M ∩ S) : ℝ) ^ (m + 1) else 0) (fun S => by positivity) (fun S S' hS => by
      by_cases h : i ∈ S ∧ l ∈ S
      · rw [ite_eq_left h, ite_eq_left ⟨hS h.1, hS h.2⟩]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast card_le_card (inter_subset_inter_left hS)) _
      · rw [ite_eq_right h]; positivity)
  have hq' : (4 : ℝ) * (k / n) = 4 * frac k n := rfl
  rw [hq', min_eq_right hq, bern_mem_two _ hil] at h1
  have h2 : ∀ S : Finset (Fin n), M ∩ insert i (insert l S) = M ∩ S := fun S => by
    rw [inter_insert_of_notMem hi, inter_insert_of_notMem hl]
  simp only [h2] at h1
  have h3 := H (Fin n) (4 * frac k n) M (by positivity) hq (by rw [mul_assoc]; exact hM)
  refine h1.trans ?_
  calc _ ≤ 2 * ((4 * frac k n) ^ 2 * (C * (4 * frac k n * #M))) := by gcongr
    _ = _ := by ring

end SemicircleCriterionSparseRandomPrincipalSubmatrices

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Bern

/-!
# Fixed sample size

The uniform subset with exactly `k` elements: linearity, inclusion probabilities, nested subsets, and the
comparison with independent selectors.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Finset

variable {n : ℕ}

theorem choose_pos' {k : ℕ} (hk : k ≤ n) : (0 : ℝ) < n.choose k := by
  exact_mod_cast Nat.choose_pos hk

theorem sampleMean_add (k : ℕ) (f g : Finset (Fin n) → ℝ) :
    sampleMean k (fun S => f S + g S) = sampleMean k f + sampleMean k g := by
  simp only [sampleMean, sum_add_distrib, add_div]

theorem sampleMean_sub (k : ℕ) (f g : Finset (Fin n) → ℝ) :
    sampleMean k (fun S => f S - g S) = sampleMean k f - sampleMean k g := by
  simp only [sampleMean, sum_sub_distrib, sub_div]

theorem sampleMean_mul_left (k : ℕ) (c : ℝ) (f : Finset (Fin n) → ℝ) :
    sampleMean k (fun S => c * f S) = c * sampleMean k f := by
  simp only [sampleMean, ← mul_sum, mul_div_assoc]

theorem sampleMean_div (k : ℕ) (c : ℝ) (f : Finset (Fin n) → ℝ) :
    sampleMean k (fun S => f S / c) = sampleMean k f / c := by
  simp only [div_eq_inv_mul, sampleMean_mul_left]

theorem sampleMean_sum {β : Type} (k : ℕ) (s : Finset β) (f : β → Finset (Fin n) → ℝ) :
    sampleMean k (fun S => ∑ b ∈ s, f b S) = ∑ b ∈ s, sampleMean k (f b) := by
  simp only [sampleMean, ← sum_div]
  rw [sum_comm]

theorem sampleMean_const {k : ℕ} (hk : k ≤ n) (c : ℝ) : sampleMean (n := n) k (fun _ => c) = c := by
  rw [sampleMean, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [(choose_pos' hk).ne']

theorem sampleMean_mono {k : ℕ} {f g : Finset (Fin n) → ℝ} (h : ∀ S, #S = k → f S ≤ g S) :
    sampleMean k f ≤ sampleMean k g :=
  div_le_div_of_nonneg_right (sum_le_sum fun S hS => h S (mem_powersetCard.1 hS).2) (Nat.cast_nonneg _)

theorem sampleMean_congr {k : ℕ} {f g : Finset (Fin n) → ℝ} (h : ∀ S, #S = k → f S = g S) :
    sampleMean k f = sampleMean k g := by
  rw [sampleMean, sampleMean, sum_congr rfl fun S hS => h S (mem_powersetCard.1 hS).2]

theorem sampleMean_nonneg {k : ℕ} {f : Finset (Fin n) → ℝ} (h : ∀ S, #S = k → 0 ≤ f S) :
    0 ≤ sampleMean k f :=
  div_nonneg (sum_nonneg fun S hS => h S (mem_powersetCard.1 hS).2) (Nat.cast_nonneg _)

theorem abs_sampleMean_le (k : ℕ) (f : Finset (Fin n) → ℝ) :
    |sampleMean k f| ≤ sampleMean k fun S => |f S| := by
  rw [sampleMean, sampleMean, abs_div, abs_of_nonneg (Nat.cast_nonneg (n.choose k) : (0 : ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

/-! ## Inclusion probabilities -/

/-- `π_v = k (k-1) ⋯ (k-v+1) / (n (n-1) ⋯ (n-v+1))`. -/
def incP (k n v : ℕ) : ℝ := (k.descFactorial v : ℝ) / n.descFactorial v

theorem card_supersets (F : Finset (Fin n)) (k : ℕ) (hF : #F ≤ k) :
    #(((univ : Finset (Fin n)).powersetCard k).filter fun S => F ⊆ S) = (n - #F).choose (k - #F) := by
  have h : #((univ \ F).powersetCard (k - #F)) = (n - #F).choose (k - #F) := by
    rw [card_powersetCard, card_sdiff_of_subset (subset_univ F), card_univ, Fintype.card_fin]
  rw [← h]
  refine card_nbij' (fun S => S \ F) (fun S => S ∪ F) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq] at hS
    simp only [mem_coe, mem_powersetCard]
    exact ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, by rw [card_sdiff_of_subset hS.2, hS.1.2]⟩
  · intro S hS
    simp only [mem_coe, mem_powersetCard] at hS
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq]
    have hd : Disjoint S F := disjoint_of_subset_left hS.1 sdiff_disjoint
    exact ⟨⟨subset_univ _, by rw [card_union_of_disjoint hd, hS.2]; omega⟩, subset_union_right⟩
  · intro S hS
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq] at hS
    exact sdiff_union_of_subset hS.2
  · intro S hS
    simp only [mem_coe, mem_powersetCard] at hS
    have hd : Disjoint S F := disjoint_of_subset_left hS.1 sdiff_disjoint
    exact union_sdiff_cancel_right hd

theorem sampleMean_subset {k : ℕ} (hk : k ≤ n) (F : Finset (Fin n)) :
    sampleMean k (fun S => if F ⊆ S then 1 else 0) = incP k n #F := by
  rw [sampleMean, sum_boole, incP]
  by_cases hF : #F ≤ k
  · rw [card_supersets F k hF]
    have h1 := Nat.choose_mul (n := n) hF
    have h2 : (0 : ℝ) < n.choose k := choose_pos' hk
    have h3 : (0 : ℝ) < n.descFactorial #F := by
      exact_mod_cast Nat.descFactorial_pos.2 (hF.trans hk)
    rw [div_eq_div_iff h2.ne' h3.ne', Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    have h4 : (n.choose k : ℝ) * (k.choose #F) = n.choose #F * (n - #F).choose (k - #F) := by
      exact_mod_cast h1
    linear_combination -((#F).factorial : ℝ) * h4
  · rw [Nat.descFactorial_of_lt (not_le.1 hF), filter_eq_empty_iff.2 fun S hS h => ?_]
    · simp
    · exact hF ((card_le_card h).trans_eq (mem_powersetCard.1 hS).2)

theorem sampleMean_sum_mem {k : ℕ} (hk : k ≤ n) (g : Fin n → ℝ) :
    sampleMean k (fun S => ∑ i ∈ S, g i) = incP k n 1 * ∑ i, g i := by
  have h : (fun S : Finset (Fin n) => ∑ i ∈ S, g i) =
      fun S => ∑ i, g i * if ({i} : Finset (Fin n)) ⊆ S then 1 else 0 := by
    ext S; simp [sum_ite_mem]
  rw [h, sampleMean_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sampleMean_mul_left, sampleMean_subset hk, card_singleton, mul_comm]

theorem sampleMean_sum_pair {k : ℕ} (hk : k ≤ n) (g : Fin n → Fin n → ℝ) (hg : ∀ i, g i i = 0) :
    sampleMean k (fun S => ∑ i ∈ S, ∑ j ∈ S, g i j) = incP k n 2 * ∑ i, ∑ j, g i j := by
  have h : (fun S : Finset (Fin n) => ∑ i ∈ S, ∑ j ∈ S, g i j) =
      fun S => ∑ i, ∑ j, g i j * if ({i, j} : Finset (Fin n)) ⊆ S then 1 else 0 := by
    ext S
    rw [← sum_filter_add_sum_filter_not univ (fun i => i ∈ S)]
    rw [sum_eq_zero (s := univ.filter fun i => i ∉ S) fun i hi => ?_]
    · rw [add_zero, filter_mem_eq_inter, univ_inter]
      refine sum_congr rfl fun i hi => ?_
      simp [insert_subset_iff, hi, sum_ite_mem]
    · have := (mem_filter.1 hi).2
      simp [insert_subset_iff, this]
  rw [h, sampleMean_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sampleMean_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sampleMean_mul_left, sampleMean_subset hk]
  by_cases hij : i = j
  · subst hij; simp [hg]
  · rw [card_pair hij, mul_comm]

/-! ## Nested subsets -/

/-- A uniform `k`-subset of a uniform `l`-subset is a uniform `k`-subset. -/
theorem sampleMean_nested {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ n) (f : Finset (Fin n) → ℝ) :
    sampleMean l (fun S' => (∑ S ∈ S'.powersetCard k, f S) / l.choose k) = sampleMean k f := by
  rw [sampleMean_div, sampleMean, sampleMean]
  have h1 : ∑ S' ∈ (univ : Finset (Fin n)).powersetCard l, ∑ S ∈ S'.powersetCard k, f S =
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, ((n - k).choose (l - k) : ℝ) * f S := by
    rw [sum_comm' (t' := (univ : Finset (Fin n)).powersetCard k)
      (s' := fun S => ((univ : Finset (Fin n)).powersetCard l).filter fun S' => S ⊆ S')]
    · refine sum_congr rfl fun S hS => ?_
      have hc := (mem_powersetCard.1 hS).2
      rw [sum_const, card_supersets S l (hc.trans_le hkl), hc, nsmul_eq_mul]
    · intro S' S
      simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
      tauto
  rw [h1, ← mul_sum]
  have h2 := Nat.choose_mul (n := n) hkl
  have h3 : (n.choose l : ℝ) * l.choose k = n.choose k * (n - k).choose (l - k) := by exact_mod_cast h2
  have e1 : (0 : ℝ) < n.choose l := choose_pos' hl
  have e2 : (0 : ℝ) < l.choose k := choose_pos' hkl
  have e3 : (0 : ℝ) < n.choose k := choose_pos' (hkl.trans hl)
  rw [div_div, div_eq_div_iff (mul_pos e1 e2).ne' e3.ne', h3]
  ring

theorem sampleMean_mono_size {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ n) {f : Finset (Fin n) → ℝ}
    (hf : ∀ S S', S ⊆ S' → f S ≤ f S') : sampleMean k f ≤ sampleMean l f := by
  rw [← sampleMean_nested hkl hl]
  refine sampleMean_mono fun S' hS' => ?_
  rw [div_le_iff₀ (choose_pos' hkl)]
  refine (sum_le_sum fun S hS => hf S S' (mem_powersetCard.1 hS).1).trans_eq ?_
  rw [sum_const, card_powersetCard, hS', nsmul_eq_mul, mul_comm]

/-! ## Comparison with independent selectors -/

theorem bern_eq_sampleMean (u : ℝ) (f : Finset (Fin n) → ℝ) :
    bern u f = ∑ l ∈ range (n + 1), (n.choose l : ℝ) * (u ^ l * (1 - u) ^ (n - l)) * sampleMean l f := by
  rw [bern, ← powerset_univ, sum_powerset, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun l hl => ?_
  have hl' : l ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hl)
  rw [sampleMean]
  have : (n.choose l : ℝ) ≠ 0 := (choose_pos' hl').ne'
  rw [show (n.choose l : ℝ) * (u ^ l * (1 - u) ^ (n - l)) *
      ((∑ S ∈ (univ : Finset (Fin n)).powersetCard l, f S) / n.choose l) =
      (u ^ l * (1 - u) ^ (n - l)) * ∑ S ∈ (univ : Finset (Fin n)).powersetCard l, f S by
    field_simp, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hc := (mem_powersetCard.1 hS).2
  rw [card_compl, Fintype.card_fin, hc]

/-- For a nonnegative function and a window `w > 0` with `2 u n ≤ w²`, some sample size at distance at most `w` from
the mean `u n` has an expectation at most twice that for independent selectors of probability `u`. -/
theorem exists_size {u w : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (hw : 0 < w) (hw' : 2 * (u * n) ≤ w ^ 2)
    {f : Finset (Fin n) → ℝ} (hf : ∀ S, 0 ≤ f S) :
    ∃ l ≤ n, |(l : ℝ) - u * n| ≤ w ∧ sampleMean l f ≤ 2 * bern u f := by
  by_contra! hcon
  set P : ℕ → ℝ := fun l => (n.choose l : ℝ) * (u ^ l * (1 - u) ^ (n - l)) with hP
  have hP0 : ∀ l, 0 ≤ P l := fun l =>
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _))
  have hmean : ∀ g : ℕ → ℝ, bern (ι := Fin n) u (fun S => g #S) = ∑ l ∈ range (n + 1), P l * g l := by
    intro g
    rw [bern_eq_sampleMean]
    refine sum_congr rfl fun l hl => ?_
    rw [sampleMean_congr (g := fun _ => g l) fun S hS => by rw [hS],
      sampleMean_const (Nat.lt_succ_iff.1 (mem_range.1 hl))]
  have hvar := bern_card_var (ι := Fin n) h0 h1
  rw [Fintype.card_fin, hmean fun l => ((l : ℝ) - u * n) ^ 2] at hvar
  have hone := hmean fun _ => 1
  rw [bern_const] at hone
  have hf0 : 0 ≤ bern u f := bern_nonneg h0 h1 hf
  set G := (range (n + 1)).filter fun l : ℕ => |(l : ℝ) - u * n| ≤ w with hG
  set G' := (range (n + 1)).filter fun l : ℕ => ¬|(l : ℝ) - u * n| ≤ w with hG'
  have hsplit : ∀ g : ℕ → ℝ, ∑ l ∈ range (n + 1), g l = ∑ l ∈ G, g l + ∑ l ∈ G', g l := fun g =>
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hbad : ∑ l ∈ G', P l ≤ 1 / 2 := by
    have : w ^ 2 * ∑ l ∈ G', P l ≤ u * n := by
      refine le_trans ?_ hvar
      rw [hsplit, mul_sum]
      refine le_add_of_nonneg_of_le (sum_nonneg fun l _ => mul_nonneg (hP0 l) (sq_nonneg _))
        (sum_le_sum fun l hl => ?_)
      have h2 : w ≤ |(l : ℝ) - u * n| := (not_le.1 (mem_filter.1 hl).2).le
      have h3 : w ^ 2 ≤ ((l : ℝ) - u * n) ^ 2 := by
        rw [← sq_abs ((l : ℝ) - u * n)]; exact pow_le_pow_left₀ hw.le h2 2
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h3 (hP0 l)
    have hw2 : 0 < w ^ 2 := by positivity
    by_contra! h
    nlinarith
  have hgood : 1 / 2 ≤ ∑ l ∈ G, P l := by
    simp only [mul_one] at hone
    rw [hsplit] at hone
    linarith
  have h5 : ∑ l ∈ G, P l * sampleMean l f ≤ bern u f := by
    rw [bern_eq_sampleMean, hsplit]
    refine le_add_of_nonneg_right (sum_nonneg fun l _ => mul_nonneg (hP0 l) ?_)
    exact sampleMean_nonneg fun S _ => hf S
  have h6 : ∑ l ∈ G, P l * (2 * bern u f) < ∑ l ∈ G, P l * sampleMean l f := by
    have hex : ∃ l ∈ G, 0 < P l := by
      by_contra! h
      have := sum_nonpos h
      linarith
    obtain ⟨l, hl, hl'⟩ := hex
    have hh : ∀ l ∈ G, 2 * bern u f < sampleMean l f := fun l hl =>
      hcon l (Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hl).1)) (mem_filter.1 hl).2
    exact sum_lt_sum (fun l hl => mul_le_mul_of_nonneg_left (hh l hl).le (hP0 l))
      ⟨l, hl, mul_lt_mul_of_pos_left (hh l hl) hl'⟩
  rw [← sum_mul] at h6
  nlinarith

/-- For `n > 0` and `k ≤ n`, a nonnegative function that increases with the sample has a fixed-size expectation at most
twice that for independent selectors of mean `min 1 (4 k / n)`. -/
theorem sampleMean_le_bern {k : ℕ} (hk : k ≤ n) (hn : 0 < n) {f : Finset (Fin n) → ℝ}
    (hf0 : ∀ S, 0 ≤ f S) (hf : ∀ S S', S ⊆ S' → f S ≤ f S') :
    sampleMean k f ≤ 2 * bern (min 1 (4 * (k / n))) f := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases le_total (1 : ℝ) (4 * (k / n)) with h | h
  · rw [min_eq_left h]
    have h1 : bern 1 f = f univ := by
      rw [bern, sum_eq_single univ]
      · simp
      · intro S _ hS
        have : 0 < #Sᶜ := card_pos.2 (by
          rw [nonempty_iff_ne_empty]; intro h; exact hS (by simpa using h))
        simp [this.ne']
      · simp
    rw [h1]
    refine (sampleMean_mono (g := fun _ => f univ) fun S _ => hf S _ (subset_univ S)).trans ?_
    rw [sampleMean_const hk]
    linarith [hf0 univ]
  · rw [min_eq_right h]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have h0 : sampleMean (n := n) 0 f = f ∅ := by simp [sampleMean]
      have : f ∅ ≤ bern (4 * (((0 : ℕ) : ℝ) / n)) f := by
        rw [← bern_const (ι := Fin n) (4 * (((0 : ℕ) : ℝ) / n)) (f ∅)]
        exact bern_mono (by simp) (by simp) fun S => hf _ _ (empty_subset S)
      rw [h0]; linarith [hf0 ∅]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    have hu : 4 * ((k : ℝ) / n) * n = 4 * k := by field_simp
    obtain ⟨l, hl, hl1, hl2⟩ := exists_size (n := n) (u := 4 * (k / n)) (w := 3 * k) (by positivity) h
      (by positivity) (by rw [hu]; nlinarith) hf0
    rw [hu] at hl1
    have : (k : ℝ) ≤ l := by linarith [(abs_le.1 hl1).1]
    exact (sampleMean_mono_size (by exact_mod_cast this) hl hf).trans hl2

end SemicircleCriterionSparseRandomPrincipalSubmatrices

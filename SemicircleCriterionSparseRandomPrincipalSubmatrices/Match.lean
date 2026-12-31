/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.PertAdd
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Graph
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.SpecPart

/-!
# Matrices with one entry in each row

A symmetric matrix with zero diagonal and at most one nonzero entry in each row is, after a reordering of the
indices, a direct sum of two by two blocks and of one by one blocks `0`. For a function `f` with `f 0 = 0` its
spectral sum is the sum of `(f |x| + f (-|x|)) / 2` over all entries `x`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The mean of a function over the two eigenvalues `±|x|` of a block with entry `x`. -/
def two (f : ℝ → ℝ) (x : ℝ) : ℝ := (f |x| + f (-|x|)) / 2

theorem two_zero {f : ℝ → ℝ} (hf : f 0 = 0) : two f 0 = 0 := by simp [two, hf]

theorem abs_two_le {f : ℝ → ℝ} {A p : ℝ} (h : ∀ x, |f x| ≤ A * |x| ^ p) (x : ℝ) : |two f x| ≤ A * |x| ^ p := by
  have h1 := h |x|
  have h2 := h (-|x|)
  rw [abs_abs] at h1
  rw [abs_neg, abs_abs] at h2
  rw [two, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num)]
  refine (abs_add_le _ _).trans ?_
  linarith

theorem two_rpow (p x : ℝ) : two (fun y => |y| ^ p) x = |x| ^ p := by
  rw [two, abs_neg, abs_abs]; ring

variable {W : Matrix ι ι ℝ}

/-- The trace of a power, for a matrix of this kind. -/
theorem trace_match (hW : W.IsSymm) (hd : ∀ i, W i i = 0) (hm : ∀ i j l, W i j ≠ 0 → W i l ≠ 0 → j = l) (m : ℕ) :
    (W ^ (m + 1)).trace = ∑ i, ∑ l, two (fun x => x ^ (m + 1)) (W i l) := by
  have h2 : W * W = diagonal fun i => ∑ l, W i l ^ 2 := by
    ext i j
    rw [Matrix.diagonal_apply]
    split_ifs with h
    · subst h; exact sq_diag hW i
    · rw [Matrix.mul_apply]
      refine sum_eq_zero fun a _ => ?_
      by_contra h0
      have h3 := left_ne_zero_of_mul h0
      have h4 := right_ne_zero_of_mul h0
      rw [← hW.apply] at h3
      exact h (hm a i j h3 h4)
  rcases Nat.even_or_odd (m + 1) with ⟨a, ha⟩ | ⟨a, ha⟩
  · rw [ha, ← two_mul, pow_mul, pow_two, h2, diagonal_pow, trace_diagonal]
    refine sum_congr rfl fun i _ => ?_
    have ha0 : a ≠ 0 := by omega
    have h3 : ∀ x : ℝ, two (fun x => x ^ (2 * a)) x = (x ^ 2) ^ a := fun x => by
      rw [two, Even.neg_pow ⟨a, by ring⟩, pow_mul, sq_abs]; ring
    simp only [h3, Pi.pow_apply]
    by_cases h0 : ∃ l, W i l ≠ 0
    · obtain ⟨l, hl⟩ := h0
      have h4 : ∀ b, b ≠ l → W i b = 0 := fun b hb => by
        by_contra h5; exact hb (hm i b l h5 hl)
      rw [sum_eq_single l (fun b _ hb => by rw [h4 b hb]; ring) (by simp),
        sum_eq_single l (fun b _ hb => by rw [h4 b hb]; simp [ha0]) (by simp)]
    · push Not at h0
      simp [h0, ha0]
  · rw [ha, pow_succ, pow_mul, pow_two, h2, diagonal_pow]
    have h3 : ∀ x : ℝ, two (fun x => x ^ (2 * a + 1)) x = 0 := fun x => by
      rw [two, Odd.neg_pow ⟨a, rfl⟩]; ring
    simp only [h3, sum_const_zero]
    exact sum_eq_zero fun i _ => by rw [diag_apply, diagonal_mul, hd, mul_zero]

/-- **The spectral sum of a matrix with one entry in each row.** -/
theorem spectralSum_match (hW : W.IsSymm) (hd : ∀ i, W i i = 0)
    (hm : ∀ i j l, W i j ≠ 0 → W i l ≠ 0 → j = l) {f : ℝ → ℝ} (hf : f 0 = 0) :
    spectralSum W f = ∑ i, ∑ l, two f (W i l) := by
  obtain ⟨e⟩ := exists_eig hW
  set s : Finset ℝ := insert 0 (univ.image e.lam ∪ (univ.image fun x : ι × ι => |W x.1 x.2|) ∪
    univ.image fun x : ι × ι => -|W x.1 x.2|) with hs
  obtain ⟨N, c, hc⟩ := exists_poly s (mem_insert_self _ _) hf
  have h1 : ∀ a, e.lam a ∈ s := fun a =>
    mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ a))))
  have h2 : ∀ i l, |W i l| ∈ s := fun i l =>
    mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_image.2 ⟨(i, l), mem_univ _, rfl⟩)))
  have h3 : ∀ i l, -|W i l| ∈ s := fun i l =>
    mem_insert_of_mem (mem_union_right _ (mem_image.2 ⟨(i, l), mem_univ _, rfl⟩))
  rw [e.spectralSum_poly hW fun a => hc _ (h1 a)]
  simp only [trace_match hW hd hm, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [two, hc _ (h2 i l), hc _ (h3 i l), ← sum_add_distrib, sum_div]
  exact sum_congr rfl fun m _ => by rw [two]; ring

/-! ## The entries above a level -/

/-- The entries with absolute value in `(T, U]`. -/
def band (T U : ℝ) (C : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i l => if T < |C i l| ∧ |C i l| ≤ U then C i l else 0

/-- The entries with absolute value at most `U`. -/
def low (U : ℝ) (C : Matrix ι ι ℝ) : Matrix ι ι ℝ := Matrix.of fun i l => if |C i l| ≤ U then C i l else 0

/-- The neighbors of an index in the graph of the entries above `T`. -/
def nb (T : ℝ) (C : Matrix ι ι ℝ) (i : ι) : Finset ι := univ.filter fun l => T < |C i l|

/-- The indices of the sample that have a neighbor in the sample. -/
def hub (T : ℝ) (C : Matrix ι ι ℝ) (S : Finset ι) : Finset ι := S.filter fun i => ∃ l ∈ S, T < |C i l|

/-- The other neighbors of the two ends of an edge. -/
def others (T : ℝ) (C : Matrix ι ι ℝ) (i l : ι) : Finset ι := (nb T C i ∪ nb T C l) \ {i, l}

/-- The sampled entries in `(T, U]` whose edge has no other sampled neighbor. -/
def iso (T U : ℝ) (C : Matrix ι ι ℝ) (S : Finset ι) : Matrix ι ι ℝ :=
  Matrix.of fun i l => if (i ∈ S ∧ l ∈ S) ∧ #(others T C i l ∩ S) = 0 then band T U C i l else 0

variable {C : Matrix ι ι ℝ} {T U : ℝ}

theorem mem_hub {S : Finset ι} {i : ι} : i ∈ hub T C S ↔ i ∈ S ∧ ∃ l ∈ S, T < |C i l| := by
  rw [hub, mem_filter]

theorem others_comm (T : ℝ) (C : Matrix ι ι ℝ) (i l : ι) : others T C i l = others T C l i := by
  rw [others, others, union_comm, pair_comm]

theorem band_symm (hC : C.IsSymm) : (band T U C).IsSymm := by
  ext i l; simp only [transpose_apply, band, of_apply, hC.apply i l]

theorem low_symm (hC : C.IsSymm) : (low U C).IsSymm := by
  ext i l; simp only [transpose_apply, low, of_apply, hC.apply i l]

theorem iso_symm (hC : C.IsSymm) (S : Finset ι) : (iso T U C S).IsSymm := by
  ext i l
  simp only [transpose_apply, iso, of_apply, (band_symm hC).apply i l, others_comm T C l i, and_comm (a := l ∈ S)]

theorem band_diag (hd : ∀ i, C i i = 0) (i : ι) : band T U C i i = 0 := by simp [band, hd]

theorem band_mem {i l : ι} (h : band T U C i l ≠ 0) : l ∈ nb T C i := by
  rw [band, of_apply] at h
  split_ifs at h with h1
  · exact mem_filter.2 ⟨mem_univ _, h1.1⟩
  · exact absurd rfl h

theorem ne_of_mem_nb (hT : 0 ≤ T) (hd : ∀ i, C i i = 0) {i l : ι} (h : l ∈ nb T C i) : l ≠ i := by
  rintro rfl
  have := (mem_filter.1 h).2
  rw [hd, abs_zero] at this
  linarith

theorem iso_ne {S : Finset ι} {i l : ι} (h : iso T U C S i l ≠ 0) :
    (i ∈ S ∧ l ∈ S) ∧ #(others T C i l ∩ S) = 0 ∧ l ∈ nb T C i := by
  rw [iso, of_apply] at h
  split_ifs at h with h1
  · exact ⟨h1.1, h1.2, band_mem h⟩
  · exact absurd rfl h

theorem iso_diag (hd : ∀ i, C i i = 0) (S : Finset ι) (i : ι) : iso T U C S i i = 0 := by
  rw [iso, of_apply, band_diag hd, ite_self]

theorem iso_match (hT : 0 ≤ T) (hd : ∀ i, C i i = 0) (S : Finset ι) (i j l : ι) (h1 : iso T U C S i j ≠ 0)
    (h2 : iso T U C S i l ≠ 0) : j = l := by
  by_contra hne
  obtain ⟨⟨_, hj⟩, _, h3⟩ := iso_ne h1
  obtain ⟨_, h4, _⟩ := iso_ne h2
  rw [card_eq_zero] at h4
  refine notMem_empty j (h4 ▸ mem_inter.2 ⟨mem_sdiff.2 ⟨mem_union_left _ h3, ?_⟩, hj⟩)
  simp [hne, ne_of_mem_nb hT hd h3]

theorem iso_hub {S : Finset ι} {i l : ι} (h : iso T U C S i l ≠ 0) : i ∈ hub T C S := by
  obtain ⟨⟨h1, h2⟩, _, h3⟩ := iso_ne h
  exact mem_filter.2 ⟨h1, l, h2, (mem_filter.1 h3).2⟩

theorem rank_iso_le (S : Finset ι) : (iso T U C S).rank ≤ #(hub T C S) := by
  have h : iso T U C S = dg (hub T C S) * iso T U C S := by
    ext i l
    rw [dg, diagonal_mul]
    split_ifs with h
    · rw [one_mul]
    · rw [zero_mul]; by_contra h1; exact h (iso_hub h1)
  rw [h]
  refine (Matrix.rank_mul_le_left _ _).trans (le_of_eq ?_)
  rw [dg, Matrix.rank_diagonal, Fintype.card_subtype]
  congr 1; ext i; simp

theorem iso_hub' (hC : C.IsSymm) {S : Finset ι} {i l : ι} (h : iso T U C S i l ≠ 0) : l ∈ hub T C S :=
  iso_hub (U := U) (l := i) (by rwa [(iso_symm hC S).apply])

theorem iso_mul (hC : C.IsSymm) (S : Finset ι) (B : Matrix ι ι ℝ) :
    iso T U C S * pad (S \ hub T C S) B = 0 := by
  ext i l
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun a _ => ?_
  by_cases h : iso T U C S i a = 0
  · rw [h, zero_mul]
  · rw [pad_left _ fun h1 => (mem_sdiff.1 h1).2 (iso_hub' hC h), mul_zero]

theorem mul_iso (hC : C.IsSymm) (S : Finset ι) (B : Matrix ι ι ℝ) :
    pad (S \ hub T C S) B * iso T U C S = 0 := by
  ext i l
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun a _ => ?_
  by_cases h : iso T U C S a l = 0
  · rw [h, mul_zero]
  · rw [pad_right _ fun h1 => (mem_sdiff.1 h1).2 (iso_hub h), zero_mul]

/-! ## Edges that are not isolated -/

/-- The entry sum weighted by powers of the number of other sampled neighbors. -/
def niso (m : ℕ) (p T U : ℝ) (C : Matrix ι ι ℝ) (S : Finset ι) : ℝ :=
  ∑ i, ∑ l, (if i ∈ S ∧ l ∈ S then (#(others T C i l ∩ S) : ℝ) ^ (m + 1) else 0) * |band T U C i l| ^ p

theorem pad_band_sub_iso (S : Finset ι) (i l : ι) : (pad S (band T U C) - iso T U C S) i l =
    if (i ∈ S ∧ l ∈ S) ∧ #(others T C i l ∩ S) ≠ 0 then band T U C i l else 0 := by
  rw [Matrix.sub_apply, pad_apply, iso, of_apply]
  by_cases h : i ∈ S ∧ l ∈ S <;> by_cases h' : #(others T C i l ∩ S) = 0 <;> simp [h, h']

theorem niso_term_le {p : ℝ} (hp : 0 < p) (m : ℕ) (S : Finset ι) (i l : ι) :
    |(pad S (band T U C) - iso T U C S) i l| ^ p ≤
      (if i ∈ S ∧ l ∈ S then (#(others T C i l ∩ S) : ℝ) ^ (m + 1) else 0) * |band T U C i l| ^ p := by
  rw [pad_band_sub_iso]
  by_cases h : i ∈ S ∧ l ∈ S
  · by_cases h' : #(others T C i l ∩ S) = 0
    · rw [ite_eq_right (by simp [h']), abs_zero_rpow hp]; positivity
    · rw [ite_eq_left ⟨h, h'⟩, ite_eq_left h]
      have h1 : (1 : ℝ) ≤ #(others T C i l ∩ S) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h'
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)
  · rw [ite_eq_right (by simp [h]), ite_eq_right h, abs_zero_rpow hp, zero_mul]

theorem deg_le (hT : 0 ≤ T) (hd : ∀ i, C i i = 0) (S : Finset ι) {i l : ι} (a b : ι)
    (hab : (a = i ∧ b = l) ∨ (a = l ∧ b = i)) :
    #(univ.filter fun x => (pad S (band T U C) - iso T U C S) a x ≠ 0) ≤ #(others T C i l ∩ S) + 1 := by
  refine (card_le_card (t := insert b (others T C i l ∩ S)) fun x hx => ?_).trans (card_insert_le _ _)
  have h1 := (mem_filter.1 hx).2
  rw [pad_band_sub_iso] at h1
  split_ifs at h1 with h2
  · have h3 := band_mem h1
    have h4 := ne_of_mem_nb hT hd h3
    by_cases hxb : x = b
    · exact hxb ▸ mem_insert_self _ _
    · refine mem_insert_of_mem (mem_inter.2 ⟨mem_sdiff.2 ⟨?_, ?_⟩, h2.1.2⟩)
      · rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact mem_union_left _ h3
        · exact mem_union_right _ h3
      · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h4, hxb]
  · exact absurd rfl h1

/-- The part of the sampled large entries that is not isolated. -/
theorem Np_niso_le (hC : C.IsSymm) (hT : 0 ≤ T) (hd : ∀ i, C i i = 0) {p : ℝ} (hp : 2 ≤ p) {m : ℕ}
    (hm : p ≤ m + 2) (S : Finset ι) :
    Np p (pad S (band T U C) - iso T U C S) ≤ 2 ^ (m + 1) * niso m p T U C S := by
  have hs := (pad_symm (band_symm (T := T) (U := U) hC) S).sub (iso_symm (T := T) (U := U) hC S)
  refine (Np_le_degree hs hp).trans ?_
  rw [niso, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  by_cases h : (i ∈ S ∧ l ∈ S) ∧ #(others T C i l ∩ S) ≠ 0
  swap
  · rw [pad_band_sub_iso, ite_eq_right h, abs_zero_rpow (by linarith), mul_zero]
    have : 0 ≤ (if i ∈ S ∧ l ∈ S then (#(others T C i l ∩ S) : ℝ) ^ (m + 1) else 0) := by
      split_ifs <;> positivity
    positivity
  have d1 := deg_le (U := U) hT hd S (i := i) (l := l) i l (Or.inl ⟨rfl, rfl⟩)
  have d2 := deg_le (U := U) hT hd S (i := i) (l := l) l i (Or.inr ⟨rfl, rfl⟩)
  rw [pad_band_sub_iso, ite_eq_left h, ite_eq_left h.1]
  generalize #(univ.filter fun x => (pad S (band T U C) - iso T U C S) i x ≠ 0) = a at d1
  generalize #(univ.filter fun x => (pad S (band T U C) - iso T U C S) l x ≠ 0) = b at d2
  have hN := h.2
  generalize #(others T C i l ∩ S) = N at d1 d2 hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
  have d1' : (a : ℝ) ≤ 2 * N := by have : (a : ℝ) ≤ N + 1 := by exact_mod_cast d1
                                   linarith
  have d2' : (b : ℝ) ≤ 2 * N := by have : (b : ℝ) ≤ N + 1 := by exact_mod_cast d2
                                   linarith
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc (a : ℝ) ^ (p / 2) * (b : ℝ) ^ (p / 2 - 1) ≤ (2 * N) ^ (p / 2) * (2 * N) ^ (p / 2 - 1) := by
        gcongr <;> linarith
    _ = (2 * N : ℝ) ^ (p - 1) := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
    _ ≤ (2 * N : ℝ) ^ ((m + 1 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    _ = 2 ^ (m + 1) * (N : ℝ) ^ (m + 1) := by rw [Real.rpow_natCast, mul_pow]

/-- The isolated entries carry all but the non-isolated part of an entry sum. -/
theorem two_iso_sub_le {p A : ℝ} (hp : 0 < p) (hA : 0 ≤ A) {f : ℝ → ℝ} (hf : f 0 = 0)
    (h : ∀ x, |f x| ≤ A * |x| ^ p) (m : ℕ) (S : Finset ι) :
    |∑ i, ∑ l, two f (iso T U C S i l) - ∑ i, ∑ l, two f (pad S (band T U C) i l)| ≤ A * niso m p T U C S := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [niso, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (niso_term_le (T := T) (U := U) (C := C) hp m S i l) hA)
  rw [pad_band_sub_iso]
  by_cases h1 : i ∈ S ∧ l ∈ S
  · by_cases h2 : #(others T C i l ∩ S) = 0
    · have e1 : iso T U C S i l = band T U C i l := by rw [iso, of_apply, ite_eq_left ⟨h1, h2⟩]
      rw [e1, pad_of_mem _ h1.1 h1.2, sub_self, abs_zero]; positivity
    · have e1 : iso T U C S i l = 0 := by rw [iso, of_apply, ite_eq_right (by simp [h2])]
      rw [e1, pad_of_mem _ h1.1 h1.2, two_zero hf, zero_sub, abs_neg, ite_eq_left ⟨h1, h2⟩]
      exact abs_two_le h _
  · have e1 : iso T U C S i l = 0 := by rw [iso, of_apply, ite_eq_right (by simp [h1])]
    have e2 : pad S (band T U C) i l = 0 := by rw [pad_apply, ite_eq_right h1]
    rw [e1, e2, sub_self, abs_zero]; positivity

/-- The `p`-th power of the isolated part is at most the sampled entry sum. -/
theorem Np_iso_le (hC : C.IsSymm) (hT : 0 ≤ T) (hd : ∀ i, C i i = 0) {p : ℝ} (hp : 0 < p) (S : Finset ι) :
    Np p (iso T U C S) ≤ ∑ i, ∑ l, |pad S (band T U C) i l| ^ p := by
  rw [Np, spectralSum_match (f := fun x => |x| ^ p) (iso_symm hC S) (iso_diag hd S) (iso_match hT hd S)
    (abs_zero_rpow hp)]
  refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
  rw [two_rpow]
  refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp.le
  rw [iso, of_apply, pad_apply]
  by_cases h1 : i ∈ S ∧ l ∈ S
  · rw [ite_eq_left h1]; split_ifs
    · exact le_rfl
    · simp
  · rw [ite_eq_right (by simp [h1]), ite_eq_right h1]

/-! ## Means over the sample -/

theorem card_nb_le {K q : ℝ} (hT : 0 < T) (hq : 0 < q) (h : ∀ i, q * rowE C i ≤ K) (i : ι) :
    q * #(nb T C i) ≤ K / T ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (h i)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hq.le
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum fun l hl => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ (nb T C i))
    fun _ _ _ => sq_nonneg _)
  rw [← sq_abs (C i l)]
  exact pow_le_pow_left₀ hT.le (mem_filter.1 hl).2.le 2

theorem card_others_le {K q : ℝ} (hT : 0 < T) (hq : 0 < q) (h : ∀ i, q * rowE C i ≤ K) (i l : ι) :
    q * #(others T C i l) ≤ 2 * K / T ^ 2 := by
  have h1 : (#(others T C i l) : ℝ) ≤ #(nb T C i) + #(nb T C l) := by
    exact_mod_cast (card_le_card sdiff_subset).trans (card_union_le _ _)
  have h2 := mul_le_mul_of_nonneg_left h1 hq.le
  have h3 := card_nb_le hT hq h i
  have h4 := card_nb_le hT hq h l
  rw [mul_div_assoc]; linarith

/-- **The non-isolated entry sum is a small share of the entry sum.** -/
theorem mean_niso (m : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (n k : ℕ), 1 ≤ k → k ≤ n → ∀ (C : Matrix (Fin n) (Fin n) ℝ)
    (p T U K : ℝ), 0 < p → 0 < T → (∀ i, C i i = 0) → (∀ i, frac k n * rowE C i ≤ K) → 4 * frac k n ≤ 1 →
      8 * K / T ^ 2 ≤ 1 → sampleMean k (niso m p T U C) ≤
        A * (2 * K / T ^ 2) * (frac k n ^ 2 * ∑ i, ∑ l, |band T U C i l| ^ p) := by
  obtain ⟨A, hA, H⟩ := pair_count_moment m
  refine ⟨A, hA, fun n k hk hn C p T U K hp hT hd hK hq h8 => ?_⟩
  have hq0 := frac_pos' hk hn
  unfold niso
  rw [sampleMean_sum, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sampleMean_sum, mul_sum, mul_sum]
  refine sum_le_sum fun l _ => ?_
  by_cases hil : i = l
  · subst hil
    simp only [band_diag hd, abs_zero_rpow hp, mul_zero]
    rw [sampleMean_const hn]
  have h1 := card_others_le hT hq0 hK i l
  have h2 := H n k hk hn i l (others T C i l) hil (by simp [others]) (by simp [others]) hq (by
    have : 4 * (2 * K / T ^ 2) = 8 * K / T ^ 2 := by ring
    linarith)
  have h3 : ∀ x : Finset (Fin n), (if i ∈ x ∧ l ∈ x then (#(others T C i l ∩ x) : ℝ) ^ (m + 1) else 0) *
      |band T U C i l| ^ p = |band T U C i l| ^ p *
        if i ∈ x ∧ l ∈ x then (#(others T C i l ∩ x) : ℝ) ^ (m + 1) else 0 := fun x => mul_comm _ _
  simp only [h3]
  rw [sampleMean_mul_left]
  have h4 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1
    (sq_nonneg _)) hA)) (by positivity : 0 ≤ |band T U C i l| ^ p)
  refine h4.trans (le_of_eq (by ring))

/-- The indices with a sampled neighbor are rare. -/
theorem mean_hub {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) {C : Matrix (Fin n) (Fin n) ℝ} {T K : ℝ} (hT : 0 < T)
    (hd : ∀ i, C i i = 0) (hK : ∀ i, frac k n * rowE C i ≤ K) (i : Fin n) :
    sampleMean k (fun S => ind (hub T C S) i) ≤ K / T ^ 2 * frac k n := by
  have hq0 := frac_pos' hk hn
  have h1 : ∀ S : Finset (Fin n), ind (hub T C S) i ≤ ∑ l ∈ nb T C i, if i ∈ S ∧ l ∈ S then (1 : ℝ) else 0 := by
    intro S
    have h0 : ∀ l ∈ nb T C i, (0 : ℝ) ≤ if i ∈ S ∧ l ∈ S then (1 : ℝ) else 0 := fun l _ => by
      split_ifs <;> simp
    rw [ind]
    split_ifs with h
    · obtain ⟨hi, l, hl, hC⟩ := mem_hub.1 h
      have h2 := single_le_sum h0 (mem_filter.2 ⟨mem_univ l, hC⟩ : l ∈ nb T C i)
      rwa [ite_eq_left ⟨hi, hl⟩] at h2
    · exact sum_nonneg h0
  refine (sampleMean_mono fun S _ => h1 S).trans ?_
  rw [sampleMean_sum]
  have h2 : ∀ l ∈ nb T C i, sampleMean k (fun S => if i ∈ S ∧ l ∈ S then (1 : ℝ) else 0) ≤ frac k n ^ 2 :=
    fun l hl => by
      rw [sampleMean_pair hn (ne_of_mem_nb hT.le hd hl).symm]
      exact incP_two_le hn (by omega)
  refine (sum_le_sum h2).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have h3 := mul_le_mul_of_nonneg_right (card_nb_le hT hq0 hK i) hq0.le
  linarith

end SemicircleCriterionSparseRandomPrincipalSubmatrices

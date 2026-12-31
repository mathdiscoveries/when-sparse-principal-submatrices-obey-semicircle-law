/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Means

/-!
# The diagonal entries of all powers converge

The induction on the order of the power. Given the vanishing fourth moments and the means of all lower
orders, the diagonal entries of the next power converge in mean square to a constant, and its off-diagonal
entries have vanishing fourth moments. The constants satisfy the recursion of the semicircle moments.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology

variable {n : ℕ → ℕ} {u : ℕ → ℝ} {B : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {K s : ℝ}

theorem bern_sq_eq {ι : Type} [Fintype ι] [DecidableEq ι] (u : ℝ) (f : Finset ι → ℝ) (c : ℝ) :
    bern u (fun S => (f S - c) ^ 2) = bern u (fun S => (f S - bern u f) ^ 2) + (bern u f - c) ^ 2 := by
  have h2 : ∀ c : ℝ, bern u (fun S => (f S - c) ^ 2) =
      bern u (fun S => f S ^ 2) - 2 * c * bern u f + c ^ 2 := by
    intro c
    have : (fun S => (f S - c) ^ 2) = fun S => (f S ^ 2 - (2 * c) * f S) + c ^ 2 := by ext S; ring
    rw [this, bern_add (f := fun S => f S ^ 2 - (2 * c) * f S), bern_sub, bern_mul_left, bern_const]
  rw [h2, h2]; ring

theorem diag_step (H : IsRed n u B K s) {c : ℕ → ℝ} {h : ℕ} (hc : c (h + 1) = s * bet c h)
    (hP : ∀ a < h + 1, OffNull u B a) (hN : MeanLim u B c h) : DiagLim u B c (h + 1) := by
  have hu := fun j => H.par.pos j
  have hu1 := fun j => H.par.le_one j
  have hn : ∀ j, (0 : ℝ) < n j := fun j => by exact_mod_cast H.par.size j
  have hK0 : 0 < K := lt_of_lt_of_le one_pos H.one_le
  refine ⟨((H.diag_bdd (h + 1)).add H.par (bdd_const H.par (-c (h + 1)))).mono H.par fun j S i _ => by
    rw [sub_eq_add_neg], ?_⟩
  have hlim := (diag_var H hP).add ((Tendsto.const_mul (2 * K) hN).add
    (H.rowlim.const_mul (2 * bet c h ^ 2)))
  simp only [mul_zero, add_zero] at hlim
  refine squeeze_zero (fun j => vav_nonneg (hu j) (hu1 j) fun _ _ _ => sq_nonneg _) (fun j => ?_) hlim
  rw [vav_eq (hu j), Fintype.card_fin]
  simp only [bern_sq_eq (u j) (fun S => (pad (insert _ S) (B j) ^ (h + 1)) _ _) (c (h + 1))]
  rw [sum_add_distrib, mul_add]
  refine add_le_add le_rfl ?_
  have key : ∀ i, (bern (u j) (fun S => (pad (insert i S) (B j) ^ (h + 1)) i i) - c (h + 1)) ^ 2 ≤
      2 * K * (u j * ∑ l ∈ univ.erase i, (Nm (u j) (B j) h i l - bet c h * B j i l) ^ 2) +
        2 * bet c h ^ 2 * (u j * ∑ l, B j i l ^ 2 - s) ^ 2 := by
    intro i
    rw [diag_mean _ (H.symm j) (H.diag j), hc]
    set X : Fin (n j) → ℝ := fun l => Nm (u j) (B j) h i l - bet c h * B j i l
    have e1 : u j * ∑ l ∈ univ.erase i, B j i l * Nm (u j) (B j) h i l - s * bet c h =
        u j * ∑ l ∈ univ.erase i, B j i l * X l + bet c h * (u j * ∑ l, B j i l ^ 2 - s) := by
      rw [← add_sum_erase univ (fun l => B j i l ^ 2) (mem_univ i), H.diag j i]
      have : ∑ l ∈ univ.erase i, B j i l * Nm (u j) (B j) h i l =
          ∑ l ∈ univ.erase i, B j i l * X l + bet c h * ∑ l ∈ univ.erase i, B j i l ^ 2 := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun l _ => by simp only [X]; ring
      rw [this]; ring
    have e2 : (u j * ∑ l ∈ univ.erase i, B j i l * X l) ^ 2 ≤
        K * (u j * ∑ l ∈ univ.erase i, X l ^ 2) := by
      have h1 := sum_mul_sq_le_sq_mul_sq (univ.erase i) (B j i) X
      have h2 : u j * ∑ l ∈ univ.erase i, B j i l ^ 2 ≤ K :=
        (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
          fun _ _ _ => sq_nonneg _) (hu j).le).trans (H.row j i)
      have h3 : 0 ≤ u j * ∑ l ∈ univ.erase i, X l ^ 2 :=
        mul_nonneg (hu j).le (sum_nonneg fun _ _ => sq_nonneg _)
      calc _ = u j ^ 2 * (∑ l ∈ univ.erase i, B j i l * X l) ^ 2 := mul_pow _ _ _
        _ ≤ u j ^ 2 * ((∑ l ∈ univ.erase i, B j i l ^ 2) * ∑ l ∈ univ.erase i, X l ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = (u j * ∑ l ∈ univ.erase i, B j i l ^ 2) * (u j * ∑ l ∈ univ.erase i, X l ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 h3
    rw [e1]
    nlinarith [sq_nonneg (u j * ∑ l ∈ univ.erase i, B j i l * X l -
      bet c h * (u j * ∑ l, B j i l ^ 2 - s))]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => key i) (by positivity)).trans_eq ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, nz, Fintype.card_fin]
  have := (hn j).ne'
  field_simp

/-- The normalized sum over ordered pairs of different indices. -/
def navg {ι : Type} [Fintype ι] [DecidableEq ι] (u : ℝ) (M : ι → ι → ℝ) : ℝ :=
  u / Fintype.card ι * ∑ i, ∑ l ∈ univ.erase i, M i l

theorem navg_mono {ι : Type} [Fintype ι] [DecidableEq ι] {u : ℝ} (h0 : 0 ≤ u) {M M' : ι → ι → ℝ}
    (h : ∀ i l, M i l ≤ M' i l) : navg u M ≤ navg u M' :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun l _ => h i l)
    (div_nonneg h0 (Nat.cast_nonneg _))

theorem navg_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] {u : ℝ} (h0 : 0 ≤ u) {M : ι → ι → ℝ}
    (h : ∀ i l, 0 ≤ M i l) : 0 ≤ navg u M :=
  mul_nonneg (div_nonneg h0 (Nat.cast_nonneg _)) (sum_nonneg fun i _ => sum_nonneg fun l _ => h i l)

theorem navg_add {ι : Type} [Fintype ι] [DecidableEq ι] (u : ℝ) (M M' : ι → ι → ℝ) :
    navg u (fun i l => M i l + M' i l) = navg u M + navg u M' := by
  simp only [navg, sum_add_distrib, mul_add]

theorem navg_mul_left {ι : Type} [Fintype ι] [DecidableEq ι] (u c : ℝ) (M : ι → ι → ℝ) :
    navg u (fun i l => c * M i l) = c * navg u M := by
  simp only [navg, ← mul_sum]; ring

theorem navg_cs {ι : Type} [Fintype ι] [DecidableEq ι] (u : ℝ) (M M' : ι → ι → ℝ) :
    navg u (fun i l => M i l * M' i l) ^ 2 ≤ navg u (fun i l => M i l ^ 2) *
      navg u fun i l => M' i l ^ 2 := by
  have h1 : ∀ M : ι → ι → ℝ, ∑ i, ∑ l ∈ univ.erase i, M i l =
      ∑ x ∈ (univ : Finset ι).sigma fun i => univ.erase i, M x.1 x.2 := fun M => by rw [sum_sigma]
  have h2 := sum_mul_sq_le_sq_mul_sq ((univ : Finset ι).sigma fun i => univ.erase i)
    (fun x => M x.1 x.2) fun x => M' x.1 x.2
  simp only [navg, h1]
  calc _ = (u / Fintype.card ι) ^ 2 * (∑ x ∈ (univ : Finset ι).sigma fun i => univ.erase i,
        M x.1 x.2 * M' x.1 x.2) ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring

theorem navg_bern {ι : Type} [Fintype ι] [DecidableEq ι] {u : ℝ} (h0 : 0 < u)
    (X : Finset ι → ι → ι → ℝ) :
    navg u (fun i l => bern u fun S => X (insert i (insert l S)) i l) = pav u X := by
  rw [pav_eq h0, navg]

theorem even_pow_add_le (a b : ℝ) : (a + b) ^ 8 ≤ 2 ^ 8 * (a ^ 8 + b ^ 8) := by
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h2 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  have h3 : (a ^ 4 + b ^ 4) ^ 2 ≤ 2 * (a ^ 8 + b ^ 8) := by nlinarith [sq_nonneg (a ^ 4 - b ^ 4)]
  have h0 : 0 ≤ a ^ 8 + b ^ 8 := by positivity
  calc (a + b) ^ 8 = ((a + b) ^ 2) ^ 4 := by ring
    _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 4 := pow_le_pow_left₀ (sq_nonneg _) h1 4
    _ = 16 * ((a ^ 2 + b ^ 2) ^ 2) ^ 2 := by ring
    _ ≤ 16 * (2 * (a ^ 4 + b ^ 4)) ^ 2 := by gcongr
    _ = 64 * (a ^ 4 + b ^ 4) ^ 2 := by ring
    _ ≤ 64 * (2 * (a ^ 8 + b ^ 8)) := by gcongr
    _ ≤ _ := by linarith

/-- The fourth powers of the means tend to zero. -/
theorem mean_four (H : IsRed n u B K s) {c : ℕ → ℝ} {h : ℕ} (hN : MeanLim u B c h) :
    Tendsto (fun j => navg (u j) fun i l => Nm (u j) (B j) h i l ^ 4) atTop (𝓝 0) := by
  have hu := fun j => H.par.pos j
  have hu1 := fun j => H.par.le_one j
  have hK0 : 0 < K := lt_of_lt_of_le one_pos H.one_le
  set β := bet c h
  obtain ⟨C, hC0, hC⟩ := ((H.ker h).row.pow H.par 4).bound H.par
  have hB8 : ∀ j, navg (u j) (fun i l => B j i l ^ 8) ≤ K ^ 7 := by
    intro j
    have h1 := H.nz_B j
    calc _ ≤ navg (u j) (fun i l => K ^ 6 * B j i l ^ 2) := by
          refine navg_mono (hu j).le fun i l => ?_
          have : B j i l ^ 6 ≤ K ^ 6 := by
            rw [← (by decide : Even 6).pow_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (H.ent j i l) 6
          calc _ = B j i l ^ 6 * B j i l ^ 2 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right this (sq_nonneg _)
      _ = K ^ 6 * nz (u j) (B j) := navg_mul_left _ _ _
      _ ≤ K ^ 6 * K := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hN8 : ∀ j, navg (u j) (fun i l => Nm (u j) (B j) h i l ^ 8) ≤ C := by
    intro j
    have h1 : navg (u j) (fun i l => Nm (u j) (B j) h i l ^ 8) ≤
        navg (u j) fun i l => bern (u j) fun S => (pad (insert i (insert l S)) (B j) ^ h) i l ^ 8 := by
      refine navg_mono (hu j).le fun i l => ?_
      have a1 := sq_bern_le (hu j).le (hu1 j) fun S => (pad (insert i (insert l S)) (B j) ^ h) i l
      have a2 := sq_bern_le (hu j).le (hu1 j) fun S => (pad (insert i (insert l S)) (B j) ^ h) i l ^ 2
      have a3 := sq_bern_le (hu j).le (hu1 j) fun S =>
        ((pad (insert i (insert l S)) (B j) ^ h) i l ^ 2) ^ 2
      have a4 : Nm (u j) (B j) h i l ^ 2 ≤ _ := a1
      have b1 := pow_le_pow_left₀ (sq_nonneg _) a4 4
      have b2 := pow_le_pow_left₀ (sq_nonneg _) a2 2
      calc Nm (u j) (B j) h i l ^ 8 = (Nm (u j) (B j) h i l ^ 2) ^ 4 := by ring
        _ ≤ _ := b1
        _ = ((bern (u j) fun S => (pad (insert i (insert l S)) (B j) ^ h) i l ^ 2) ^ 2) ^ 2 := by ring
        _ ≤ _ := b2
        _ ≤ _ := a3
        _ = _ := by congr 1; ext S; ring
    rw [navg_bern (hu j) fun S i l => (pad S (B j) ^ h) i l ^ 8] at h1
    refine (h1.trans ?_).trans (hC j)
    refine vav_mono (hu j) (hu1 j) fun S i _ => ?_
    refine (sum_le_sum_of_subset_of_nonneg (erase_subset i S) fun _ _ _ => by positivity).trans ?_
    calc _ = ∑ l ∈ S, ((pad S (B j) ^ h) i l ^ 2) ^ 4 := sum_congr rfl fun l _ => by ring
      _ ≤ _ := by
        have h2 : ∀ f : Fin (n j) → ℝ, (∀ l, 0 ≤ f l) → ∑ l ∈ S, f l ^ 4 ≤ (∑ l ∈ S, f l) ^ 4 := by
          intro f hf
          calc _ = ∑ l ∈ S, (f l ^ 2) ^ 2 := sum_congr rfl fun l _ => by ring
            _ ≤ (∑ l ∈ S, f l ^ 2) ^ 2 := sum_sq_le_sq_sum_of_nonneg fun l _ => sq_nonneg _
            _ ≤ ((∑ l ∈ S, f l) ^ 2) ^ 2 := pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _)
                (sum_sq_le_sq_sum_of_nonneg fun l _ => hf l) 2
            _ = _ := by ring
        exact h2 _ fun l => sq_nonneg _
  set X : ∀ j, Fin (n j) → Fin (n j) → ℝ := fun j i l => Nm (u j) (B j) h i l - β * B j i l
  have hX8 : ∀ j, navg (u j) (fun i l => X j i l ^ 8) ≤ 2 ^ 8 * (C + β ^ 8 * K ^ 7) := by
    intro j
    calc _ ≤ navg (u j) fun i l => 2 ^ 8 * (Nm (u j) (B j) h i l ^ 8 + β ^ 8 * B j i l ^ 8) := by
          refine navg_mono (hu j).le fun i l => ?_
          have := even_pow_add_le (Nm (u j) (B j) h i l) (-(β * B j i l))
          calc _ = (Nm (u j) (B j) h i l + -(β * B j i l)) ^ 8 := by simp only [X]; ring
            _ ≤ _ := this
            _ = _ := by ring
      _ = 2 ^ 8 * (navg (u j) (fun i l => Nm (u j) (B j) h i l ^ 8) +
            β ^ 8 * navg (u j) fun i l => B j i l ^ 8) := by
          rw [navg_mul_left, navg_add, navg_mul_left]
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left (hB8 j) (by positivity : 0 ≤ β ^ 8)
          have := hN8 j
          gcongr
  obtain ⟨D, hD⟩ : ∃ D, ∀ j, nz (u j) (X j) ≤ D := by
    obtain ⟨D, hD⟩ := hN.bddAbove_range
    exact ⟨D, fun j => hD ⟨j, rfl⟩⟩
  have hX4 : Tendsto (fun j => navg (u j) fun i l => X j i l ^ 4) atTop (𝓝 0) := by
    refine tendsto_of_sq_le (b := fun j => nz (u j) (X j)) (C := D + 2 ^ 8 * (C + β ^ 8 * K ^ 7))
      (fun j => navg_nonneg (hu j).le fun _ _ => by positivity) (fun j => ?_) hN
    have h1 := navg_cs (u j) (X j) fun i l => X j i l ^ 3
    have h2 : navg (u j) (fun i l => (X j i l ^ 3) ^ 2) ≤ D + 2 ^ 8 * (C + β ^ 8 * K ^ 7) := by
      refine le_trans (navg_mono (hu j).le fun i l => ?_) ((navg_add _ _ _).le.trans
        (add_le_add (hD j) (hX8 j)))
      have : 0 ≤ X j i l ^ 2 * (X j i l ^ 2 - 1) ^ 2 * (X j i l ^ 2 + 1) := by positivity
      nlinarith [sq_nonneg (X j i l), sq_nonneg (X j i l ^ 3), sq_nonneg (X j i l ^ 2),
        sq_nonneg (X j i l ^ 4)]
    calc _ = navg (u j) (fun i l => X j i l * X j i l ^ 3) ^ 2 := by
          congr 2; ext i l; ring
      _ ≤ _ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (nz_nonneg (hu j).le _)
  have hB4 : Tendsto (fun j => navg (u j) fun i l => B j i l ^ 4) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => navg_nonneg (hu j).le fun _ _ => by positivity) (fun j => ?_) H.four
    rw [navg, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg
      (erase_subset _ _) fun _ _ _ => by positivity) (div_nonneg (hu j).le (Nat.cast_nonneg _))
  have hlim := (hX4.const_mul 8).add (hB4.const_mul (8 * β ^ 4))
  simp only [mul_zero, add_zero] at hlim
  refine squeeze_zero (fun j => navg_nonneg (hu j).le fun _ _ => by positivity) (fun j => ?_) hlim
  rw [← navg_mul_left, ← navg_mul_left, ← navg_add]
  refine navg_mono (hu j).le fun i l => ?_
  have h1 : Nm (u j) (B j) h i l = X j i l + β * B j i l := by simp only [X]; ring
  have h2 : ∀ a b : ℝ, (a + b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := fun a b => by
    have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
    have h3 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  rw [h1]
  refine (h2 _ _).trans_eq ?_
  ring

/-- The off-diagonal entries of the power `h` have vanishing fourth moments. -/
theorem off_step (H : IsRed n u B K s) {c : ℕ → ℝ} {h : ℕ} (hP : ∀ a < h, OffNull u B a)
    (hN : MeanLim u B c h) : OffNull u B h := by
  have hu := fun j => H.par.pos j
  have hu1 := fun j => H.par.le_one j
  obtain ⟨t1, t2, t3⟩ := trees_null H hP
  have hlim := (((t1.const_mul 8).add (t2.const_mul 2)).add (t3.const_mul 2)).add
    ((mean_four H hN).const_mul 2)
  simp only [mul_zero, add_zero] at hlim
  refine squeeze_zero (fun j => pav_nonneg (hu j) (hu1 j) fun _ _ _ => by positivity) (fun j => ?_) hlim
  rw [← navg_bern (hu j), ← navg_bern (hu j), ← navg_bern (hu j), ← navg_bern (hu j), ← navg_mul_left,
    ← navg_mul_left, ← navg_mul_left, ← navg_mul_left, ← navg_add, ← navg_add, ← navg_add, navg, navg]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun m hm => ?_)
    (div_nonneg (hu j).le (Nat.cast_nonneg _))
  have him : i ≠ m := (mem_erase.1 hm).1.symm
  set E := bern (ι := Fin (n j)) (u j) with hE
  set T : Finset (Fin (n j)) → Finset (Fin (n j)) := fun S => insert i (insert m S)
  set U : Finset (Fin (n j)) → ℝ := fun T => (pad T (B j) ^ h) i m
  set R : Finset (Fin (n j)) → Finset (Fin (n j)) := fun S => ((T S).erase i).erase m
  have hd : ∀ S, ∀ l ∈ R S, (U (T S) - U ((T S).erase l)) ^ 2 ≤ dd (B j) h (T S) i m l := by
    intro S l hl
    have h1 := mem_erase.1 hl
    have h2 := mem_erase.1 h1.2
    exact del_sq_le (B j) _ h2.2 (Ne.symm h2.1) (Ne.symm h1.1) h
  have hv1 : E (fun S => (U (T S) - E fun S => U (T S)) ^ 2) ≤
      E fun S => ∑ l ∈ R S, dd (B j) h (T S) i m l :=
    (bern_var_two (hu j).le (hu1 j) i m U).trans
      (bern_mono (hu j).le (hu1 j) fun S => sum_le_sum fun l hl => hd S l hl)
  have hv2 : E (fun S => (U (T S) ^ 2 - E fun S => U (T S) ^ 2) ^ 2) ≤
      8 * E (fun S => ∑ l ∈ R S, U (T S) ^ 2 * dd (B j) h (T S) i m l) +
        2 * E fun S => ∑ l ∈ R S, dd (B j) h (T S) i m l ^ 2 := by
    refine (bern_var_two (hu j).le (hu1 j) i m fun T => U T ^ 2).trans ?_
    rw [hE, ← bern_mul_left, ← bern_mul_left, ← bern_add]
    refine bern_mono (hu j).le (hu1 j) fun S => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun l hl => ?_
    have h1 := hd S l hl
    set x := U (T S)
    set y := U ((T S).erase l)
    have h2 : (x ^ 2 - y ^ 2) ^ 2 ≤ 8 * (x ^ 2 * (x - y) ^ 2) + 2 * ((x - y) ^ 2) ^ 2 := by
      have : (x ^ 2 - y ^ 2) ^ 2 = (x - y) ^ 2 * (2 * x - (x - y)) ^ 2 := by ring
      rw [this]
      nlinarith [mul_nonneg (sq_nonneg (x - y)) (sq_nonneg (2 * x + (x - y)))]
    refine h2.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) (by norm_num)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h1 2) (by norm_num)
  have hv3 : (E fun S => ∑ l ∈ R S, dd (B j) h (T S) i m l) ^ 2 ≤
      E fun S => (∑ l ∈ R S, dd (B j) h (T S) i m l) ^ 2 := sq_bern_le (hu j).le (hu1 j) _
  have e1 := bern_sq_eq (u j) (fun S => U (T S)) 0
  have e2 := bern_sq_eq (u j) (fun S => U (T S) ^ 2) 0
  simp only [sub_zero] at e1 e2
  have e3 : (fun S => (U (T S) ^ 2) ^ 2) = fun S => U (T S) ^ 4 := by ext S; ring
  rw [e3] at e2
  rw [← hE] at e1 e2
  have hv0 : 0 ≤ E fun S => (U (T S) - E fun S => U (T S)) ^ 2 :=
    bern_nonneg (hu j).le (hu1 j) fun S => sq_nonneg _
  have hNm : Nm (u j) (B j) h i m = E fun S => U (T S) := rfl
  rw [hNm]
  change E (fun S => U (T S) ^ 4) ≤ _
  set v := E fun S => (U (T S) - E fun S => U (T S)) ^ 2
  set w := E fun S => ∑ l ∈ R S, dd (B j) h (T S) i m l
  have hvw : v ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hv0 hv1 2
  change _ ≤ 8 * E (fun S => ∑ l ∈ R S, U (T S) ^ 2 * dd (B j) h (T S) i m l) +
        2 * E (fun S => ∑ l ∈ R S, dd (B j) h (T S) i m l ^ 2) +
        2 * E (fun S => (∑ l ∈ R S, dd (B j) h (T S) i m l) ^ 2) + 2 * E (fun S => U (T S)) ^ 4
  have e4 : E (fun S => U (T S) ^ 2) ^ 2 ≤ 2 * v ^ 2 + 2 * E (fun S => U (T S)) ^ 4 := by
    rw [e1]; nlinarith [sq_nonneg (v - (E fun S => U (T S)) ^ 2)]
  rw [e2]
  linarith

/-- **The power recursion.** The diagonal entries of the power `h` tend to `c h`, the off-diagonal entries
have vanishing fourth moments, and their means are close to a multiple of `B`. -/
theorem power_recursion (H : IsRed n u B K s) {c : ℕ → ℝ} (h0 : c 0 = 1)
    (hc : ∀ h, c (h + 1) = s * bet c h) (h : ℕ) :
    DiagLim u B c h ∧ OffNull u B h ∧ MeanLim u B c h := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    have hA : DiagLim u B c h := by
      rcases h with _ | h
      · have hz : ∀ j S i, (pad S (B j) ^ 0) i i - c 0 = 0 := fun j S i => by simp [h0]
        have := bdd_const (n := n) H.par 0
        refine ⟨this.mono H.par fun j S i _ => by rw [hz], ?_⟩
        simp only [hz]
        have h2 : ∀ j, vav (u j) (fun (_ : Finset (Fin (n j))) _ => (0 : ℝ) ^ 2) = 0 := fun j => by
          simp [vav, bern_const]
        simp only [h2]; exact tendsto_const_nhds
      · exact diag_step H (hc h) (fun a ha => (ih a ha).2.1) (ih h (Nat.lt_succ_self h)).2.2
    have hN := mean_step H (fun a ha => (ih a ha).1) fun a ha => (ih a ha).2.2
    exact ⟨hA, off_step H (fun a ha => (ih a ha).2.1) hN, hN⟩

end SemicircleCriterionSparseRandomPrincipalSubmatrices

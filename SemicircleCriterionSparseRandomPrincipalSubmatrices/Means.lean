/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Fluct

/-!
# Mean entries of a power

The conditional mean of an off-diagonal entry of a power, given that both indices are sampled. An exact
identity expresses the walks that never return to the first index by the means of lower order, and the means
of order `h` are close to a multiple of the matrix itself.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The mean of `(V^h)_il` when `i` and `l` are sampled. -/
def Nm (u : ℝ) (B : Matrix ι ι ℝ) (h : ℕ) (i l : ι) : ℝ :=
  bern u fun S => (pad (insert i (insert l S)) B ^ h) i l

/-- The mean of the walks from `i` to `l` that never return to `i`. -/
def Fb (u : ℝ) (B : Matrix ι ι ℝ) (b : ℕ) (i l : ι) : ℝ :=
  bern u fun S => phi B (insert i (insert l S)) i l b

/-- The squared seminorm `(u / n) ∑_{i ≠ l} M_il²`. -/
def nz (u : ℝ) (M : ι → ι → ℝ) : ℝ :=
  u / Fintype.card ι * ∑ i, ∑ l ∈ univ.erase i, M i l ^ 2

theorem bern_mem_insert (u : ℝ) {i l : ι} (h : l ≠ i) (g : Finset ι → ℝ) :
    bern u (fun S => if l ∈ insert i S then g (insert i S) else 0) =
      u * bern u fun S => g (insert i (insert l S)) := by
  rw [← bern_mem u l fun S => g (insert i S)]
  congr 1; ext S; simp [h]

theorem diag_mean (u : ℝ) {B : Matrix ι ι ℝ} (hB : B.IsSymm) (hd : ∀ i, B i i = 0) (h : ℕ) (i : ι) :
    bern u (fun S => (pad (insert i S) B ^ (h + 1)) i i) =
      u * ∑ l ∈ univ.erase i, B i l * Nm u B h i l := by
  have h1 : ∀ S : Finset ι, (pad (insert i S) B ^ (h + 1)) i i = ∑ l ∈ univ.erase i,
      if l ∈ insert i S then B i l * (pad (insert i S) B ^ h) i l else 0 := by
    intro S
    rw [pow_succ, Matrix.mul_apply, ← add_sum_erase _ _ (mem_univ i), pad_apply, hd, ite_self, mul_zero,
      zero_add]
    refine sum_congr rfl fun l _ => ?_
    by_cases hl : l ∈ insert i S
    · rw [pad_of_mem _ hl (mem_insert_self i S), ite_eq_left hl, hB.apply i l, mul_comm]
    · rw [pad_left _ hl, mul_zero, ite_eq_right hl]
  simp only [h1]
  rw [bern_sum, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [bern_mem_insert u (mem_erase.1 hl).1 fun T => B i l * (pad T B ^ h) i l, bern_mul_left, Nm]

/-- The sum of `B_im (V^b)_mj` over the sampled `m`. -/
def gg (B : Matrix ι ι ℝ) (b : ℕ) (i j : ι) (T : Finset ι) : ℝ :=
  ∑ m, if m ∈ T then B i m * (pad T B ^ b) m j else 0

theorem phi_eq_gg (B : Matrix ι ι ℝ) (b : ℕ) {i j : ι} (hij : i ≠ j) (S : Finset ι) :
    phi B (insert i (insert j S)) i j b = gg B b i j (insert j (S.erase i)) := by
  rw [phi, erase_insert_eq_erase, erase_insert_comm hij, gg, dotProduct]
  refine sum_congr rfl fun m _ => ?_
  rw [mulVec_single_one, col_apply, rowOn]
  split_ifs <;> simp

theorem pow_eq_gg (B : Matrix ι ι ℝ) (b : ℕ) {i j : ι} {T : Finset ι} (hi : i ∈ T) :
    (pad T B ^ (b + 1)) i j = gg B b i j T := by
  rw [pow_succ', Matrix.mul_apply, gg]
  refine sum_congr rfl fun m _ => ?_
  by_cases hm : m ∈ T
  · rw [pad_of_mem _ hi hm, ite_eq_left hm]
  · rw [pad_right _ hm, zero_mul, ite_eq_right hm]

/-- The exact identity for the means of the walks without return. -/
theorem mean_identity (u : ℝ) (B : Matrix ι ι ℝ) (b : ℕ) {i j : ι} (hij : i ≠ j) :
    (1 - u) * Fb u B b i j + u * Nm u B (b + 1) i j =
      B i j * bern u (fun S => (pad (insert j S) B ^ b) j j) +
        u * ∑ l ∈ univ.erase j, B i l * Nm u B b l j := by
  have h1 : bern u (fun S => gg B b i j (insert j S)) = u * Nm u B (b + 1) i j +
      (1 - u) * Fb u B b i j := by
    rw [bern_split u i, Nm, Fb]
    congr 2
    · congr 1; ext S
      rw [pow_eq_gg B b (mem_insert_self _ _), Finset.insert_comm]
    · congr 1; ext S; rw [phi_eq_gg B b hij]
  have h2 : bern u (fun S => gg B b i j (insert j S)) =
      B i j * bern u (fun S => (pad (insert j S) B ^ b) j j) +
        u * ∑ l ∈ univ.erase j, B i l * Nm u B b l j := by
    simp only [gg]
    rw [bern_sum, ← add_sum_erase _ _ (mem_univ j)]
    congr 1
    · simp only [mem_insert_self, ite_true, bern_mul_left]
    · rw [mul_sum]
      refine sum_congr rfl fun l hl => ?_
      rw [bern_mem_insert u (mem_erase.1 hl).1 fun T => B i l * (pad T B ^ b) l j, bern_mul_left, Nm]
      congr 3; ext S; rw [Finset.insert_comm]
  linarith

theorem Nm_eq_sum (u : ℝ) (B : Matrix ι ι ℝ) (h : ℕ) {i j : ι} (hij : i ≠ j) :
    Nm u B h i j = ∑ a ∈ range h, bern u fun S => (pad (insert i (insert j S)) B ^ a) i i *
      phi B (insert i (insert j S)) i j (h - 1 - a) := by
  rw [Nm, ← bern_sum]
  congr 1; ext S
  exact visit_self B _ (mem_insert_self _ _) hij.symm h

theorem nz_nonneg {u : ℝ} (h0 : 0 ≤ u) (M : ι → ι → ℝ) : 0 ≤ nz u M :=
  mul_nonneg (div_nonneg h0 (Nat.cast_nonneg _)) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

theorem nz_mono {u : ℝ} (h0 : 0 ≤ u) {M M' : ι → ι → ℝ} (h : ∀ i l, i ≠ l → M i l ^ 2 ≤ M' i l ^ 2) :
    nz u M ≤ nz u M' :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun l hl =>
    h i l (mem_erase.1 hl).1.symm) (div_nonneg h0 (Nat.cast_nonneg _))

theorem nz_mul_left (u c : ℝ) (M : ι → ι → ℝ) : nz u (fun i l => c * M i l) = c ^ 2 * nz u M := by
  simp only [nz, mul_pow, ← mul_sum]; ring

theorem nz_add_le {u : ℝ} (h0 : 0 ≤ u) (M M' : ι → ι → ℝ) :
    nz u (fun i l => M i l + M' i l) ≤ 2 * nz u M + 2 * nz u M' := by
  have : 2 * nz u M + 2 * nz u M' = u / Fintype.card ι * ∑ i, ∑ l ∈ univ.erase i,
      (2 * M i l ^ 2 + 2 * M' i l ^ 2) := by
    simp only [nz, sum_add_distrib, ← mul_sum]; ring
  rw [this]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun l _ => ?_)
    (div_nonneg h0 (Nat.cast_nonneg _))
  nlinarith [sq_nonneg (M i l - M' i l)]

theorem nz_bern_le {u : ℝ} (h0 : 0 < u) (h1 : u ≤ 1) (X : Finset ι → ι → ι → ℝ) :
    nz u (fun i l => bern u fun S => X (insert i (insert l S)) i l) ≤
      pav u fun S i l => X S i l ^ 2 := by
  rw [pav_eq h0, nz]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun l _ =>
    sq_bern_le h0.le h1 _) (div_nonneg h0.le (Nat.cast_nonneg _))

theorem nz_le_full {u : ℝ} (h0 : 0 ≤ u) (M : ι → ι → ℝ) :
    nz u M ≤ u / Fintype.card ι * ∑ i, ∑ l, M i l ^ 2 :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
    fun _ _ _ => sq_nonneg _) (div_nonneg h0 (Nat.cast_nonneg _))

end

variable {n : ℕ → ℕ} {u : ℕ → ℝ} {B : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {K s : ℝ}

/-- The squared seminorms tend to zero. -/
def NZ (u : ℕ → ℝ) (M : ∀ j, Fin (n j) → Fin (n j) → ℝ) : Prop :=
  Tendsto (fun j => nz (u j) (M j)) atTop (𝓝 0)

theorem NZ.mono (h : IsPar n u) {M M' : ∀ j, Fin (n j) → Fin (n j) → ℝ} (hM : NZ u M')
    (H : ∀ j i l, i ≠ l → M j i l ^ 2 ≤ M' j i l ^ 2) : NZ u M :=
  squeeze_zero (fun j => nz_nonneg (h.pos j).le _) (fun j => nz_mono (h.pos j).le (H j)) hM

theorem NZ.add (h : IsPar n u) {M M' : ∀ j, Fin (n j) → Fin (n j) → ℝ} (hM : NZ u M) (hM' : NZ u M') :
    NZ u (fun j i l => M j i l + M' j i l) := by
  refine squeeze_zero (fun j => nz_nonneg (h.pos j).le _) (fun j => nz_add_le (h.pos j).le _ _) ?_
  simpa using (hM.const_mul 2).add (hM'.const_mul 2)

theorem NZ.mul (h : IsPar n u) {M : ∀ j, Fin (n j) → Fin (n j) → ℝ} (hM : NZ u M) {t : ℕ → ℝ} {C : ℝ}
    (ht : ∀ j, t j ^ 2 ≤ C) : NZ u (fun j i l => t j * M j i l) := by
  refine squeeze_zero (g := fun j => C * nz (u j) (M j)) (fun j => nz_nonneg (h.pos j).le _)
    (fun j => ?_) (by simpa using Tendsto.const_mul C hM)
  rw [nz_mul_left]
  exact mul_le_mul_of_nonneg_right (ht j) (nz_nonneg (h.pos j).le _)

theorem NZ.sum (h : IsPar n u) {β : Type} (s : Finset β) {M : β → ∀ j, Fin (n j) → Fin (n j) → ℝ}
    (hM : ∀ b ∈ s, NZ u (M b)) : NZ u (fun j i l => ∑ b ∈ s, M b j i l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [NZ, nz]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hM a (mem_insert_self _ _)).add h (ih fun b hb => hM b (mem_insert_of_mem hb))

theorem IsRed.nz_u (H : IsRed n u B K s) {M : ∀ j, Fin (n j) → Fin (n j) → ℝ} {C : ℝ}
    (hM : ∀ j, nz (u j) (M j) ≤ C) : NZ u (fun j i l => u j * M j i l) := by
  have h2 : Tendsto (fun j => u j ^ 2 * C) atTop (𝓝 0) := by
    simpa using (H.small.pow 2).mul_const C
  refine squeeze_zero (fun j => nz_nonneg (H.par.pos j).le _) (fun j => ?_) h2
  rw [nz_mul_left]
  exact mul_le_mul_of_nonneg_left (hM j) (sq_nonneg _)

theorem IsRed.nz_B (H : IsRed n u B K s) (j : ℕ) : nz (u j) (B j) ≤ K := by
  have hn : (0 : ℝ) < n j := by exact_mod_cast H.par.size j
  refine (nz_le_full (H.par.pos j).le _).trans ?_
  rw [Fintype.card_fin, div_mul_eq_mul_div, div_le_iff₀ hn, mul_comm K]
  exact H.sum_sq_le j

theorem IsRed.nz_Nm (H : IsRed n u B K s) (h : ℕ) : ∃ C, ∀ j, nz (u j) (Nm (u j) (B j) h) ≤ C := by
  obtain ⟨C, -, hC⟩ := (H.ker h).row.bound H.par
  refine ⟨C, fun j => ((nz_bern_le (H.par.pos j) (H.par.le_one j)
    fun S i l => (pad S (B j) ^ h) i l).trans ?_).trans (hC j)⟩
  exact vav_mono (H.par.pos j) (H.par.le_one j) fun S i _ =>
    sum_le_sum_of_subset_of_nonneg (erase_subset i S) fun _ _ _ => sq_nonneg _

/-- The numbers `β_h = ∑_{a + b = h - 1} c_a c_b`. -/
def bet (c : ℕ → ℝ) (h : ℕ) : ℝ := ∑ a ∈ range h, c a * c (h - 1 - a)

/-- The two induction hypotheses at the order `h`: diagonal entries and means. -/
def DiagLim (u : ℕ → ℝ) (B : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (c : ℕ → ℝ) (h : ℕ) : Prop :=
  Null u fun j S i => (pad S (B j) ^ h) i i - c h

def MeanLim (u : ℕ → ℝ) (B : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (c : ℕ → ℝ) (h : ℕ) : Prop :=
  NZ u fun j i l => Nm (u j) (B j) h i l - bet c h * B j i l

/-- The means of the walks without return. -/
theorem Fb_lim (H : IsRed n u B K s) {c : ℕ → ℝ} {b : ℕ} (hA : DiagLim u B c b)
    (hN : MeanLim u B c b) : NZ u fun j i l => Fb (u j) (B j) b i l - c b * B j i l := by
  have hu := fun j => H.par.pos j
  have hu1 := fun j => H.par.le_one j
  have hn : ∀ j, (0 : ℝ) < n j := fun j => by exact_mod_cast H.par.size j
  have hK0 : 0 < K := lt_of_lt_of_le one_pos H.one_le
  -- the first step onto the end point
  have t1 : NZ u fun j i l => B j i l *
      (bern (u j) (fun S => (pad (insert l S) (B j) ^ b) l l) - c b) := by
    refine squeeze_zero (g := fun j => K * vav (u j) fun S i => ((pad S (B j) ^ b) i i - c b) ^ 2)
      (fun j => nz_nonneg (hu j).le _) (fun j => ?_) (by simpa using hA.2.const_mul K)
    refine (nz_le_full (hu j).le _).trans ?_
    rw [vav_eq (hu j), Fintype.card_fin]
    have h1 : ∀ l, (bern (u j) (fun S => (pad (insert l S) (B j) ^ b) l l) - c b) ^ 2 ≤
        bern (u j) fun S => ((pad (insert l S) (B j) ^ b) l l - c b) ^ 2 := by
      intro l
      refine le_trans (le_of_eq ?_) (sq_bern_le (hu j).le (hu1 j) _)
      rw [bern_sub, bern_const]
    rw [sum_comm, div_mul_eq_mul_div, div_le_iff₀ (hn j)]
    calc _ = ∑ l, (u j * ∑ i, B j i l ^ 2) *
          (bern (u j) (fun S => (pad (insert l S) (B j) ^ b) l l) - c b) ^ 2 := by
          rw [mul_sum]
          refine sum_congr rfl fun l _ => ?_
          rw [mul_assoc, sum_mul]
          congr 1
          exact sum_congr rfl fun i _ => mul_pow _ _ _
      _ ≤ ∑ l, K * bern (u j) fun S => ((pad (insert l S) (B j) ^ b) l l - c b) ^ 2 := by
          refine sum_le_sum fun l _ => mul_le_mul ?_ (h1 l) (sq_nonneg _) hK0.le
          refine le_trans (le_of_eq ?_) (H.row j l)
          congr 1; exact sum_congr rfl fun i _ => by rw [(H.symm j).apply]
      _ = _ := by rw [← mul_sum]; have := (hn j).ne'; field_simp
  -- the remaining steps, through the means of order `b`
  let X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ := fun j =>
    Matrix.of fun i l => if i = l then 0 else Nm (u j) (B j) b i l - bet c b * B j i l
  have t2 : NZ u fun j i l => ((u j • B j) * X j) i l := by
    refine squeeze_zero (g := fun j => K ^ 2 * nz (u j)
      fun i l => Nm (u j) (B j) b i l - bet c b * B j i l)
      (fun j => nz_nonneg (hu j).le _) (fun j => ?_) (by simpa using Tendsto.const_mul (K ^ 2) hN)
    refine (nz_le_full (hu j).le _).trans ?_
    rw [nz, ← mul_assoc, mul_comm (K ^ 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hu j).le (Nat.cast_nonneg _))
    have h1 : ∀ l, ∑ i, ((u j • B j) * X j) i l ^ 2 ≤ K ^ 2 * ∑ i, X j i l ^ 2 := by
      intro l
      have := mulVec_sq_le ((H.symm j).smul (u j)) (H.op j) fun i => X j i l
      simp only [dotProduct, mulVec, ← sq] at this
      simpa only [Matrix.mul_apply] using this
    have h3 : ∑ i, ∑ l ∈ univ.erase i, (Nm (u j) (B j) b i l - bet c b * B j i l) ^ 2 =
        ∑ l, ∑ i ∈ univ.erase l, (Nm (u j) (B j) b i l - bet c b * B j i l) ^ 2 :=
      sum_comm' (by simp [ne_comm])
    rw [sum_comm, h3, mul_sum]
    refine sum_le_sum fun l _ => (h1 l).trans_eq ?_
    congr 1
    rw [← add_sum_erase _ _ (mem_univ l)]
    simp only [X, Matrix.of_apply, ite_true]
    rw [zero_pow two_ne_zero, zero_add]
    exact sum_congr rfl fun i hi => by rw [ite_eq_right (mem_erase.1 hi).1]
  have t3 : NZ u fun j i l => u j * (B j * B j) i l := by
    refine squeeze_zero (fun j => nz_nonneg (hu j).le _) (fun j => ?_) H.spec
    refine (nz_le_full (hu j).le _).trans (le_of_eq ?_)
    rw [Fintype.card_fin]
  obtain ⟨C, hC⟩ := H.nz_Nm (b + 1)
  have t4 := H.nz_u hC
  have t5 := H.nz_u H.nz_B
  have hall := (((t1.add H.par t2).add H.par (t3.mul H.par (t := fun _ => bet c b) fun _ => le_rfl)).add
    H.par (t4.mul H.par (t := fun _ => -1) fun _ => le_rfl)).add H.par
      (t5.mul H.par (t := fun _ => c b) fun _ => le_rfl)
  refine (hall.mul H.par (t := fun j => (1 - u j)⁻¹) (C := 4) fun j => ?_).mono H.par
    fun j i l hil => le_of_eq ?_
  · have h1 : (1 : ℝ) / 2 ≤ 1 - u j := by linarith [H.par.le j]
    have h2 : (1 - u j)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h3 : 0 ≤ (1 - u j)⁻¹ := inv_nonneg.2 (by linarith)
    nlinarith
  · have h1 : (1 - u j) ≠ 0 := by have := H.par.le j; intro h; linarith
    have h2 := mean_identity (u j) (B j) b hil
    have h3 : ((u j • B j) * X j) i l + bet c b * (u j * (B j * B j) i l) =
        u j * ∑ m ∈ univ.erase l, B j i m * Nm (u j) (B j) b m l := by
      rw [Matrix.mul_apply, Matrix.mul_apply, mul_sum, mul_sum, ← sum_add_distrib, mul_sum,
        ← add_sum_erase _ _ (mem_univ l)]
      simp only [X, Matrix.of_apply, ite_true, H.diag j l, mul_zero, add_zero, zero_add]
      refine sum_congr rfl fun m hm => ?_
      rw [ite_eq_right (mem_erase.1 hm).1, Matrix.smul_apply, smul_eq_mul]; ring
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ h1]
    linear_combination h2 - h3

/-- The means of order `h`. -/
theorem mean_step (H : IsRed n u B K s) {c : ℕ → ℝ} {h : ℕ} (hA : ∀ a < h, DiagLim u B c a)
    (hN : ∀ a < h, MeanLim u B c a) : MeanLim u B c h := by
  have hu := fun j => H.par.pos j
  have hu1 := fun j => H.par.le_one j
  have e1 : ∀ a ∈ range h, NZ u fun j i l => bern (u j) fun S =>
      ((pad (insert i (insert l S)) (B j) ^ a) i i - c a) *
        phi (B j) (insert i (insert l S)) i l (h - 1 - a) := by
    intro a ha
    have hG := (H.qq_bdd (h + 1)).mul H.par (H.kerK (h + 1)).row
    refine squeeze_zero (fun j => nz_nonneg (hu j).le _) (fun j => ?_)
      ((hA a (mem_range.1 ha)).tendsto_sq_mul H.par hG)
    refine (nz_bern_le (hu j) (hu1 j) fun S i l => ((pad S (B j) ^ a) i i - c a) *
      phi (B j) S i l (h - 1 - a)).trans ?_
    refine vav_mono (hu j) (hu1 j) fun S i hi => ?_
    have hK0 : ∀ l, 0 ≤ KK (B j) (h + 1) S i l := KK_nonneg _ _ _ _
    rw [abs_of_nonneg (mul_nonneg (QQ_nonneg _ _ _ _) (sum_nonneg fun l _ => hK0 l))]
    simp only [mul_pow, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [mul_sum]
    refine (sum_le_sum fun l hl => ?_).trans (sum_le_sum_of_subset_of_nonneg (erase_subset i S)
      fun l _ _ => mul_nonneg (QQ_nonneg _ _ _ _) (hK0 l))
    have h2 := phi_sq_le' (B j) S hi (mem_erase.1 hl).1 (h := h + 1) (b := h - 1 - a)
      (by have := mem_range.1 ha; omega)
    refine le_trans ?_ h2
    push_cast
    nlinarith [sq_nonneg (phi (B j) S i l (h - 1 - a)), (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have e2 : ∀ a ∈ range h, NZ u fun j i l =>
      c a * (Fb (u j) (B j) (h - 1 - a) i l - c (h - 1 - a) * B j i l) := by
    intro a ha
    have h1 : h - 1 - a < h := by have := mem_range.1 ha; omega
    exact (Fb_lim H (hA _ h1) (hN _ h1)).mul H.par (t := fun _ => c a) fun _ => le_rfl
  refine (NZ.sum H.par (range h) fun a ha => (e1 a ha).add H.par (e2 a ha)).mono H.par
    fun j i l hil => le_of_eq ?_
  congr 1
  rw [Nm_eq_sum _ _ _ hil, bet, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [sub_mul]
  rw [bern_sub, bern_mul_left, Fb]
  ring

end SemicircleCriterionSparseRandomPrincipalSubmatrices

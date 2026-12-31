/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Limits
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Semimom
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Fixed

/-!
# The semicircle limit for matrices with bounded scales

The traces of the powers converge for independent selectors, and the traces of two nested samples are compared.
`Size.lean` uses this for the uniform subset of fixed size and for every continuous function of polynomial growth.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology MeasureTheory

/-- A nonnegative sequence tends to zero if for every `ε > 0` it is eventually below a sequence with
limit at most `ε`. -/
theorem tendsto_zero_of_le {a : ℕ → ℝ} (h0 : ∀ j, 0 ≤ a j)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (b : ℕ → ℝ) (l : ℝ), l ≤ ε ∧ Tendsto b atTop (𝓝 l) ∧ ∀ᶠ j in atTop, a j ≤ b j) :
    Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨b, l, hl, hb, hab⟩ := h (ε / 2) (by linarith)
  have h1 : ∀ᶠ j in atTop, b j < ε := hb.eventually_lt_const (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hab.and h1)
  refine ⟨N, fun j hj => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 j)]
  exact (hN j hj.le).1.trans_lt (hN j hj.le).2

variable {n : ℕ → ℕ} {u : ℕ → ℝ} {B : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {K s : ℝ}

/-- The traces of the powers for independent selectors. -/
theorem bern_trace_lim (H : IsRed n u B K s) (hs : 0 < s)
    (hk : Tendsto (fun j => u j * n j) atTop atTop) (h : ℕ) :
    Tendsto (fun j => bern (u j) fun S =>
      |(u j * n j)⁻¹ * (pad S (B j) ^ (h + 1)).trace - smom s (h + 1)|) atTop (𝓝 0) := by
  have hu := fun j => H.par.pos j
  have hu1 := fun j => H.par.le_one j
  have hn : ∀ j, (0 : ℝ) < n j := fun j => by exact_mod_cast H.par.size j
  have h1 := (power_recursion H (c := smom s) (smom_zero hs) (smom_rec hs) (h + 1)).1.tendsto_mul H.par
    (bdd_const H.par 1)
  have h2 : Tendsto (fun j => |smom s (h + 1)| * √((u j * n j)⁻¹)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto _).comp hk.inv_tendsto_atTop
    simpa [Function.comp_def] using this.const_mul |smom s (h + 1)|
  have hlim := h1.add h2
  rw [add_zero] at hlim
  refine squeeze_zero (fun j => bern_nonneg (hu j).le (hu1 j) fun S => abs_nonneg _) (fun j => ?_) hlim
  set κ := u j * n j
  have hκ : 0 < κ := mul_pos (hu j) (hn j)
  set c := smom s (h + 1)
  have e1 : ∀ S : Finset (Fin (n j)), |κ⁻¹ * (pad S (B j) ^ (h + 1)).trace - c| ≤
      κ⁻¹ * ∑ i ∈ S, |((pad S (B j) ^ (h + 1)) i i - c) * 1| + |c| * |κ⁻¹ * ((#S : ℝ) - κ)| := by
    intro S
    have : κ⁻¹ * (pad S (B j) ^ (h + 1)).trace - c =
        κ⁻¹ * ∑ i ∈ S, ((pad S (B j) ^ (h + 1)) i i - c) + c * (κ⁻¹ * ((#S : ℝ) - κ)) := by
      rw [trace_pad_pow, sum_sub_distrib, sum_const, nsmul_eq_mul]
      field_simp; ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add ?_ (abs_mul _ _).le)
    rw [abs_mul, abs_of_pos (inv_pos.2 hκ)]
    simp only [mul_one]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_pos.2 hκ).le
  refine (bern_mono (hu j).le (hu1 j) e1).trans ?_
  rw [bern_add, bern_mul_left, bern_mul_left, vav, Fintype.card_fin]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  refine Real.le_sqrt_of_sq_le ((sq_bern_le (hu j).le (hu1 j) _).trans ?_)
  have h3 := bern_card_var (ι := Fin (n j)) (hu j).le (hu1 j)
  rw [Fintype.card_fin] at h3
  simp only [sq_abs, mul_pow]
  rw [bern_mul_left]
  calc _ ≤ κ⁻¹ ^ 2 * κ := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = _ := by field_simp

theorem bern_trace_bound (H : IsRed n u B K s) (m : ℕ) : ∃ C, 0 ≤ C ∧ ∀ j,
    bern (u j) (fun S => (u j * n j)⁻¹ * (pad S (B j) ^ (2 * m + 2)).trace) ≤ C := by
  obtain ⟨C, hC⟩ := H.trace_bound (m + 1)
  refine ⟨max C 0, le_max_right _ _, fun j => (le_of_eq ?_).trans ((hC j).trans (le_max_left _ _))⟩
  rw [vav, bern_mul_left, Fintype.card_fin]
  congr 2; ext S
  exact trace_pad_pow S (B j) (2 * m + 1)

/-! ## The fixed sample size -/

/-- The bounds and limits of `IsRed` with `q = k / n`, for the fixed sample size `k`. -/
structure IsRedF (n k : ℕ → ℕ) (B : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (K s : ℝ) : Prop where
  samp : IsSampling n k
  symm : ∀ j, (B j).IsSymm
  diag : ∀ j i, B j i i = 0
  one_le : 1 ≤ K
  op : ∀ j, OpLe (frac (k j) (n j) • B j) K
  ent : ∀ j i l, |B j i l| ≤ K
  row : ∀ j i, frac (k j) (n j) * ∑ l, B j i l ^ 2 ≤ K
  rowlim : Tendsto (fun j => (∑ i, (frac (k j) (n j) * ∑ l, B j i l ^ 2 - s) ^ 2) / n j) atTop (𝓝 0)
  four : Tendsto (fun j => frac (k j) (n j) / n j * ∑ i, ∑ l, B j i l ^ 4) atTop (𝓝 0)
  spec : Tendsto (fun j => frac (k j) (n j) / n j *
    ∑ i, ∑ l, (frac (k j) (n j) * (B j * B j) i l) ^ 2) atTop (𝓝 0)

theorem IsSampling.shift {n k : ℕ → ℕ} (h : IsSampling n k) (N : ℕ) :
    IsSampling (fun j => n (j + N)) fun j => k (j + N) where
  one_le j := h.one_le _
  le j := h.le _
  size := h.size.comp (tendsto_add_atTop_nat N)
  sparse := h.sparse.comp (tendsto_add_atTop_nat N)

theorem IsSampling.frac_pos {n k : ℕ → ℕ} (h : IsSampling n k) (j : ℕ) : 0 < frac (k j) (n j) := by
  have h1 := h.one_le j
  have h2 := h.le j
  exact div_pos (by exact_mod_cast h1) (by exact_mod_cast (by omega : 0 < n j))

theorem IsSampling.n_pos {n k : ℕ → ℕ} (h : IsSampling n k) (j : ℕ) : 0 < n j :=
  (h.one_le j).trans (h.le j)

theorem IsSampling.frac_mul {n k : ℕ → ℕ} (h : IsSampling n k) (j : ℕ) :
    frac (k j) (n j) * n j = k j := by
  have : (n j : ℝ) ≠ 0 := by exact_mod_cast (h.n_pos j).ne'
  rw [frac]; field_simp

theorem opLe_smul {ι : Type} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ} {K : ℝ} (h : OpLe T K)
    {c : ℝ} (hc : 0 ≤ c) : OpLe (c • T) (c * K) := fun x => by
  rw [quad_smul, abs_mul, abs_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x) hc

/-- A slightly larger probability than `q` keeps the bounds and the limits. -/
theorem IsRedF.toRed {k : ℕ → ℕ} (H : IsRedF n k B K s) {t : ℕ → ℝ} (ht1 : ∀ j, 1 ≤ t j)
    (ht2 : ∀ j, t j ≤ 2) (ht : Tendsto t atTop (𝓝 1)) (hle : ∀ j, t j * frac (k j) (n j) ≤ 1 / 2) :
    IsRed n (fun j => t j * frac (k j) (n j)) B (2 * K) s := by
  have hq := H.samp.frac_pos
  have hn : ∀ j, (0 : ℝ) < n j := fun j => by exact_mod_cast H.samp.n_pos j
  have hK := H.one_le
  have hd0 : ∀ j i, 0 ≤ frac (k j) (n j) * ∑ l, B j i l ^ 2 := fun j i =>
    mul_nonneg (hq j).le (sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨⟨fun j => mul_pos (by linarith [ht1 j]) (hq j), hle, H.samp.n_pos⟩, ?_, H.symm, H.diag,
    by linarith, fun j => ?_, fun j i l => (H.ent j i l).trans (by linarith), fun j i => ?_, ?_, ?_, ?_⟩
  · simpa using ht.mul H.samp.sparse
  · rw [← smul_smul]
    exact (opLe_smul (H.op j) (by linarith [ht1 j])).mono
      (mul_le_mul_of_nonneg_right (ht2 j) (by linarith))
  · rw [mul_assoc]
    exact mul_le_mul (ht2 j) (H.row j i) (hd0 j i) (by norm_num)
  · have h1 : Tendsto (fun j => 8 * ((∑ i, (frac (k j) (n j) * ∑ l, B j i l ^ 2 - s) ^ 2) / n j) +
        2 * s ^ 2 * (t j - 1) ^ 2) atTop (𝓝 0) := by
      have := (H.rowlim.const_mul 8).add (((ht.sub_const 1).pow 2).const_mul (2 * s ^ 2))
      simpa using this
    refine squeeze_zero (fun j => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (hn j).le)
      (fun j => ?_) h1
    rw [div_le_iff₀ (hn j), add_mul, mul_assoc, div_mul_cancel₀ _ (hn j).ne', mul_sum]
    have : 2 * s ^ 2 * (t j - 1) ^ 2 * (n j : ℝ) = ∑ _i : Fin (n j), 2 * s ^ 2 * (t j - 1) ^ 2 := by
      simp [mul_comm]
    rw [this, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    set d := frac (k j) (n j) * ∑ l, B j i l ^ 2
    rw [mul_assoc]
    have e1 : t j ^ 2 ≤ 4 := by nlinarith [ht1 j, ht2 j]
    have e2 : (t j * d - s) ^ 2 ≤ 2 * (t j ^ 2 * (d - s) ^ 2) + 2 * s ^ 2 * (t j - 1) ^ 2 := by
      nlinarith [sq_nonneg (t j * (d - s) - s * (t j - 1))]
    nlinarith [mul_le_mul_of_nonneg_right e1 (sq_nonneg (d - s))]
  · refine squeeze_zero (g := fun j => 2 * (frac (k j) (n j) / n j * ∑ i, ∑ l, B j i l ^ 4))
      (fun j => ?_) (fun j => ?_) (by simpa using H.four.const_mul 2)
    · exact mul_nonneg (div_nonneg (mul_nonneg (by linarith [ht1 j]) (hq j).le) (hn j).le)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)
    · rw [mul_div_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (ht2 j) (mul_nonneg (div_nonneg (hq j).le (hn j).le)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity))
  · refine squeeze_zero (g := fun j => 8 * (frac (k j) (n j) / n j *
      ∑ i, ∑ l, (frac (k j) (n j) * (B j * B j) i l) ^ 2)) (fun j => ?_) (fun j => ?_)
      (by simpa using H.spec.const_mul 8)
    · exact mul_nonneg (div_nonneg (mul_nonneg (by linarith [ht1 j]) (hq j).le) (hn j).le)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    · have e1 : ∑ i, ∑ l, (t j * frac (k j) (n j) * (B j * B j) i l) ^ 2 =
          t j ^ 2 * ∑ i, ∑ l, (frac (k j) (n j) * (B j * B j) i l) ^ 2 := by
        simp only [mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
      have e2 : t j ^ 3 ≤ 8 := by
        have := pow_le_pow_left₀ (by linarith [ht1 j]) (ht2 j) 3; norm_num at this ⊢; exact this
      rw [e1]
      calc _ = t j ^ 3 * (frac (k j) (n j) / n j *
            ∑ i, ∑ l, (frac (k j) (n j) * (B j * B j) i l) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right e2 (mul_nonneg (div_nonneg (hq j).le (hn j).le)
          (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))

/-- The change of a power trace between two nested samples. -/
theorem trace_nested {ι : Type} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    {S S' : Finset ι} (hS : S ⊆ S') (m : ℕ) {η : ℝ} (hη : 0 < η) :
    |(pad S' B ^ (m + 2)).trace - (pad S B ^ (m + 2)).trace| ≤
      (m + 2) ^ 2 / (2 * η) * (∑ i ∈ S', ∑ l ∈ S', B i l ^ 2 - ∑ i ∈ S, ∑ l ∈ S, B i l ^ 2) +
        2 * η * (pad S' B ^ (2 * m + 2)).trace := by
  have hs1 := pad_symm hB S
  have hs2 := pad_symm hB S'
  obtain ⟨x, y, w, hw, h1, h2, hx, hy, -, hF⟩ := exists_overlap hs2 hs1
  have hscal : ∀ x y : ℝ, |x ^ (m + 2) - y ^ (m + 2)| ≤
      (m + 2) ^ 2 / (2 * η) * (x - y) ^ 2 + η * (x ^ (2 * m + 2) + y ^ (2 * m + 2)) := by
    intro x y
    have e0 : |x ^ (m + 2) - y ^ (m + 2)| ≤ (m + 2) * |x - y| * (|x| ^ (m + 1) + |y| ^ (m + 1)) := by
      have := (Commute.all x y).geom_sum₂_mul (m + 2)
      rw [← this, abs_mul]
      have e1 : |∑ i ∈ range (m + 2), x ^ i * y ^ (m + 2 - 1 - i)| ≤
          ∑ i ∈ range (m + 2), (|x| ^ (m + 1) + |y| ^ (m + 1)) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
        have hi' := mem_range.1 hi
        rw [abs_mul, abs_pow, abs_pow]
        have hmax : |x| ^ i * |y| ^ (m + 2 - 1 - i) ≤ max |x| |y| ^ (m + 1) := by
          calc _ ≤ max |x| |y| ^ i * max |x| |y| ^ (m + 2 - 1 - i) :=
                mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _)
                  (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _) (by positivity) (by positivity)
            _ = _ := by rw [← pow_add]; congr 1; omega
        refine hmax.trans ?_
        rcases max_choice |x| |y| with h | h <;> rw [h]
        · linarith [pow_nonneg (abs_nonneg y) (m + 1)]
        · linarith [pow_nonneg (abs_nonneg x) (m + 1)]
      rw [sum_const, card_range, nsmul_eq_mul] at e1
      push_cast at e1
      calc _ ≤ ((m + 2) * (|x| ^ (m + 1) + |y| ^ (m + 1))) * |x - y| :=
            mul_le_mul_of_nonneg_right e1 (abs_nonneg _)
        _ = _ := by ring
    refine e0.trans ?_
    set a := |x| ^ (m + 1)
    set b := |y| ^ (m + 1)
    have ha : x ^ (2 * m + 2) = a ^ 2 := by
      rw [← pow_mul, show (m + 1) * 2 = 2 * m + 2 by ring, (by exact ⟨m + 1, by ring⟩ : Even (2 * m + 2)).pow_abs]
    have hb : y ^ (2 * m + 2) = b ^ 2 := by
      rw [← pow_mul, show (m + 1) * 2 = 2 * m + 2 by ring, (by exact ⟨m + 1, by ring⟩ : Even (2 * m + 2)).pow_abs]
    rw [ha, hb, ← sq_abs (x - y)]
    set d := |x - y|
    have e3 : (m + 2) ^ 2 / (2 * η) * d ^ 2 + η * (a ^ 2 + b ^ 2) - (m + 2) * d * (a + b) =
        ((m + 2) * d - η * (a + b)) ^ 2 / (2 * η) + η / 2 * (a - b) ^ 2 := by field_simp; ring
    have : 0 ≤ ((m + 2) * d - η * (a + b)) ^ 2 / (2 * η) + η / 2 * (a - b) ^ 2 := by positivity
    linarith
  have hmono : (pad S B ^ (2 * m + 2)).trace ≤ (pad S' B ^ (2 * m + 2)).trace := by
    have h3 : ∀ T : Matrix ι ι ℝ, T.IsSymm → (T ^ (2 * m + 2)).trace = Np ((2 * (m + 1) : ℕ) : ℝ) T :=
      fun T hT => by rw [Np_even hT]; congr 2
    rw [h3 _ hs1, h3 _ hs2]
    exact Np_pad_mono hB hS (by push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hFS : ∑ i, ∑ j, (pad S' B i j - pad S B i j) ^ 2 =
      ∑ i ∈ S', ∑ l ∈ S', B i l ^ 2 - ∑ i ∈ S, ∑ l ∈ S, B i l ^ 2 := by
    have e1 : ∀ T : Finset ι, ∑ i ∈ T, ∑ l ∈ T, B i l ^ 2 = ∑ i, ∑ l, pad T B i l ^ 2 := by
      intro T
      rw [← sum_subset (subset_univ T) fun i _ hi => sum_eq_zero fun l _ => by
        rw [pad_left _ hi, zero_pow two_ne_zero]]
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_subset (subset_univ T) fun l _ hl => by rw [pad_right _ hl, zero_pow two_ne_zero]]
      exact sum_congr rfl fun l hl => by rw [pad_of_mem _ hi hl]
    rw [e1, e1, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    by_cases h : i ∈ S ∧ l ∈ S
    · rw [pad_of_mem _ h.1 h.2, pad_of_mem _ (hS h.1) (hS h.2)]; ring
    · rw [pad_apply S, ite_eq_right h]; ring
  rw [← hFS, ← hF, ← spectralSum_pow hs2, ← spectralSum_pow hs1, hx, hy]
  have e4 : ∑ a, x a ^ (m + 2) - ∑ b, y b ^ (m + 2) =
      ∑ a, ∑ b, w a b * (x a ^ (m + 2) - y b ^ (m + 2)) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]
    congr 1
    rw [sum_comm]
    simp only [← sum_mul, h2, one_mul]
  rw [e4]
  calc _ ≤ ∑ a, ∑ b, w a b * ((m + 2) ^ 2 / (2 * η) * (x a - y b) ^ 2 +
        η * (x a ^ (2 * m + 2) + y b ^ (2 * m + 2))) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ =>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_))
        rw [abs_mul, abs_of_nonneg (hw a b)]
        exact mul_le_mul_of_nonneg_left (hscal _ _) (hw a b)
    _ = (m + 2) ^ 2 / (2 * η) * ∑ a, ∑ b, w a b * (x a - y b) ^ 2 +
        η * ((pad S' B ^ (2 * m + 2)).trace + (pad S B ^ (2 * m + 2)).trace) := by
        rw [← spectralSum_pow hs2, ← spectralSum_pow hs1, hx, hy]
        have e5 : ∑ a, x a ^ (2 * m + 2) = ∑ a, ∑ b, w a b * x a ^ (2 * m + 2) := by
          simp only [← sum_mul, h1, one_mul]
        have e6 : ∑ b, y b ^ (2 * m + 2) = ∑ a, ∑ b, w a b * y b ^ (2 * m + 2) := by
          rw [sum_comm]; simp only [← sum_mul, h2, one_mul]
        rw [e5, e6]
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    _ ≤ _ := by nlinarith

end SemicircleCriterionSparseRandomPrincipalSubmatrices

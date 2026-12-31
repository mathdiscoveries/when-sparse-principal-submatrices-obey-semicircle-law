/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.RestrictReal
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Necc

/-!
# The restriction bound in real orders, and the bound for the inverse

The two families that remain, rows and entries, and the resulting bound for the mean `p`-th power of a sample.
The same integral over levels bounds the spectrum of a matrix averaged back from its samples.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℝ} (e : Eig X) {q t : ℝ}

theorem levelSum_parts (hq : 0 < q) (ht : 0 < t) (N : ℕ) :
    0 ≤ ∑ a, lay N t |e.lam a| ∧ 0 ≤ q * ∑ i, lay N t (√(rowE X i / q)) ∧
      0 ≤ q ^ 2 * ∑ i, ∑ l, lay N t |X i l / q| :=
  ⟨sum_nonneg fun a _ => lay_nonneg ht (abs_nonneg _),
    mul_nonneg hq.le (sum_nonneg fun i _ => lay_nonneg ht (Real.sqrt_nonneg _)),
    mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => sum_nonneg fun l _ => lay_nonneg ht (abs_nonneg _))⟩

theorem trunc_row_level (hq : 0 < q) (ht : 0 < t) (r : ℕ) :
    t ^ (2 - ((2 * r + 2 : ℕ) : ℝ)) * (q * ∑ i, (rowE (trunc e t q) i / q) ^ (r + 1)) ≤
      9 ^ (r + 1) * levelSum e q (2 * r + 2) t := by
  obtain ⟨p1, p2, p3⟩ := levelSum_parts e hq ht (2 * r + 2)
  have h1 : t ^ (2 - ((2 * r + 2 : ℕ) : ℝ)) * (q * ∑ i, (rowE (trunc e t q) i / q) ^ (r + 1)) ≤
      9 ^ (r + 1) * (q * ∑ i, lay (2 * r + 2) t (√(rowE X i / q))) := by
    simp only [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h0 : 0 ≤ rowE X i / q := div_nonneg (rowE_nonneg _ _) hq.le
    have h2 := rowE_trunc_le e (q := q) ht i
    split_ifs at h2 with hi
    · have h3 : √(rowE X i / q) ≤ t := by
        rw [Real.sqrt_le_left ht.le, div_le_iff₀ hq]; exact mem_keep.1 hi
      rw [lay, ite_eq_right (not_lt.2 h3), show 2 * r + 2 = 2 * (r + 1) by ring, pow_mul, Real.sq_sqrt h0]
      have h4 : (rowE (trunc e t q) i / q) ^ (r + 1) ≤ (9 * (rowE X i / q)) ^ (r + 1) := by
        refine pow_le_pow_left₀ (div_nonneg (rowE_nonneg _ _) hq.le) ?_ _
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right h2 hq.le
      rw [mul_pow] at h4
      calc _ ≤ t ^ (2 - ((2 * (r + 1) : ℕ) : ℝ)) * (q * (9 ^ (r + 1) * (rowE X i / q) ^ (r + 1))) := by
            gcongr
        _ = _ := by ring
    · have h3 : rowE (trunc e t q) i = 0 := le_antisymm h2 (rowE_nonneg _ _)
      rw [h3, zero_div, zero_pow (by omega), mul_zero, mul_zero]
      exact mul_nonneg (by positivity) (mul_nonneg hq.le (lay_nonneg ht (Real.sqrt_nonneg _)))
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [levelSum]; linarith

theorem trunc_ent_level (hq : 0 < q) (ht : 0 < t) (r : ℕ) :
    t ^ (2 - ((2 * r + 2 : ℕ) : ℝ)) * (q ^ 2 * ∑ i, ∑ l, ((trunc e t q i l / q) ^ 2) ^ (r + 1)) ≤
      2 ^ (2 * r + 2) * (2 * levelSum e q (2 * r + 2) t) := by
  obtain ⟨p1, p2, p3⟩ := levelSum_parts e hq ht (2 * r + 2)
  have hev : Even (2 * r + 2) := ⟨r + 1, by ring⟩
  have hτ : 0 ≤ t ^ (2 - ((2 * r + 2 : ℕ) : ℝ)) := by positivity
  have h1 : ∀ i l, t ^ (2 - ((2 * r + 2 : ℕ) : ℝ)) * (q ^ 2 * ((trunc e t q i l / q) ^ 2) ^ (r + 1)) ≤
      2 ^ (2 * r + 2) * (q ^ 2 * lay (2 * r + 2) t |X i l / q| + e.fn (cut t) i l ^ 2) := by
    intro i l
    have h2 := trunc_ent e (q := q) ht hq.le i l
    set a := |X i l - cut (t * q) (X i l)| with ha
    set b := (if i ∈ keep X t q ∧ l ∈ keep X t q then |e.fn (cut t) i l| else 0) with hb
    have ha0 : 0 ≤ a := abs_nonneg _
    have hb0 : 0 ≤ b := by rw [hb]; split_ifs <;> positivity
    have hb1 : b ≤ t * q := by
      rw [hb]; split_ifs with h
      · exact abs_cut_entry_le e ht h.1 h.2
      · positivity
    have hb2 : b ^ 2 ≤ e.fn (cut t) i l ^ 2 := by
      rw [hb]; split_ifs
      · rw [sq_abs]
      · rw [zero_pow two_ne_zero]; positivity
    have h3 : ((trunc e t q i l / q) ^ 2) ^ (r + 1) ≤ 2 ^ (2 * r + 2) * ((a / q) ^ (2 * r + 2) + (b / q) ^ (2 * r + 2)) := by
      rw [← pow_mul, show 2 * (r + 1) = 2 * r + 2 by ring, ← hev.pow_abs, abs_div, abs_of_pos hq]
      have h4 : |trunc e t q i l| / q ≤ 2 * max (a / q) (b / q) := by
        have : |trunc e t q i l| / q ≤ a / q + b / q := by
          rw [← add_div]; exact div_le_div_of_nonneg_right h2 hq.le
        linarith [le_max_left (a / q) (b / q), le_max_right (a / q) (b / q)]
      have ha1 : 0 ≤ a / q := by positivity
      have hb3 : 0 ≤ b / q := by positivity
      refine (pow_le_pow_left₀ (by positivity) h4 _).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases max_choice (a / q) (b / q) with h | h <;> rw [h]
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity)
    have h5 : t ^ (2 - ((2 * r + 2 : ℕ) : ℝ)) * (a / q) ^ (2 * r + 2) ≤ lay (2 * r + 2) t |X i l / q| := by
      have h6 := low_le_lay (t := t) (x := X i l / q) (r := r) ht
      have h7 : a / q = |X i l / q - cut t (X i l / q)| := by
        have : cut (t * q) (X i l) = q * cut t (X i l / q) := by
          have : t * q < |X i l| ↔ t < |X i l / q| := by rw [abs_div, abs_of_pos hq, lt_div_iff₀ hq]
          rw [cut, cut]; simp only [this]
          split_ifs
          · field_simp
          · simp
        rw [ha, this, ← abs_of_pos hq, ← abs_div, abs_of_pos hq]
        congr 1; field_simp
      rw [h7, hev.pow_abs]; exact h6
    have h8 : t ^ (2 - ((2 * r + 2 : ℕ) : ℝ)) * (q ^ 2 * (b / q) ^ (2 * r + 2)) ≤ b ^ 2 := by
      have h9 : (b / q) ^ (2 * r) ≤ t ^ (2 * r) :=
        pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ hq]; exact hb1) _
      rw [t_pow ht, inv_mul_le_iff₀ (by positivity)]
      calc _ = (b / q) ^ (2 * r) * b ^ 2 := by rw [pow_add (b / q)]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h9 (sq_nonneg _)
    calc _ ≤ t ^ (2 - ((2 * r + 2 : ℕ) : ℝ)) * (q ^ 2 * (2 ^ (2 * r + 2) *
          ((a / q) ^ (2 * r + 2) + (b / q) ^ (2 * r + 2)))) := by gcongr
      _ = 2 ^ (2 * r + 2) * (q ^ 2 * (t ^ (2 - ((2 * r + 2 : ℕ) : ℝ)) * (a / q) ^ (2 * r + 2)) +
          t ^ (2 - ((2 * r + 2 : ℕ) : ℝ)) * (q ^ 2 * (b / q) ^ (2 * r + 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h5 (sq_nonneg q))
          (h8.trans hb2)) (by positivity)
  have h2 : ∑ i, ∑ l, e.fn (cut t) i l ^ 2 ≤ levelSum e q (2 * r + 2) t := by
    rw [← spectralSum_sq (e.fn_symm _), e.spectralSum_fn, e.sum]
    have : ∑ a, cut t (e.lam a) ^ 2 ≤ ∑ a, lay (2 * r + 2) t |e.lam a| := sum_le_sum fun a _ => cut_le_lay ht
    rw [levelSum]; linarith
  have h3 : q ^ 2 * ∑ i, ∑ l, lay (2 * r + 2) t |X i l / q| ≤ levelSum e q (2 * r + 2) t := by
    rw [levelSum]; linarith
  have h4 := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun l (_ : l ∈ univ) => h1 i l
  simp only [← mul_sum, sum_add_distrib] at h4
  refine h4.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end

/-- **The restriction bound for a real order `p > 2`.** -/
theorem restrict_real {p : ℝ} (hp : 2 < p) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
    ∀ X : Matrix (Fin n) (Fin n) ℝ, X.IsSymm → (∀ i, X i i = 0) →
      sampleMean k (fun S => Np p (pad S ((frac k n)⁻¹ • X))) ≤
        C * (Np p X + frac k n * ∑ i, (rowE X i / frac k n) ^ (p / 2) +
          frac k n ^ 2 * ∑ i, ∑ l, |X i l / frac k n| ^ p) := by
  obtain ⟨r, hr⟩ := exists_nat_gt p
  have hN : p < ((2 * r + 2 : ℕ) : ℝ) := by
    push_cast; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  obtain ⟨c, hc, L⟩ := layer_cake hp hN
  obtain ⟨M, hM, HM⟩ := master_fixed r
  set P : ℝ := 2 * M * (4 ^ (2 * r + 2) * 4 + 9 ^ (r + 1) + 2 ^ (2 * r + 2) * 2) + 4 with hP
  have hP0 : 0 ≤ P := by positivity
  refine ⟨c * P, by positivity, fun n k hk hkn X hX hd => ?_⟩
  have hq := frac_pos' hk hkn
  have hn0 : 0 < n := by omega
  have hq1 : frac k n ≤ 1 := by
    rw [frac, div_le_one (by exact_mod_cast hn0)]; exact_mod_cast hkn
  set q := frac k n with hqd
  have hB : (q⁻¹ • X).IsSymm := hX.smul _
  obtain ⟨e⟩ := exists_eig hX
  let ee : ∀ S, Eig (pad S (q⁻¹ • X)) := padEig hB
  have key : ∀ t : ℝ, 0 < t → sampleMean k (fun S => spectralSum (pad S (q⁻¹ • X)) (psi t)) ≤
      P * levelSum e q (2 * r + 2) t := by
    intro t ht
    set τ := t ^ (2 - ((2 * r + 2 : ℕ) : ℝ)) with hτ
    have hτ0 : 0 ≤ τ := by positivity
    set Z := trunc e t q with hZ
    have hZs : Z.IsSymm := trunc_symm e hX
    have hZd : ∀ i, Z i i = 0 := trunc_diag e hd
    have h1 : ∀ S : Finset (Fin n), spectralSum (pad S (q⁻¹ • X)) (psi t) ≤
        2 * τ * (pad S (q⁻¹ • Z) ^ (2 * r + 2)).trace + 2 * dist2 (pad S (q⁻¹ • X)) (pad S (q⁻¹ • Z)) := by
      intro S
      have s1 := pad_symm (hZs.smul q⁻¹) S
      have s2 : (pad S (q⁻¹ • X) - pad S (q⁻¹ • Z)).IsSymm := (pad_symm hB S).sub s1
      have h2 := spectralSum_add_le s1 s2 (h := psi t) (convexOn_even (r := r) (c := 2 * τ) (by positivity))
        (convexOn_cmul (even_two.convexOn_pow) (zero_le_two)) (psi_add_le ht r)
      rw [add_sub_cancel, spectralSum_fmul, spectralSum_fmul, spectralSum_pow s1, spectralSum_sq s2] at h2
      exact h2
    refine (sampleMean_mono fun S _ => h1 S).trans ?_
    rw [sampleMean_add, sampleMean_mul_left, sampleMean_mul_left]
    have h3 := HM n k hn0 hkn (q⁻¹ • Z) (hZs.smul _) fun i => by simp [hZd]
    rw [← hqd, smul_smul, mul_inv_cancel₀ hq.ne', one_smul] at h3
    have e1 : ∀ i, q * ∑ l, (q⁻¹ • Z) i l ^ 2 = rowE Z i / q := fun i => by
      have := rowE_smul q⁻¹ Z i
      rw [rowE] at this
      rw [this]; have := hq.ne'; field_simp
    have e2 : ∀ i l, (q⁻¹ • Z) i l = Z i l / q := fun i l => by
      rw [Matrix.smul_apply, smul_eq_mul]; ring
    simp only [e1] at h3
    simp only [e2] at h3
    have h4 := sample_dist hkn hn0 (q⁻¹ • X) (q⁻¹ • Z) (fun i => by simp [hd]) fun i => by simp [hZd]
    rw [dist2_smul, ← hqd, show q ^ 2 * (q⁻¹ ^ 2 * dist2 X Z) = dist2 X Z by field_simp] at h4
    have h5 := trunc_dist_level e hX hq ht (2 * r + 2)
    have h6 := trunc_spec_level e hX hq hq1 ht r
    have h7 := trunc_row_level e hq ht r
    have h8 := trunc_ent_level e hq ht r
    have h9 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * τ)
    have h10 : 2 * τ * (M * ((Z ^ (2 * r + 2)).trace + q * ∑ i, (rowE Z i / q) ^ (r + 1) +
        q ^ 2 * ∑ i, ∑ l, ((Z i l / q) ^ 2) ^ (r + 1))) =
        2 * M * (τ * (Z ^ (2 * r + 2)).trace + τ * (q * ∑ i, (rowE Z i / q) ^ (r + 1)) +
          τ * (q ^ 2 * ∑ i, ∑ l, ((Z i l / q) ^ 2) ^ (r + 1))) := by ring
    rw [h10] at h9
    have h11 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h6 h7) h8) (by positivity : 0 ≤ 2 * M)
    rw [hP]
    calc _ ≤ 2 * M * (4 ^ (2 * r + 2) * (4 * levelSum e q (2 * r + 2) t) +
          9 ^ (r + 1) * levelSum e q (2 * r + 2) t + 2 ^ (2 * r + 2) * (2 * levelSum e q (2 * r + 2) t)) +
          2 * (2 * levelSum e q (2 * r + 2) t) :=
          add_le_add (h9.trans h11) (mul_le_mul_of_nonneg_left (h4.trans h5) zero_le_two)
      _ = _ := by ring
  have h12 := L (Finset (Fin n) × Fin n) ((Fin n ⊕ Fin n) ⊕ (Fin n × Fin n)) (fun a => wt n k a.1)
    (fun a => (ee a.1).lam a.2)
    (Sum.elim (Sum.elim (fun _ => P) fun _ => P * q) fun _ => P * q ^ 2)
    (Sum.elim (Sum.elim (fun a => |e.lam a|) fun i => √(rowE X i / q)) fun b => |X b.1 b.2 / q|)
    (by rintro ((a | i) | b)
        · exact abs_nonneg _
        · exact Real.sqrt_nonneg _
        · exact abs_nonneg _)
    (fun t ht => by
      have h13 := key t ht
      rw [mean_spectral k ee] at h13
      refine h13.trans (le_of_eq ?_)
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, ← mul_sum]
      rw [levelSum]; ring)
  rw [← mean_spectral k ee fun x => |x| ^ p] at h12
  refine h12.trans (le_of_eq ?_)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, ← mul_sum]
  have e3 : ∀ i, √(rowE X i / q) ^ p = (rowE X i / q) ^ (p / 2) := fun i => by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg (rowE_nonneg _ _) hq.le)]; congr 1; ring
  simp only [e3]
  rw [Np, e.sum]; ring

/-! ## The inverse in real orders -/

theorem convexOn_excess {t : ℝ} : ConvexOn ℝ Set.univ fun x : ℝ => 2 * max (|x| - t) 0 ^ 2 := by
  refine convexOn_cmul (ConvexOn.pow ?_ (fun x _ => le_max_right _ _) 2) zero_le_two
  have h1 : ConvexOn ℝ Set.univ fun x : ℝ => |x| - t := by
    have : ConvexOn ℝ Set.univ fun x : ℝ => |x| := by simpa using convexOn_abs_rpow (p := 1) le_rfl
    exact this.sub (concaveOn_const t convex_univ)
  exact h1.sup (convexOn_const 0 convex_univ)

theorem psi_add_low {t : ℝ} (ht : 0 < t) (x y : ℝ) : psi t (x + y) ≤ 2 * max (|x| - t) 0 ^ 2 + 2 * y ^ 2 := by
  have h1 : max (|x + y| - 2 * t) 0 ≤ max (|x| - t) 0 + |y| := by
    refine max_le ?_ (by positivity)
    have := abs_add_le x y
    have := le_max_left (|x| - t) 0
    linarith
  have h3 := pow_le_pow_left₀ (le_max_right _ _) h1 2
  rw [psi]
  have h4 : (max (|x| - t) 0 + |y|) ^ 2 ≤ 2 * max (|x| - t) 0 ^ 2 + 2 * y ^ 2 := by
    rw [← sq_abs y]; nlinarith [sq_nonneg (max (|x| - t) 0 - |y|)]
  linarith

/-- The spectrum of a matrix averaged back from functions of the samples, in a real order `p > 2`. -/
theorem lift_spec {p : ℝ} (hp : 2 < p) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n k : ℕ), 2 ≤ k → k ≤ n →
    ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsSymm) (f : ℝ → ℝ), f 0 = 0 →
      Np p (lift k (fnSample hB f)) ≤ C * sampleMean k (fun S => Np p (fnSample hB f S)) := by
  obtain ⟨r, hr⟩ := exists_nat_gt p
  obtain ⟨c, hc, L⟩ := layer_cake hp hr
  refine ⟨c * (4 * 4 ^ p), by positivity, fun n k hk hkn B hB f hf => ?_⟩
  have hW := fnSample_mat hB hf
  obtain ⟨e⟩ := exists_eig (lift_symm (k := k) hW)
  have key : ∀ t : ℝ, 0 < t → spectralSum (lift k (fnSample hB f)) (psi t) ≤
      4 * sampleMean k (fun S => spectralSum (pad S B) fun x => lay r t (4 * |f x|)) := by
    intro t ht
    set g : ℝ → ℝ := fun x => cut (t / 4) (f x) with hg
    have hg0 : g 0 = 0 := by simp [hg, hf, cut]
    have hl0 : (fun x => f x - g x) 0 = 0 := by simp [hf, hg0]
    have hW1 := fnSample_mat hB hg0
    have hW2 := fnSample_mat hB (f := fun x => f x - g x) hl0
    have hsplit : lift k (fnSample hB f) = lift k (fnSample hB fun x => f x - g x) + lift k (fnSample hB g) := by
      rw [← sub_eq_iff_eq_add, ← lift_sub]
      congr 1; ext1 S
      exact (padEig hB S).fn_sub f g
    have hop : OpLe (lift k (fnSample hB fun x => f x - g x)) t := by
      have := opLe_lift hk hkn hW2 (K := t / 4) (by linarith) fun S =>
        fnSample_op hB (fun x => abs_sub_cut_le (by linarith) (f x)) S
      exact this.mono (by linarith)
    have h1 := spectralSum_add_le (lift_symm (k := k) hW2) (lift_symm (k := k) hW1) (h := psi t)
      (convexOn_excess (t := t)) (convexOn_cmul even_two.convexOn_pow zero_le_two) (psi_add_low ht)
    rw [← hsplit] at h1
    have h2 : spectralSum (lift k (fnSample hB fun x => f x - g x)) (fun x => 2 * max (|x| - t) 0 ^ 2) = 0 := by
      obtain ⟨e'⟩ := exists_eig (lift_symm (k := k) hW2)
      rw [e'.sum]
      refine sum_eq_zero fun a _ => ?_
      rw [max_eq_right (by linarith [e'.abs_lam_le hop a])]; simp
    rw [h2, zero_add, spectralSum_fmul, spectralSum_sq (lift_symm hW1)] at h1
    have h3 := sum_rowE_lift_le hk hkn hW1
    have h4 : rho k n * sampleMean k (fun S => ∑ i, rowE (fnSample hB g S) i) ≤
        2 * sampleMean k (fun S => spectralSum (pad S B) fun x => lay r t (4 * |f x|)) := by
      refine mul_le_mul (rho_le hk hkn) (sampleMean_mono fun S _ => ?_)
        (sampleMean_nonneg fun S _ => sum_nonneg fun i _ => rowE_nonneg _ _) (by norm_num)
      have h5 : ∑ i, rowE (fnSample hB g S) i = spectralSum (fnSample hB g S) fun x => x ^ 2 :=
        (spectralSum_sq ((padEig hB S).fn_symm _)).symm
      rw [h5, fnSample_spec]
      refine spectralSum_mono (pad_symm hB S) fun x => ?_
      simp only [hg, cut, lay]
      by_cases h6 : t / 4 < |f x|
      · rw [ite_eq_left h6, ite_eq_left (by linarith), mul_pow, sq_abs]; nlinarith [sq_nonneg (f x)]
      · rw [ite_eq_right h6, zero_pow two_ne_zero]; split_ifs <;> positivity
    have h7 : ∑ i, rowE (lift k (fnSample hB g)) i = ∑ i, ∑ l, lift k (fnSample hB g) i l ^ 2 := rfl
    rw [← h7] at h1
    linarith
  have h12 := L (Fin n) (Finset (Fin n) × Fin n) (fun _ => 1) (fun a => e.lam a) (fun b => 4 * wt n k b.1)
    (fun b => 4 * |f ((padEig hB b.1).lam b.2)|) (fun b => by positivity) (fun t ht => by
      have h13 := key t ht
      rw [mean_spectral k (padEig hB), e.sum, mul_sum] at h13
      simpa [mul_assoc] using h13)
  have e1 : ∑ a, 1 * |e.lam a| ^ p = Np p (lift k (fnSample hB f)) := by rw [Np, e.sum]; simp
  rw [e1] at h12
  refine h12.trans (le_of_eq ?_)
  have e2 : sampleMean k (fun S => Np p (fnSample hB f S)) =
      ∑ b : Finset (Fin n) × Fin n, wt n k b.1 * |f ((padEig hB b.1).lam b.2)| ^ p := by
    rw [← mean_spectral k (padEig hB) fun x => |f x| ^ p]
    congr 1; ext S
    exact fnSample_spec hB f _ S
  rw [e2]
  simp only [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]; ring

end SemicircleCriterionSparseRandomPrincipalSubmatrices

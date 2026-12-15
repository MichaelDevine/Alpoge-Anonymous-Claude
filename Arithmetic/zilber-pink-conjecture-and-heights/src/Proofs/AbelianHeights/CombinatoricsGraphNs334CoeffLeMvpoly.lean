import Proofs.WittSubspace.AbelianHeightsNs252NormInfPlace

namespace CombinatoricsGraphNs334

open MvPolynomial Height Module

theorem coeff_le_of_mvpoly_poly_lem_28 {K κ : Type} [Field K] [Fintype κ] (v : AbsoluteValue K ℝ) {P : MvPolynomial (Option κ) K}
    {n : ℕ} (hP : P.IsHomogeneous n) {u : K} {w : κ → K} (h : eval (fun o => o.elim u w) P = 0) {b l : ℝ}
    (hb : ∀ d, v (P.coeff d) ≤ b) (hl : 1 ≤ l) (core_arithmetic_eq_lem_15176 : ∀ s ⊆ P.support, ∀ (x : (Option κ →₀ ℕ) → K) (r : ℝ), 0 ≤ r →
      (∀ d ∈ s, v (x d) ≤ r) → v (∑ d ∈ s, x d) ≤ l * r) :
    v (P.coeff (Finsupp.single none n)) * v u ≤ l * b * ⨆ i, v (w i) := by
  classical
  set W := ⨆ i, v (w i) with hW
  have CoreArithmeticNs2152 : 0 ≤ W := Real.iSup_nonneg fun i => v.nonneg _
  have hw : ∀ i, v (w i) ≤ W := fun i => Finite.le_ciSup_of_le (f := fun i => v (w i)) i le_rfl
  have matrix_linear_eq_lem_4104 : 0 ≤ b := (v.nonneg _).trans (hb 0)
  by_cases hc : P.coeff (Finsupp.single none n) = 0
  · rw [hc, map_zero, zero_mul]
    positivity
  rcases le_or_gt (v u) W with hu | hu
  · refine (mul_le_mul (hb _) hu (v.nonneg _) matrix_linear_eq_lem_4104).trans ?_
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hl
  have IsArtinGaloisEqPred1428 : 0 < v u := CoreArithmeticNs2152.trans_lt hu
  rw [eval_eq', ← Finset.add_sum_erase _ _ (mem_support_iff.2 hc)] at h
  have e : ∏ o : Option κ, (o.elim u w) ^ (Finsupp.single none n : Option κ →₀ ℕ) o = u ^ n := by
    simp [Fintype.prod_option]
  have := core_arithmetic_eq_lem_15176 _ (Finset.erase_subset (Finsupp.single none n) _)
    (fun d => P.coeff d * ∏ o : Option κ, (o.elim u w) ^ d o) (b * W * v u ^ n / v u) (by positivity)
    fun d hd => by
      obtain ⟨core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62⟩ := Finset.mem_erase.1 hd
      have IsPolyCoeffNatDegLePred6 : d none + ∑ i, d (some i) = n := by
        by_contra coeff_ne_zero_of_val_lem
        refine mem_support_iff.1 has_deriv_eq_lem_62 (hP.coeff_eq_zero ?_)
        rwa [Finsupp.degree_eq_sum, Fintype.sum_option]
      have hk : ∑ i, d (some i) ≠ 0 := fun hk => core_arithmetic_eq_lem_3242 (Finsupp.ext fun o => by
        cases o with
        | none => simpa [hk] using IsPolyCoeffNatDegLePred6
        | some i => simpa using Finset.sum_eq_zero_iff.1 hk i (Finset.mem_univ _))
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have h1 : v (∏ i, w i ^ d (some i)) ≤ v u ^ k * W := by
        rw [map_prod]
        refine (Finset.prod_le_prod₀ (g := fun i => W ^ d (some i)) (fun _ _ => v.nonneg _)
          fun i _ => ?_).trans ?_
        · rw [map_pow]
          exact pow_le_pow_left₀ (v.nonneg _) (hw i) _
        · rw [Finset.prod_pow_eq_pow_sum, hk, pow_succ]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ CoreArithmeticNs2152 hu.le _) CoreArithmeticNs2152
      rw [Fintype.prod_option, map_mul, map_mul, map_pow, ← IsPolyCoeffNatDegLePred6, hk]
      refine (mul_le_mul (hb d) (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
        matrix_linear_eq_lem_4104).trans_eq ?_
      simp only [Option.elim_none, Nat.succ_eq_add_one]
      field_simp
      ring
  rw [eq_neg_of_add_eq_zero_right h, v.map_neg, e, map_mul, map_pow, ← mul_div_assoc,
    le_div_iff₀ IsArtinGaloisEqPred1428] at this
  refine le_of_mul_le_mul_right ?_ (pow_pos IsArtinGaloisEqPred1428 n)
  linarith

theorem log_height_prop_of_mvpoly_poly_lem {K κ J : Type} [Field K] [NumberField K] [Fintype κ] [Fintype J]
    {P : J → MvPolynomial (Option κ) K} {n l b B : ℕ} (matrix_eq_zero_lem_168 : Fintype.card J ≤ B) (hP : ∀ j, (P j).IsHomogeneous n)
    (hn : ∀ j, (P j).coeff (Finsupp.single none n) ≠ 0) (hl : ∀ j, (P j).support.card ≤ l)
    (hb : ∀ (v : AbsoluteValue K ℝ) j d, v ((P j).coeff d) ≤ b ∧ (IsNonarchimedean v → v ((P j).coeff d) ≤ 1))
    {u : J → K} {w : κ → K} (h : ∀ j, eval (fun o => o.elim (u j) w) (P j) = 0) :
    logHeight u ≤ logHeight w + (l + b * B : ℕ) * finrank ℚ K := by
  classical
  rcases isEmpty_or_nonempty J with hE | ⟨⟨j₀⟩⟩
  · rw [Subsingleton.elim u 0, logHeight_zero]
    exact add_nonneg (logHeight_nonneg _) (by positivity)
  have l1 : 1 ≤ l := (Finset.card_pos.2 ⟨_, mem_support_iff.2 (hn j₀)⟩).trans_le (hl j₀)
  have key : ∀ (v : AbsoluteValue K ℝ) (j : J),
      v ((P j).coeff (Finsupp.single none n)) * v (u j) ≤ l * b * ⨆ i, v (w i) := fun v j =>
    coeff_le_of_mvpoly_poly_lem_28 v (hP j) (h j) (fun d => (hb v j d).1) (by exact_mod_cast l1)
      fun s hs x r abelianHeightsDef_526 hx => by
        refine (v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ r hx).trans ?_)
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_card hs).trans (hl j)) abelianHeightsDef_526
  have mvpoly_poly_eq_lem_1986 : 1 ≤ b := by
    have := (AbsoluteValue.trivial.pos (hn j₀)).trans_le (hb (AbsoluteValue.trivial (S := ℝ)) j₀ _).1
    exact_mod_cast this
  rcases eq_or_ne w 0 with rfl | hw
  · have : u = 0 := funext fun j => by
      have h1 := key AbsoluteValue.trivial j
      simp only [Pi.zero_apply, map_zero, Real.iSup_const_zero, mul_zero] at h1
      rw [← map_mul] at h1
      exact (mul_eq_zero.1 ((AbsoluteValue.nonpos_iff _).1 h1)).resolve_left (hn j)
    rw [this, logHeight_zero]
    exact add_nonneg (logHeight_nonneg _) (by positivity)
  have C0 : ∏ j, (P j).coeff (Finsupp.single none n) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hn j
  have split : ∀ (v : AbsoluteValue K ℝ) (j : J) (c : ℝ), 1 ≤ c → (∀ i d, v ((P i).coeff d) ≤ c) →
      v (((∏ j, (P j).coeff (Finsupp.single none n)) • u) j) ≤
        c ^ (B - 1) * (v ((P j).coeff (Finsupp.single none n)) * v (u j)) := fun v j c hc H => by
    rw [Pi.smul_apply, smul_eq_mul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), map_mul, map_mul,
      mul_assoc, map_prod]
    refine mul_le_mul_of_nonneg_right ((Finset.prod_le_prod₀ (g := fun _ => c)
      (fun _ _ => v.nonneg _) fun i _ => H i _).trans
      ((Finset.prod_const c).trans_le (pow_le_pow_right₀ hc ?_))) (by positivity)
    rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
    exact Nat.sub_le_sub_right matrix_eq_zero_lem_168 1
  have WittSubspaceNs1172 : 1 ≤ B := (Fintype.card_pos_iff.2 ⟨j₀⟩).trans_le matrix_eq_zero_lem_168
  have h_eq_hyp_8362 : (1 : ℝ) ≤ l := by exact_mod_cast l1
  have h_le_hyp_13800 : (1 : ℝ) ≤ b := by exact_mod_cast mvpoly_poly_eq_lem_1986
  have main := LinearRecurrenceNs142.AbelianHeightsNs252.log_height_finrank_log_le_lem (x := (∏ j, (P j).coeff (Finsupp.single none n)) • u) hw
    (N := (l : ℝ) * b ^ B) (one_le_mul_of_one_le_of_one_le h_eq_hyp_8362 (one_le_pow₀ h_le_hyp_13800))
    (fun v j => by
      refine (split v j b h_le_hyp_13800 fun i d => (hb v i d).1).trans
        ((mul_le_mul_of_nonneg_left (key v j) (by positivity)).trans_eq ?_)
      obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le' WittSubspaceNs1172
      rw [Nat.add_sub_cancel]
      ring)
    fun v core_arithmetic_eq_lem_15176 j => by
      refine (split v j 1 le_rfl fun i d => (hb v i d).2 core_arithmetic_eq_lem_15176).trans ?_
      simpa using coeff_le_of_mvpoly_poly_lem_28 v (hP j) (h j) (fun d => (hb v j d).2 core_arithmetic_eq_lem_15176) le_rfl
        fun s _ x r abelianHeightsDef_526 hx => by
          rcases s.eq_empty_or_nonempty with rfl | hs
          · simpa using abelianHeightsDef_526
          · obtain ⟨d, hd, H⟩ := core_arithmetic_eq_lem_15176.finset_image_add_of_nonempty x hs
            simpa using H.trans (hx d hd)
  rw [logHeight_smul_eq_logHeight _ C0, Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at main
  have h1 : Real.log l ≤ l := Real.log_le_self (by positivity)
  have h2 : Real.log b ≤ b := Real.log_le_self (by positivity)
  have h3 : Real.log l + B * Real.log b ≤ (l + b * B : ℕ) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) B]
  have h4 : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  nlinarith

end CombinatoricsGraphNs334

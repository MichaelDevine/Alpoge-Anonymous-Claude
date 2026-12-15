import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8

namespace Arithmetic2.CoreArithmeticNs3662

namespace ArtinGaloisNs2254

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem artin_galois_eq_zero_lem_4 (P : Place k F) : P.nat_deg_exists_lem 0 = 0 := by
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ :=
    Set.eq_univ_of_forall fun n => ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  unfold Place.nat_deg_exists_lem
  simp only [P.R.zero_mem, ↓reduceIte]
  unfold Place.IsIdealAbsExistsPred6
  rw [hs, csSup_of_not_bddAbove not_bddAbove_univ, csSup_empty]
  rfl

theorem polynomial_rings_ne_zero_lem_440 (hc : LinearRecurrenceNs64) [MatrixLinearNs232 k F] [CharZero k] (P : Place k F) (z f : F)
    (D : Derivation k F F) (hz : P.nat_deg_exists_lem z = 1) (hDz : D z = 1) (hDf : D f ≠ 0)
    (hn : P.nat_deg_exists_lem f ≠ 0) (hf : f ≠ 0) : P.nat_deg_exists_lem (D f) = P.nat_deg_exists_lem f - 1 := by
  have h1 : P.nat_deg_exists_lem (1 : F) = 0 := by simpa using hc.val_fld_270 k F P 1 one_ne_zero
  have hc1 : P.mvpoly_poly_tot_deg_exists_lem z 0 1 = 1 :=
    (hc.val_fld_2580 k F P z 1 0 0 1 (fun _ => 1) hz (Or.inl rfl) zero_le_one
      (by rw [show Finset.Ico (0 : ℤ) 1 = {0} by ext; simp; omega]; simp)).2 0 (by simp)
  have diff_deriv_eq_lem_12 := (hc.val_fld_568 k F P z (D.restrictScalars ℤ) 0 hz (fun c => by simp)).2 f
  simp only [Derivation.restrictScalars_apply, hDz, h1, Derivation.zero_apply, zero_add] at diff_deriv_eq_lem_12
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ i < P.nat_deg_exists_lem f - 1, P.mvpoly_poly_tot_deg_exists_lem z i (D f) = 0 := by
    intro i hi
    rw [diff_deriv_eq_lem_12 i, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have htop : P.mvpoly_poly_tot_deg_exists_lem z (P.nat_deg_exists_lem f - 1) (D f) ≠ 0 := by
    rw [diff_deriv_eq_lem_12, show P.nat_deg_exists_lem f - 1 + 1 - P.nat_deg_exists_lem f = 0 by ring, Finset.Icc_self, Finset.sum_singleton,
      hc1, show P.nat_deg_exists_lem f - 1 - 0 + 1 = P.nat_deg_exists_lem f by ring, one_mul]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hn) (hc.val_fld_4136 k F P z f hz hf).2
  obtain ⟨hlt, coeff_ne_zero_of_val_lem⟩ := hc.val_fld_4136 k F P z (D f) hz hDf
  rcases lt_trichotomy (P.nat_deg_exists_lem (D f)) (P.nat_deg_exists_lem f - 1) with h | h | h
  · exact absurd (polynomial_rings_le_of_mvpoly_poly_lem_152 _ h) coeff_ne_zero_of_val_lem
  · exact h
  · exact absurd (hlt _ h) htop

theorem artin_galois_eq_lem_1676 (hc : LinearRecurrenceNs64) [MatrixLinearNs232 k F] [CharZero k] (X : Frame k F) (P : Place k F) (f : F)
    (hf : X.D f = 1) (hn : P.nat_deg_exists_lem f ≠ 0) : X.K P = P.nat_deg_exists_lem f - 1 := by
  obtain ⟨z, hz⟩ := hc.val_fld_3306 k F P
  have deriv_card_coeff_prop_lem : ∀ c : k, z ≠ algebraMap k F c := by
    rintro c rfl
    by_cases h0 : c = 0
    · rw [h0, map_zero, artin_galois_eq_zero_lem_4] at hz
      exact zero_ne_one hz
    · rw [hc.val_fld_270 k F P c h0] at hz
      exact zero_ne_one hz
  obtain ⟨D', hD'⟩ := hc.val_fld_2444 k F z deriv_card_coeff_prop_lem
  have mvpoly_poly_tot_deg_le_lem_206 : X.D z * D' f = 1 := by
    have := congrArg (fun E : Derivation k F F => E f) (hc.val_fld_2134 k F D' X.D z hD')
    simpa [hf, Derivation.smul_apply] using this.symm
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hmul := hc.val_eq_lem_308 k F P _ _ (left_ne_zero_of_mul_eq_one mvpoly_poly_tot_deg_le_lem_206)
    (right_ne_zero_of_mul_eq_one mvpoly_poly_tot_deg_le_lem_206)
  rw [mvpoly_poly_tot_deg_le_lem_206, show P.nat_deg_exists_lem (1 : F) = 0 by simpa using hc.val_fld_270 k F P 1 one_ne_zero] at hmul
  have hd := polynomial_rings_ne_zero_lem_440 hc P z f D' hz hD' (right_ne_zero_of_mul_eq_one mvpoly_poly_tot_deg_le_lem_206) hn core_arithmetic_eq_zero_lem_46
  rw [hc.val_fld_2682 k F X P z hz]
  omega

end ArtinGaloisNs2254

open IntermediateField ArtinGaloisNs2254

theorem finPlaceAbsDef : ArtinGaloisGaussNs := by
  intro hc hR _ L Ω _ _ _ t hb N π hπ X hX b
  have := hb.char
  have : MatrixLinearNs232 L N.1 := (hR L Ω t hb N).1
  obtain ⟨-, -, h_step_hyp_30152⟩ := hπ
  have key : ∀ c : L, matrixLinearDef_900 (b.1 (t - algebraMap L Ω c)) ≠ 0 →
      matrixLinearDef_900 (b.1 (t - algebraMap L Ω c)) = (X.K (π b) + 1) * b.tensor_liouville_prop_lem_2 N := by
    intro c coeff_ne_zero_of_val_lem
    have hcoe : ((X.x - algebraMap L N.1 c : N.1) : Ω) = t - algebraMap L Ω c := by
      show (X.x : Ω) - algebraMap L Ω c = t - algebraMap L Ω c
      exact congrArg (· - algebraMap L Ω c) hX
    rw [← hcoe, h_step_hyp_30152 b] at coeff_ne_zero_of_val_lem ⊢
    have hn : (π b).nat_deg_exists_lem (X.x - algebraMap L N.1 c) ≠ 0 := by
      intro h
      rw [h] at coeff_ne_zero_of_val_lem
      simp at coeff_ne_zero_of_val_lem
    rw [artin_galois_eq_lem_1676 hc X (π b) _ (by simp [X.hD]) hn]
    push_cast
    ring
  rcases b.2.2 with h | ⟨c, hc'⟩
  · have := key 0 (by simp [h])
    simp only [map_zero, sub_zero, h] at this
    rw [h, min_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
    linarith
  · have := key c (by rw [hc']; norm_num)
    rw [hc'] at this
    have h_val_hyp_138 : b.1 (t - algebraMap L Ω c) ≤ 1 := by
      by_contra hgt
      have : 0 < Real.log (b.1 (t - algebraMap L Ω c)) :=
        Real.log_pos (by exact_mod_cast not_le.mp hgt)
      simp only [matrixLinearDef_900] at hc'
      linarith
    have hcle : b.1 (algebraMap L Ω c) ≤ 1 := by
      by_cases h0 : c = 0
      · simp [h0]
      · rw [b.2.1 c h0]
    have hle : b.1 t ≤ 1 := by
      exact (congrArg b.1 (sub_add_cancel t (algebraMap L Ω c)).symm).le.trans
        ((b.1.map_add _ _).trans (max_le h_val_hyp_138 hcle))
    have hlg : 0 ≤ matrixLinearDef_900 (b.1 t) := by
      simp only [matrixLinearDef_900, neg_nonneg]
      exact Real.log_nonpos (NNReal.coe_nonneg _) (by exact_mod_cast hle)
    rw [min_eq_left hlg]
    linarith

end Arithmetic2.CoreArithmeticNs3662

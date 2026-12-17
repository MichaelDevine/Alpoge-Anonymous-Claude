import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation14
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.X.AuxNs3648

open MvPolynomial NumberField IsDedekindDomain aux_sym_8266.G aux_sym_8266.E Height

noncomputable section

theorem log_sum_le_of_number_field_lem_10 (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (b : F) : ∑ w ∈ S, Real.log (Core.numberFieldDef_19 w b)⁻¹ ≤ Height.logHeight₁ b := by
  have h := aux_sym_8266.G.aux_lem_27733 F (S.map FinitePlace.equivHeightOneSpectrum.symm.toEmbedding) b
  rw [Finset.sum_map] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun w _ => ?_) h
  simp [Core.numberFieldDef_19, FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding]

theorem log_le_of_number_field_lem_29 (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (b t : F)
    (T : ℕ) (hT : 1 ≤ T) (hb : b ≠ 0) (h : Core.numberFieldDef_19 w b ≤ Core.numberFieldDef_19 w t ^ T) :
    (T : ℝ) * Real.log (Core.numberFieldDef_19 w t)⁻¹ ≤ Real.log (Core.numberFieldDef_19 w b)⁻¹ := by
  have aux_sym_989 : 0 < Core.numberFieldDef_19 w b := AbsoluteValue.pos _ hb
  have aux_sym_9449 : 0 < Core.numberFieldDef_19 w t := by
    by_contra hc
    have h0 : Core.numberFieldDef_19 w t = 0 := le_antisymm (not_lt.mp hc) (AbsoluteValue.nonneg _ _)
    rw [h0, zero_pow (by omega)] at h
    linarith
  rw [Real.log_inv, Real.log_inv, mul_neg, neg_le_neg_iff, ← Real.log_pow]
  exact Real.log_le_log aux_sym_989 h


theorem aux_eq_lem_8849 {F : Type} [Field F] (y q : Fin 5 → F) :
    Core.aux_sym_3542 y q = optionDef_69 (auxDef_2825 y q) ∘ finSuccEquiv 10 := by
  funext k
  fin_cases k <;> rfl

theorem finrank_log_le_of_number_field_lem_23 (F : Type) [Field F] [NumberField F] (x ξ : Fin 10 → F)
    (L : Fin 10 → MvPolynomial (Fin 10) ℤ) (B : ℕ) (hB : 1 ≤ B) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (hN : ∀ i, aux_sym_1060 (L i) ≤ B) (hξ : ∀ i, ξ i = aeval x (L i)) :
    logHeight (optionDef_69 ξ) ≤ logHeight (optionDef_69 x) + (Module.finrank ℚ F : ℝ) * Real.log B := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h_step_40909 : ∀ v : InfinitePlace F,
      (⨆ o, v (optionDef_69 ξ o)) ≤ (B : ℝ) * ⨆ o, v (optionDef_69 x o) := by
    intro v
    have hM := IntermediateFieldNumberFieldNs39.i_sup_le_lem_25 (fun z => v z) (map_one v) x
    refine IntermediateFieldNumberFieldNs39.i_sup_le_lem_13 (fun z => v z) (map_one v) ξ _
      (one_le_mul_of_one_le_of_one_le hB' hM) (fun i => ?_)
    show v (ξ i) ≤ _
    rw [hξ i]
    calc v (aeval x (L i)) ≤ (aux_sym_1060 (L i) : ℝ) * (⨆ o, v (optionDef_69 x o)) ^ (L i).totalDegree :=
          IntermediateFieldNumberFieldNs39.mvpoly_aeval_le_lem_15 v.val (fun z => (IntermediateFieldNumberFieldNs39.eq_of_place_lem_33 v z).le) x _ hM
            (fun i => IntermediateFieldNumberFieldNs39.i_sup_le_lem_23 (fun z => v z) x i) (L i)
      _ ≤ (B : ℝ) * (⨆ o, v (optionDef_69 x o)) ^ 1 := by
          gcongr
          · exact_mod_cast hN i
          · exact hL i
      _ = _ := by rw [pow_one]
  have h_step_19910 : ∀ v : FinitePlace F, (⨆ o, v (optionDef_69 ξ o)) ≤ ⨆ o, v (optionDef_69 x o) := by
    intro v
    have hM := IntermediateFieldNumberFieldNs39.i_sup_le_lem_25 (fun z => v z) (map_one v) x
    refine IntermediateFieldNumberFieldNs39.i_sup_le_lem_13 (fun z => v z) (map_one v) ξ _ hM (fun i => ?_)
    show v (ξ i) ≤ _
    rw [hξ i]
    calc v (aeval x (L i)) ≤ (⨆ o, v (optionDef_69 x o)) ^ (L i).totalDegree :=
          IntermediateFieldNumberFieldNs39.mvpoly_aeval_le_lem_17 v.val (IntermediateFieldNumberFieldNs39.of_place_lem_20 v) (fun z => IntermediateFieldNumberFieldNs39.le_of_place_lem_70 v z) x _ hM
            (fun i => IntermediateFieldNumberFieldNs39.i_sup_le_lem_23 (fun z => v z) x i) (L i)
      _ ≤ (⨆ o, v (optionDef_69 x o)) ^ 1 := pow_le_pow_right₀ hM (hL i)
      _ = _ := pow_one _
  have h_step_35682 : (0 : ℝ) < B := by linarith
  have h_step_7688 : mulHeight (optionDef_69 ξ) ≤ (B : ℝ) ^ Module.finrank ℚ F * mulHeight (optionDef_69 x) := by
    rw [NumberField.mulHeight_eq (IntermediateFieldNumberFieldNs39.aux_ne_zero_lem_318 ξ),
      NumberField.mulHeight_eq (IntermediateFieldNumberFieldNs39.aux_ne_zero_lem_318 x)]
    have hA : ∏ v : InfinitePlace F, (⨆ o, v (optionDef_69 ξ o)) ^ v.mult ≤
        (B : ℝ) ^ Module.finrank ℚ F * ∏ v : InfinitePlace F, (⨆ o, v (optionDef_69 x o)) ^ v.mult := by
      calc _ ≤ ∏ v : InfinitePlace F, ((B : ℝ) * ⨆ o, v (optionDef_69 x o)) ^ v.mult := by
            apply Finset.prod_le_prod₀
            · intro v _
              exact pow_nonneg (zero_le_one.trans (IntermediateFieldNumberFieldNs39.i_sup_le_lem_25 (fun z => v z) (map_one v) ξ)) _
            · intro v _
              exact pow_le_pow_left₀
                (zero_le_one.trans (IntermediateFieldNumberFieldNs39.i_sup_le_lem_25 (fun z => v z) (map_one v) ξ)) (h_step_40909 v) _
        _ = _ := by
            simp_rw [mul_pow]
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    have hF : ∏ᶠ v : FinitePlace F, (⨆ o, v (optionDef_69 ξ o)) ≤ ∏ᶠ v : FinitePlace F, (⨆ o, v (optionDef_69 x o)) :=
      IntermediateFieldNumberFieldNs39.prod_le_lem_44 (fun v => IntermediateFieldNumberFieldNs39.i_sup_le_lem_25 (fun z => v z) (map_one v) ξ)
        h_step_19910 (IntermediateFieldNumberFieldNs39.place_i_sup_lem_2 x)
    have h0 : 0 ≤ ∏ᶠ v : FinitePlace F, (⨆ o, v (optionDef_69 ξ o)) :=
      finprod_nonneg (fun v => zero_le_one.trans (IntermediateFieldNumberFieldNs39.i_sup_le_lem_25 (fun z => v z) (map_one v) ξ))
    have h1 : 0 ≤ (B : ℝ) ^ Module.finrank ℚ F * ∏ v : InfinitePlace F, (⨆ o, v (optionDef_69 x o)) ^ v.mult :=
      mul_nonneg (pow_nonneg h_step_35682.le _) (Finset.prod_nonneg fun v _ =>
        pow_nonneg (zero_le_one.trans (IntermediateFieldNumberFieldNs39.i_sup_le_lem_25 (fun z => v z) (map_one v) x)) _)
    calc _ ≤ _ := mul_le_mul hA hF h0 h1
      _ = _ := by ring
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
  calc Real.log (mulHeight (optionDef_69 ξ))
      ≤ Real.log ((B : ℝ) ^ Module.finrank ℚ F * mulHeight (optionDef_69 x)) :=
        Real.log_le_log (mulHeight_pos _) h_step_7688
    _ = _ := by
        rw [Real.log_mul (pow_pos h_step_35682 _).ne' (mulHeight_pos _).ne', Real.log_pow]
        ring

theorem mvpoly_le_lem_329 (P : MvPolynomial (Fin 10) ℤ) (h : P.IsHomogeneous 1) :
    P.totalDegree ≤ 1 := by
  by_cases hP : P = 0
  · simp [hP]
  · exact (h.totalDegree hP).le

theorem log_le_lem_871 (n : ℕ) : Real.log ((2 ^ n : ℕ) : ℝ) ≤ n := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end

end aux_sym_8266.X.AuxNs3648

namespace aux_sym_8266.X

open MvPolynomial NumberField IsDedekindDomain aux_sym_8266.G aux_sym_8266.E Height

theorem aux_lem_22446 : numberFieldMvpolyFinrankDef_69 := by
  intro F _ _ y q ξ δ lam mu hLP aux_sym_6910 K aux_sym_1531 T' aux_sym_4831 S hK1 h_step_42362 hD0 hT' aux_sym_8921 h_step_37224 aux_sym_8036 hS
  have h_step_21006 : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have aux_sym_9572 : 1 ≤ T' := by
    rw [hT']
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h_step_36299 : aux_sym_4831 ≠ 0 := by
    rintro rfl
    exact aux_sym_8036 (by simp)
  have h1 : (T' : ℝ) * ∑ w ∈ S, Real.log (Core.numberFieldDef_19 w (q 0 - y 0))⁻¹ ≤
      Height.logHeight₁ (aeval ξ aux_sym_4831) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun w hw => AuxNs3648.log_le_of_number_field_lem_29 F w _ _ T' aux_sym_9572 aux_sym_8036 (hS w hw)).trans
      (AuxNs3648.log_sum_le_of_number_field_lem_10 F S _)
  have h2 := aux_sym_8266.G.aux_lem_2061 F (Fin 10) aux_sym_4831 ξ
  have hnorm : Real.log (aux_sym_1060 aux_sym_4831) ≤ (aux_sym_318 δ : ℝ) := by
    have h_step_48525 := IntermediateFieldNumberFieldNs39.le_of_mvpoly_lem_170 aux_sym_4831 h_step_36299
    calc Real.log (aux_sym_1060 aux_sym_4831) ≤ Real.log ((2 ^ aux_sym_318 δ : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast h_step_37224.2)
      _ ≤ _ := AuxNs3648.log_le_lem_871 _
  have hξ : ∀ i, ξ i = aeval (auxDef_2825 y q) (mu i) := by
    intro i
    have h := congrArg (aeval ξ) (hLP.2.2.1 i)
    rw [aeval_X, aeval_bind₁] at h
    rw [show (fun j => aeval ξ (lam j)) = auxDef_2825 y q from funext aux_sym_6910] at h
    exact h.symm
  have h3 := AuxNs3648.finrank_log_le_of_number_field_lem_23 F (auxDef_2825 y q) ξ mu (2 ^ (δ ^ 2)) Nat.one_le_two_pow
    (fun i => AuxNs3648.mvpoly_le_lem_329 _ (hLP.2.1 i).1) (fun i => (hLP.2.1 i).2) hξ
  have aux_sym_6589 : Height.logHeight (Core.aux_sym_3542 y q) = Height.logHeight (optionDef_69 (auxDef_2825 y q)) := by
    rw [AuxNs3648.aux_eq_lem_8849, logHeight_comp_equiv]
  have hδ1 : 1 ≤ δ := le_trans hK1 h_step_42362
  have h_step_27821 : Real.log ((2 ^ (δ ^ 2) : ℕ) : ℝ) ≤ (aux_sym_318 δ : ℝ) := by
    refine (AuxNs3648.log_le_lem_871 _).trans ?_
    have : δ ^ 2 ≤ aux_sym_318 δ := by
      unfold aux_sym_318
      exact Nat.pow_le_pow_right hδ1 (by omega)
    exact_mod_cast this
  have h_step_23457 := logHeight_nonneg (optionDef_69 ξ)
  have h_step_47574 : (aux_sym_4831.totalDegree : ℝ) ≤ aux_sym_1531 := by exact_mod_cast aux_sym_8921
  set aux_sym_7350 := ∑ w ∈ S, Real.log (Core.numberFieldDef_19 w (q 0 - y 0))⁻¹ with hI0
  set H := Height.logHeight (Core.aux_sym_3542 y q) with hH
  set d := (Module.finrank ℚ F : ℝ) with hd
  set h_step_2921 := (aux_sym_318 δ : ℝ) with hΘ
  set hx := logHeight (optionDef_69 ξ) with hhx
  set aux_sym_1288 := Real.log ((2 ^ (δ ^ 2) : ℕ) : ℝ) with h_step_47151
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have h_step_21353 : (1 : ℝ) ≤ aux_sym_1531 := by exact_mod_cast hD0
  have h_step_20506 : (T' : ℝ) = K * aux_sym_1531 := by rw [hT']; push_cast; ring
  have h_step_23845 : 0 ≤ h_step_2921 := Nat.cast_nonneg _
  have e1 : (aux_sym_4831.totalDegree : ℝ) * hx ≤ aux_sym_1531 * hx := mul_le_mul_of_nonneg_right h_step_47574 h_step_23457
  have e2 : (aux_sym_1531 : ℝ) * hx ≤ aux_sym_1531 * (H + d * h_step_2921) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have : d * aux_sym_1288 ≤ d * h_step_2921 := mul_le_mul_of_nonneg_left h_step_27821 h_step_21006.le
    linarith
  have aux_sym_7858 : d * Real.log (aux_sym_1060 aux_sym_4831) ≤ d * h_step_2921 := mul_le_mul_of_nonneg_left hnorm h_step_21006.le
  have key : (K : ℝ) * aux_sym_1531 * aux_sym_7350 ≤ aux_sym_1531 * H + aux_sym_1531 * (d * h_step_2921) + d * h_step_2921 := by
    rw [← h_step_20506]
    linarith
  have aux_sym_755 : (aux_sym_1531 : ℝ) * (d * h_step_2921) ≤ K * aux_sym_1531 * (d * h_step_2921) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  have aux_sym_6595 : d * h_step_2921 ≤ K * aux_sym_1531 * (d * h_step_2921) := by
    have : (1 : ℝ) ≤ K * aux_sym_1531 := by nlinarith
    nlinarith [mul_nonneg h_step_21006.le h_step_23845]
  rw [← Finset.sum_div]
  have hK0 : (0 : ℝ) < K := by linarith
  have h_step_22084 : (0 : ℝ) < aux_sym_1531 := by linarith
  have hdiff : aux_sym_7350 / d - (H / d / K + 2 * h_step_2921) =
      (K * aux_sym_1531 * aux_sym_7350 - (aux_sym_1531 * H + 2 * (K * aux_sym_1531 * (d * h_step_2921)))) / (d * K * aux_sym_1531) := by
    field_simp
  have : (K * aux_sym_1531 * aux_sym_7350 - (aux_sym_1531 * H + 2 * (K * aux_sym_1531 * (d * h_step_2921)))) / (d * K * aux_sym_1531) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

end aux_sym_8266.X

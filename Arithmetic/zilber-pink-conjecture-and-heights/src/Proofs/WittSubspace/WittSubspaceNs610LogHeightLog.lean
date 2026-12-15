import Mathlib
import Proofs.AbelianHeights.XMvpolyPolyStruct20
import Proofs.WittSubspace.WittSubspaceNs956InfPlaceFin

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.X.WittSubspaceNs610

open MvPolynomial NumberField IsDedekindDomain AbelianHeightsNs446.G AbelianHeightsNs446.E Height

noncomputable section

theorem log_height_log_le_of_prime_spectrum_lem (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (b : F) : ∑ w ∈ S, Real.log (Core.primeSpectrumPrimeSpectrumDef_4 w b)⁻¹ ≤ Height.logHeight₁ b := by
  have h := AbelianHeightsNs446.G.witt_subspace_eq_lem_2956 F (S.map FinitePlace.equivHeightOneSpectrum.symm.toEmbedding) b
  rw [Finset.sum_map] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun w _ => ?_) h
  simp [Core.primeSpectrumPrimeSpectrumDef_4, FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding]

theorem log_le_of_prime_spectrum_lem_2 (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (b t : F)
    (T : ℕ) (hT : 1 ≤ T) (hb : b ≠ 0) (h : Core.primeSpectrumPrimeSpectrumDef_4 w b ≤ Core.primeSpectrumPrimeSpectrumDef_4 w t ^ T) :
    (T : ℝ) * Real.log (Core.primeSpectrumPrimeSpectrumDef_4 w t)⁻¹ ≤ Real.log (Core.primeSpectrumPrimeSpectrumDef_4 w b)⁻¹ := by
  have polynomial_rings_eq_lem_496 : 0 < Core.primeSpectrumPrimeSpectrumDef_4 w b := AbsoluteValue.pos _ hb
  have matrix_linear_exists_lem_1318 : 0 < Core.primeSpectrumPrimeSpectrumDef_4 w t := by
    by_contra hc
    have h0 : Core.primeSpectrumPrimeSpectrumDef_4 w t = 0 := le_antisymm (not_lt.mp hc) (AbsoluteValue.nonneg _ _)
    rw [h0, zero_pow (by omega)] at h
    linarith
  rw [Real.log_inv, Real.log_inv, mul_neg, neg_le_neg_iff, ← Real.log_pow]
  exact Real.log_le_log polynomial_rings_eq_lem_496 h


theorem witt_subspace_eq_lem_1900 {F : Type} [Field F] (y q : Fin 5 → F) :
    Core.primeSpectrumDef_30 y q = wittSubspaceDef_482 (mvpolyPolyDef_302 y q) ∘ finSuccEquiv 10 := by
  funext k
  fin_cases k <;> rfl

theorem log_height_finrank_le_of_mvpoly_poly_lem_18 (F : Type) [Field F] [NumberField F] (x ξ : Fin 10 → F)
    (L : Fin 10 → MvPolynomial (Fin 10) ℤ) (B : ℕ) (hB : 1 ≤ B) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (hN : ∀ i, mvpolyPolySuppDef_6 (L i) ≤ B) (hξ : ∀ i, ξ i = aeval x (L i)) :
    logHeight (wittSubspaceDef_482 ξ) ≤ logHeight (wittSubspaceDef_482 x) + (Module.finrank ℚ F : ℝ) * Real.log B := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h_step_hyp_46328 : ∀ v : InfinitePlace F,
      (⨆ o, v (wittSubspaceDef_482 ξ o)) ≤ (B : ℝ) * ⨆ o, v (wittSubspaceDef_482 x o) := by
    intro v
    have hM := WittSubspaceNs956.witt_subspace_le_lem_1104 (fun z => v z) (map_one v) x
    refine WittSubspaceNs956.witt_subspace_le_lem_604 (fun z => v z) (map_one v) ξ _
      (one_le_mul_of_one_le_of_one_le hB' hM) (fun i => ?_)
    show v (ξ i) ≤ _
    rw [hξ i]
    calc v (aeval x (L i)) ≤ (mvpolyPolySuppDef_6 (L i) : ℝ) * (⨆ o, v (wittSubspaceDef_482 x o)) ^ (L i).totalDegree :=
          WittSubspaceNs956.mvpoly_poly_tot_deg_le_lem_70 v.val (fun z => (WittSubspaceNs956.inf_place_fin_place_abs_eq_lem v z).le) x _ hM
            (fun i => WittSubspaceNs956.witt_subspace_le_lem_1026 (fun z => v z) x i) (L i)
      _ ≤ (B : ℝ) * (⨆ o, v (wittSubspaceDef_482 x o)) ^ 1 := by
          gcongr
          · exact_mod_cast hN i
          · exact hL i
      _ = _ := by rw [pow_one]
  have h_step_hyp_22526 : ∀ v : FinitePlace F, (⨆ o, v (wittSubspaceDef_482 ξ o)) ≤ ⨆ o, v (wittSubspaceDef_482 x o) := by
    intro v
    have hM := WittSubspaceNs956.witt_subspace_le_lem_1104 (fun z => v z) (map_one v) x
    refine WittSubspaceNs956.witt_subspace_le_lem_604 (fun z => v z) (map_one v) ξ _ hM (fun i => ?_)
    show v (ξ i) ≤ _
    rw [hξ i]
    calc v (aeval x (L i)) ≤ (⨆ o, v (wittSubspaceDef_482 x o)) ^ (L i).totalDegree :=
          WittSubspaceNs956.mvpoly_poly_tot_deg_le_lem_86 v.val (WittSubspaceNs956.fin_place_le_lem_26 v) (fun z => WittSubspaceNs956.witt_subspace_le_of_fin_place_lem_72 v z) x _ hM
            (fun i => WittSubspaceNs956.witt_subspace_le_lem_1026 (fun z => v z) x i) (L i)
      _ ≤ (⨆ o, v (wittSubspaceDef_482 x o)) ^ 1 := pow_le_pow_right₀ hM (hL i)
      _ = _ := pow_one _
  have h_lt_hyp_1470 : (0 : ℝ) < B := by linarith
  have h_eq_hyp_1326 : mulHeight (wittSubspaceDef_482 ξ) ≤ (B : ℝ) ^ Module.finrank ℚ F * mulHeight (wittSubspaceDef_482 x) := by
    rw [NumberField.mulHeight_eq (WittSubspaceNs956.witt_subspace_ne_zero_lem_78 ξ),
      NumberField.mulHeight_eq (WittSubspaceNs956.witt_subspace_ne_zero_lem_78 x)]
    have hA : ∏ v : InfinitePlace F, (⨆ o, v (wittSubspaceDef_482 ξ o)) ^ v.mult ≤
        (B : ℝ) ^ Module.finrank ℚ F * ∏ v : InfinitePlace F, (⨆ o, v (wittSubspaceDef_482 x o)) ^ v.mult := by
      calc _ ≤ ∏ v : InfinitePlace F, ((B : ℝ) * ⨆ o, v (wittSubspaceDef_482 x o)) ^ v.mult := by
            apply Finset.prod_le_prod₀
            · intro v _
              exact pow_nonneg (zero_le_one.trans (WittSubspaceNs956.witt_subspace_le_lem_1104 (fun z => v z) (map_one v) ξ)) _
            · intro v _
              exact pow_le_pow_left₀
                (zero_le_one.trans (WittSubspaceNs956.witt_subspace_le_lem_1104 (fun z => v z) (map_one v) ξ)) (h_step_hyp_46328 v) _
        _ = _ := by
            simp_rw [mul_pow]
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    have hF : ∏ᶠ v : FinitePlace F, (⨆ o, v (wittSubspaceDef_482 ξ o)) ≤ ∏ᶠ v : FinitePlace F, (⨆ o, v (wittSubspaceDef_482 x o)) :=
      WittSubspaceNs956.prod_le_lem_178 (fun v => WittSubspaceNs956.witt_subspace_le_lem_1104 (fun z => v z) (map_one v) ξ)
        h_step_hyp_22526 (WittSubspaceNs956.fin_place_eq_lem_36 x)
    have h0 : 0 ≤ ∏ᶠ v : FinitePlace F, (⨆ o, v (wittSubspaceDef_482 ξ o)) :=
      finprod_nonneg (fun v => zero_le_one.trans (WittSubspaceNs956.witt_subspace_le_lem_1104 (fun z => v z) (map_one v) ξ))
    have h1 : 0 ≤ (B : ℝ) ^ Module.finrank ℚ F * ∏ v : InfinitePlace F, (⨆ o, v (wittSubspaceDef_482 x o)) ^ v.mult :=
      mul_nonneg (pow_nonneg h_lt_hyp_1470.le _) (Finset.prod_nonneg fun v _ =>
        pow_nonneg (zero_le_one.trans (WittSubspaceNs956.witt_subspace_le_lem_1104 (fun z => v z) (map_one v) x)) _)
    calc _ ≤ _ := mul_le_mul hA hF h0 h1
      _ = _ := by ring
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
  calc Real.log (mulHeight (wittSubspaceDef_482 ξ))
      ≤ Real.log ((B : ℝ) ^ Module.finrank ℚ F * mulHeight (wittSubspaceDef_482 x)) :=
        Real.log_le_log (mulHeight_pos _) h_eq_hyp_1326
    _ = _ := by
        rw [Real.log_mul (pow_pos h_lt_hyp_1470 _).ne' (mulHeight_pos _).ne', Real.log_pow]
        ring

theorem tot_deg_le_of_mvpoly_poly_lem_334 (P : MvPolynomial (Fin 10) ℤ) (h : P.IsHomogeneous 1) :
    P.totalDegree ≤ 1 := by
  by_cases hP : P = 0
  · simp [hP]
  · exact (h.totalDegree hP).le

theorem log_le_lem_1616 (n : ℕ) : Real.log ((2 ^ n : ℕ) : ℝ) ≤ n := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end

end AbelianHeightsNs446.X.WittSubspaceNs610

namespace AbelianHeightsNs446.X

open MvPolynomial NumberField IsDedekindDomain AbelianHeightsNs446.G AbelianHeightsNs446.E Height

theorem finrank_lt_lem_76 : PrimeSpectrumTotDegStruct := by
  intro F _ _ y q ξ δ lam mu hLP val_fld_4140 K CoreArithmeticNs646 T' SchemesCurvesNs450 S hK1 h_le_hyp_11792 hD0 hT' IsPolyCoeffNatDegLePred6 h_eq_hyp_6460 coeff_ne_zero_of_val_lem hS
  have h_lt_hyp_842 : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have val_fld_5822 : 1 ≤ T' := by
    rw [hT']
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h_ne_zero_hyp_1302 : SchemesCurvesNs450 ≠ 0 := by
    rintro rfl
    exact coeff_ne_zero_of_val_lem (by simp)
  have h1 : (T' : ℝ) * ∑ w ∈ S, Real.log (Core.primeSpectrumPrimeSpectrumDef_4 w (q 0 - y 0))⁻¹ ≤
      Height.logHeight₁ (aeval ξ SchemesCurvesNs450) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun w hw => WittSubspaceNs610.log_le_of_prime_spectrum_lem_2 F w _ _ T' val_fld_5822 coeff_ne_zero_of_val_lem (hS w hw)).trans
      (WittSubspaceNs610.log_height_log_le_of_prime_spectrum_lem F S _)
  have h2 := AbelianHeightsNs446.G.witt_subspace_eq_zero_lem_32 F (Fin 10) SchemesCurvesNs450 ξ
  have hnorm : Real.log (mvpolyPolySuppDef_6 SchemesCurvesNs450) ≤ (ConvexMeasureNs86 δ : ℝ) := by
    have h_eq_hyp_8490 := WittSubspaceNs956.witt_subspace_le_of_mvpoly_poly_lem_72 SchemesCurvesNs450 h_ne_zero_hyp_1302
    calc Real.log (mvpolyPolySuppDef_6 SchemesCurvesNs450) ≤ Real.log ((2 ^ ConvexMeasureNs86 δ : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast h_eq_hyp_6460.2)
      _ ≤ _ := WittSubspaceNs610.log_le_lem_1616 _
  have hξ : ∀ i, ξ i = aeval (mvpolyPolyDef_302 y q) (mu i) := by
    intro i
    have h := congrArg (aeval ξ) (hLP.2.2.1 i)
    rw [aeval_X, aeval_bind₁] at h
    rw [show (fun j => aeval ξ (lam j)) = mvpolyPolyDef_302 y q from funext val_fld_4140] at h
    exact h.symm
  have h3 := WittSubspaceNs610.log_height_finrank_le_of_mvpoly_poly_lem_18 F (mvpolyPolyDef_302 y q) ξ mu (2 ^ (δ ^ 2)) Nat.one_le_two_pow
    (fun i => WittSubspaceNs610.tot_deg_le_of_mvpoly_poly_lem_334 _ (hLP.2.1 i).1) (fun i => (hLP.2.1 i).2) hξ
  have core_arithmetic_eq_lem_15176 : Height.logHeight (Core.primeSpectrumDef_30 y q) = Height.logHeight (wittSubspaceDef_482 (mvpolyPolyDef_302 y q)) := by
    rw [WittSubspaceNs610.witt_subspace_eq_lem_1900, logHeight_comp_equiv]
  have hδ1 : 1 ≤ δ := le_trans hK1 h_le_hyp_11792
  have h_log_hyp_276 : Real.log ((2 ^ (δ ^ 2) : ℕ) : ℝ) ≤ (ConvexMeasureNs86 δ : ℝ) := by
    refine (WittSubspaceNs610.log_le_lem_1616 _).trans ?_
    have : δ ^ 2 ≤ ConvexMeasureNs86 δ := by
      unfold ConvexMeasureNs86
      exact Nat.pow_le_pow_right hδ1 (by omega)
    exact_mod_cast this
  have h_log_height_eq_hyp_8 := logHeight_nonneg (wittSubspaceDef_482 ξ)
  have h_tot_deg_le_hyp_84 : (SchemesCurvesNs450.totalDegree : ℝ) ≤ CoreArithmeticNs646 := by exact_mod_cast IsPolyCoeffNatDegLePred6
  set matrixLinearDef_1086 := ∑ w ∈ S, Real.log (Core.primeSpectrumPrimeSpectrumDef_4 w (q 0 - y 0))⁻¹ with hI0
  set H := Height.logHeight (Core.primeSpectrumDef_30 y q) with hH
  set d := (Module.finrank ℚ F : ℝ) with hd
  set h_eq_hyp_460 := (ConvexMeasureNs86 δ : ℝ) with hΘ
  set hx := logHeight (wittSubspaceDef_482 ξ) with hhx
  set MatrixLinearNs380 := Real.log ((2 ^ (δ ^ 2) : ℕ) : ℝ) with h_ne_zero_hyp_1758
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have h_le_hyp_5952 : (1 : ℝ) ≤ CoreArithmeticNs646 := by exact_mod_cast hD0
  have h_eq_hyp_3612 : (T' : ℝ) = K * CoreArithmeticNs646 := by rw [hT']; push_cast; ring
  have h_le_hyp_6660 : 0 ≤ h_eq_hyp_460 := Nat.cast_nonneg _
  have e1 : (SchemesCurvesNs450.totalDegree : ℝ) * hx ≤ CoreArithmeticNs646 * hx := mul_le_mul_of_nonneg_right h_tot_deg_le_hyp_84 h_log_height_eq_hyp_8
  have e2 : (CoreArithmeticNs646 : ℝ) * hx ≤ CoreArithmeticNs646 * (H + d * h_eq_hyp_460) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have : d * MatrixLinearNs380 ≤ d * h_eq_hyp_460 := mul_le_mul_of_nonneg_left h_log_hyp_276 h_lt_hyp_842.le
    linarith
  have matrix_linear_eq_lem_9940 : d * Real.log (mvpolyPolySuppDef_6 SchemesCurvesNs450) ≤ d * h_eq_hyp_460 := mul_le_mul_of_nonneg_left hnorm h_lt_hyp_842.le
  have key : (K : ℝ) * CoreArithmeticNs646 * matrixLinearDef_1086 ≤ CoreArithmeticNs646 * H + CoreArithmeticNs646 * (d * h_eq_hyp_460) + d * h_eq_hyp_460 := by
    rw [← h_eq_hyp_3612]
    linarith
  have matrix_linear_eq_lem_662 : (CoreArithmeticNs646 : ℝ) * (d * h_eq_hyp_460) ≤ K * CoreArithmeticNs646 * (d * h_eq_hyp_460) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  have matrix_linear_eq_lem_8308 : d * h_eq_hyp_460 ≤ K * CoreArithmeticNs646 * (d * h_eq_hyp_460) := by
    have : (1 : ℝ) ≤ K * CoreArithmeticNs646 := by nlinarith
    nlinarith [mul_nonneg h_lt_hyp_842.le h_le_hyp_6660]
  rw [← Finset.sum_div]
  have hK0 : (0 : ℝ) < K := by linarith
  have h_lt_hyp_876 : (0 : ℝ) < CoreArithmeticNs646 := by linarith
  have hdiff : matrixLinearDef_1086 / d - (H / d / K + 2 * h_eq_hyp_460) =
      (K * CoreArithmeticNs646 * matrixLinearDef_1086 - (CoreArithmeticNs646 * H + 2 * (K * CoreArithmeticNs646 * (d * h_eq_hyp_460)))) / (d * K * CoreArithmeticNs646) := by
    field_simp
  have : (K * CoreArithmeticNs646 * matrixLinearDef_1086 - (CoreArithmeticNs646 * H + 2 * (K * CoreArithmeticNs646 * (d * h_eq_hyp_460)))) / (d * K * CoreArithmeticNs646) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

end AbelianHeightsNs446.X

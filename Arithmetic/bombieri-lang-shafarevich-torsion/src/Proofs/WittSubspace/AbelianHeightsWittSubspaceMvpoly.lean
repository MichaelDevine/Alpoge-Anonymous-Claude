module
public import Proofs.WittSubspace.SchemesCurvesNs210ArtinGaloisPrime
public import Proofs.SchemesCurves.SchemesCurvesNs210SchemesCurvesMem

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open IsDedekindDomain NumberField MvPolynomial KaehlerDifferential SchemesCurvesNs210

private theorem witt_subspace_prop_of_mvpoly_poly_lem_130 (h_step_hyp_13586 : IsPrimeSpectrumValIffPred) (h_step_hyp_45946 : IsPrimeSpectrumExistsPred2)
    (hLog : IsPrimeSpectrumFinrankPrimeLePred) (h_eq_hyp_1572 : IsPrimeSpectrumEqPred) (h_step_hyp_54796 : IsAbelianHeightsEqPred334)
    (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : CoreArithmeticNs3768 g M → L)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F)
    (m m₀ : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g) (a : L) (N₁ δ : ℕ) (hN₁ : 0 < N₁)
    (h_lt_hyp_894 : ρ (X (IsMatrixLinearLtPred38 hM)) ≠ 0) (hy : y ≠ 0) (ha : a ≠ 0)
    (hInt : IsMvpolyPolyPropPred224 hM ρ y m₀ N₁) (h_step_hyp_31798 : IsMvpolyPolyPropPred12 hM ρ δ)
    (sumDef_264 : AbelianHeightsNs168.sum_eq_lem_32 m = algebraMap L (mvpolyPolyDef_804 hM ρ) a • AbelianHeightsNs168.sum_eq_lem_32 m₀)
    (w : HeightOneSpectrum (𝓞 L)) (L' : Type) [Field L'] [NumberField L'] [Algebra L L']
    (K' : Type) [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra (mvpolyPolyDef_804 hM ρ) K']
    [IsScalarTower L L' K'] [IsScalarTower L (mvpolyPolyDef_804 hM ρ) K']
    (w' : HeightOneSpectrum (𝓞 L'))
    (hinj : Function.Injective (Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom L (mvpolyPolyDef_804 hM ρ) K') (IsScalarTower.toAlgHom L L' K')))
    (htop : IntermediateField.adjoin L' (Set.range (algebraMap (mvpolyPolyDef_804 hM ρ) K')) = ⊤)
    (hw' : IsAbovePlace w w') :
    ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
      (∀ x : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x ∈ O) ∧
      (m.primeSpectrumDef_46 w w' O).Nonempty ∧ ∀ t ∈ m.primeSpectrumDef_46 w w' O,
        Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
          Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) ≤ t := by
  set r : CoreArithmeticNs3768 g M → K' := fun c =>
    algebraMap (mvpolyPolyDef_804 hM ρ) K' (IsDiffMatrixMatrixEventuallyPred hM ρ c) with h_step_hyp_7974
  have h_step_hyp_54948 : IntermediateField.adjoin L' (Set.range r) = ⊤ := schemes_curves_eq_of_mvpoly_poly_lem_160 hM ρ htop
  have hr0 : r (IsMatrixLinearLtPred38 hM) = 1 := by
    simp only [h_step_hyp_7974, schemes_curves_eq_of_mvpoly_poly_lem_14 hM ρ h_lt_hyp_894, map_one]
  have hx : IsTranscendenceBasis L' fun j =>
      algebraMap (mvpolyPolyDef_804 hM ρ) K' (m.coord j : mvpolyPolyDef_804 hM ρ) :=
    schemes_curves_prop_of_inj_lem_4 (fun j => (m.coord j : mvpolyPolyDef_804 hM ρ))
      m.isTranscendenceBasis hinj htop
  obtain ⟨L'', _, _, _, K'', _, _, _, _, _, _, w'', matrix_linear_eq_lem_2192, h_step_hyp_19126, h_step_hyp_5892, prop_fld_1970, hx0, hu, h_step_hyp_2084⟩ :=
    h_step_hyp_45946 L' K' g (CoreArithmeticNs3768 g M) r (IsMatrixLinearLtPred38 hM) _ w' h_step_hyp_54948 hr0 hx
  let _ : Algebra L L'' := ((algebraMap L' L'').comp (algebraMap L L')).toAlgebra
  have _ : IsScalarTower L L' L'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra (mvpolyPolyDef_804 hM ρ) K'' :=
    ((algebraMap K' K'').comp (algebraMap (mvpolyPolyDef_804 hM ρ) K')).toAlgebra
  let _ : Algebra L K'' := ((algebraMap L' K'').comp (algebraMap L L')).toAlgebra
  have _ : IsScalarTower (mvpolyPolyDef_804 hM ρ) K' K'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower L L'' K'' := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap L' K'' (algebraMap L L' c) = algebraMap L'' K'' (algebraMap L' L'' (algebraMap L L' c))
    exact IsScalarTower.algebraMap_apply L' L'' K'' _
  have _ : IsScalarTower L (mvpolyPolyDef_804 hM ρ) K'' := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap L' K'' (algebraMap L L' c) =
      algebraMap K' K'' (algebraMap (mvpolyPolyDef_804 hM ρ) K' (algebraMap L _ c))
    rw [← IsScalarTower.algebraMap_apply L (mvpolyPolyDef_804 hM ρ) K',
      IsScalarTower.algebraMap_apply L L' K', ← IsScalarTower.algebraMap_apply L' K' K'']
  have hw'' : IsAbovePlace w w'' := artin_galois_prop_of_prime_spectrum_ideal_lem_10 hw' h_step_hyp_19126
  set u : Fin g → K'' := fun j => mvpolyPolyDef_894 hM ρ (matrix_linear_eq_lem_2192 j.succ) / mvpolyPolyDef_894 hM ρ (matrix_linear_eq_lem_2192 0)
    with h_step_hyp_27284
  have hu' : AlgebraicIndependent L'' u := hu
  have h_ne_zero_hyp_2016 : mvpolyPolyDef_894 hM ρ (matrix_linear_eq_lem_2192 0) ≠ (0 : K'') := hx0
  have h_step_hyp_20234 : IntermediateField.adjoin L''
      (Set.range (algebraMap (mvpolyPolyDef_804 hM ρ) K'')) = ⊤ :=
    schemes_curves_eq_lem_4012 (L' := L') (K := mvpolyPolyDef_804 hM ρ) (K' := K') htop h_step_hyp_5892
  obtain ⟨hfd, hrank⟩ := h_step_hyp_31798 L'' K'' matrix_linear_eq_lem_2192 h_step_hyp_20234 hu'
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin L'' (Set.range u)) K'' := by
    haveI := hfd
    infer_instance
  obtain ⟨h_step_hyp_15784, h_eq_hyp_7290, h_step_hyp_52008, h_step_hyp_45684⟩ := h_step_hyp_13586 L'' K'' g u w'' hu' halg
  obtain ⟨l, hl, h_log_height_eq_hyp_10⟩ := prime_val_lt_of_prime_spectrum_lem w
  have h_step_hyp_2158 : w''.valuation L'' (l : L'') < 1 := by
    rw [← map_natCast (algebraMap L L'') l]
    exact (hw'' _).2 h_log_height_eq_hyp_10
  have hlq : (l : L'') ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  obtain ⟨h_step_hyp_33018, h_step_hyp_37834⟩ := h_step_hyp_45684 (l : L'') hlq h_step_hyp_2158
  have diff_on_diff_exists_lem_8 := hLog L'' K'' g δ l u w'' (l : L'') h_step_hyp_15784 hl h_step_hyp_2158 hu' hfd hrank h_eq_hyp_7290 h_step_hyp_52008 hlq h_step_hyp_2158
    h_step_hyp_33018 h_step_hyp_37834
  obtain ⟨matrix_det_ne_zero_of_lin_indep_lem_4, hyb, hsup, h_step_hyp_37882⟩ := fin_place_val_exists_of_prime_spectrum_lem w y hy
  obtain ⟨B, hB⟩ := schemes_curves_eq_lem_2838 (k := L'') u hu' halg
  have h_step_hyp_42332 : exteriorPower.ιMulti K'' g (fun j => D L'' K'' (u j)) = exteriorPower.ιMulti K'' g B := by
    congr 1
    funext j
    exact (hB j).symm
  obtain ⟨γ, h_step_hyp_11090⟩ : ∃ γ : K'', γ =
      algebraMap (mvpolyPolyDef_804 hM ρ) K'' (m₀.coeff : mvpolyPolyDef_804 hM ρ) *
        B.det (fun j => D L'' K'' (algebraMap (mvpolyPolyDef_804 hM ρ) K''
          (m₀.coord j : mvpolyPolyDef_804 hM ρ))) := ⟨_, rfl⟩
  have h_step_hyp_43744 : m₀.primeSpectrumCoeffDef L'' K'' = γ • exteriorPower.ιMulti K'' g B := by
    rw [AbelianHeightsNs168.primeSpectrumCoeffDef, det_eq_lem_320 B, smul_smul, h_step_hyp_11090]
  have hγ : γ ≠ 0 := by
    rw [h_step_hyp_11090]
    refine mul_ne_zero ?_ (det_ne_zero_of_submodule_lem_2 B _ (submodule_eq_lem_52 _ ?_))
    · refine (map_ne_zero_iff _ (algebraMap (mvpolyPolyDef_804 hM ρ) K'').injective).2 ?_
      intro h
      exact m₀.coeff_ne_zero (by simpa using h)
    · exact schemes_curves_eq_lem_3380 (fun j => (m₀.coord j : mvpolyPolyDef_804 hM ρ))
        m₀.isTranscendenceBasis.isAlgebraic_field h_step_hyp_20234
  have h_ne_zero_hyp_640 : m₀.primeSpectrumCoeffDef L'' K'' ≠ 0 := by
    rw [h_step_hyp_43744]
    exact smul_ne_zero hγ (schemes_curves_ne_zero_lem_112 B)
  obtain ⟨Y, h_step_hyp_30266⟩ : ∃ Y : K'', Y = algebraMap L K'' (y matrix_det_ne_zero_of_lin_indep_lem_4 ^ 2) := ⟨_, rfl⟩
  have hY : Y ≠ 0 := by
    rw [h_step_hyp_30266]
    exact (map_ne_zero_iff _ (algebraMap L K'').injective).2 (pow_ne_zero 2 hyb)
  obtain ⟨β, h_step_hyp_11606⟩ : ∃ β : K'', β = (Y * γ)⁻¹ := ⟨_, rfl⟩
  have hβ : exteriorPower.ιMulti K'' g (fun j => D L'' K'' (u j)) =
      β • (algebraMap L K'' (y matrix_det_ne_zero_of_lin_indep_lem_4 ^ 2) • m₀.primeSpectrumCoeffDef L'' K'') := by
    rw [h_step_hyp_42332, h_step_hyp_43744, ← h_step_hyp_30266, smul_smul, smul_smul, h_step_hyp_11606, mul_assoc,
      inv_mul_cancel₀ (mul_ne_zero hY hγ), one_smul]
  have hI := hInt L'' K'' matrix_det_ne_zero_of_lin_indep_lem_4 matrix_linear_eq_lem_2192 β hyb h_ne_zero_hyp_2016 h_ne_zero_hyp_640 hβ
  have hcst : ∀ e : L'', w''.valuation L'' e ≤ 1 → algebraMap L'' K'' e ∈ h_step_hyp_15784 :=
    fun e he => (h_step_hyp_52008 e).2 he
  have h_mem_hyp_922 : ∀ j, u j ∈ h_step_hyp_15784 := by
    intro j
    have h := (h_eq_hyp_7290 (X j)).2 (by
      intro d
      rw [MvPolynomial.coeff_X']
      split_ifs
      · simp
      · simp)
    simpa using h
  have h_not_hyp_44 : (N₁ : K'') * β ∈ h_step_hyp_15784 := by
    refine schemes_curves_mem_lem_406 h_step_hyp_15784 _ ?_ _ hI
    rintro t ((((⟨e, rfl⟩ | ⟨IsDerivExistsPred14, rfl⟩) | ⟨c, rfl⟩) | ⟨c, rfl⟩))
    · refine hcst _ ?_
      exact w''.valuation_le_one ⟨(e : L''), e.2⟩
    · exact hcst _ (prop_fld_1970 _ _)
    · show algebraMap L K'' (y c / y matrix_det_ne_zero_of_lin_indep_lem_4) ∈ h_step_hyp_15784
      rw [IsScalarTower.algebraMap_apply L L'' K'']
      exact hcst _ ((val_iff_of_prime_spectrum_lem_18 hw'' _).2 (h_step_hyp_37882 c))
    · refine schemes_curves_mem_lem_406 h_step_hyp_15784 _ ?_ _ (h_step_hyp_2084 c)
      rintro t (⟨e, he, rfl⟩ | ⟨j, rfl⟩)
      · exact hcst e he
      · exact h_mem_hyp_922 j
  have h_step_hyp_61992 := h_step_hyp_54796 g L (mvpolyPolyDef_804 hM ρ) m m₀ a L'' K'' sumDef_264
  have h_mem_hyp_1840 : ∀ t ∈ m.primeSpectrumDef_46 w w'' h_step_hyp_15784,
      Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
        Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) ≤ t := by
    rintro t ⟨c, hc, core_arithmetic_prop_lem_2620, rfl⟩
    have hC : algebraMap L'' K'' c ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap L'' K'').injective]
      exact hc
    have hmem := schemes_curves_prop_lem_1162 h_step_hyp_15784 u B hB _ _ (algebraMap L K'' a) β Y (algebraMap L'' K'' c)
      ((l : K'') ^ (if δ < l then 0 else g * (2 * padicValNat l δ.factorial + 2))) (N₁ : K'')
      h_step_hyp_61992 (h_step_hyp_30266 ▸ hβ) h_not_hyp_44 diff_on_diff_exists_lem_8 hC hY core_arithmetic_prop_lem_2620
    set E := if δ < l then 0 else g * (2 * padicValNat l δ.factorial + 2) with hE
    have hint : w''.valuation L'' (algebraMap L L'' (((l ^ E : ℕ) : L) * N₁ * a) /
        (c * algebraMap L L'' (y matrix_det_ne_zero_of_lin_indep_lem_4 ^ 2))) ≤ 1 := by
      refine (h_step_hyp_52008 _).1 ?_
      convert hmem using 1
      simp only [map_div₀, map_mul, map_natCast, map_pow, Nat.cast_pow, h_step_hyp_30266,
        ← IsScalarTower.algebraMap_apply L L'' K'']
    rw [hsup]
    have hdvd : l ^ E * N₁ ∣ N₁ * δ.factorial ^ (4 * g) := by
      rw [mul_comm (l ^ E)]
      exact mul_dvd_mul_left _ (padic_val_lt_of_prime_lem g δ l hl)
    exact fin_place_log_finite_of_prime_spectrum_val_lem hw'' a (y matrix_det_ne_zero_of_lin_indep_lem_4) c (l ^ E) N₁ _ ha hyb hc
      (pow_ne_zero _ hl.ne_zero) hN₁.ne'
      (mul_ne_zero hN₁.ne' (pow_ne_zero _ (Nat.factorial_ne_zero _))) hdvd hint
  obtain ⟨h_step_hyp_6878, h_step_hyp_5792⟩ := h_eq_hyp_1572 g L (mvpolyPolyDef_804 hM ρ) m w _ L' L'' K' K'' w' w'' h_step_hyp_15784
    h_step_hyp_19126 h_step_hyp_52008 h_mem_hyp_1840
  have h_deg_tot_deg_le_hyp := ideal_norm_ideal_ne_zero_of_prime_spectrum_lem_6 w
  have h_dvd_hyp_224 : ((Ideal.absNorm w.asIdeal : ℕ) : L'') ≠ 0 := by
    rw [← map_natCast (algebraMap L L'')]
    rw [ne_eq, map_eq_zero_iff _ (algebraMap L L'').injective]
    exact h_deg_tot_deg_le_hyp.1
  have h_val_hyp_48 : w''.valuation L'' ((Ideal.absNorm w.asIdeal : ℕ) : L'') < 1 := by
    rw [← map_natCast (algebraMap L L'')]
    exact (hw'' _).2 h_deg_tot_deg_le_hyp.2
  obtain ⟨h_step_hyp_40012, -⟩ := h_step_hyp_45684 _ h_dvd_hyp_224 h_val_hyp_48
  have h_eq_hyp_4600 : ∀ x : K', ∃ k : ℕ,
      algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x ∈ h_step_hyp_15784.comap (algebraMap K' K'') := by
    intro x
    obtain ⟨k, hk⟩ := h_step_hyp_40012 (algebraMap K' K'' x)
    refine ⟨k, ?_⟩
    change algebraMap K' K'' (algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x) ∈ h_step_hyp_15784
    convert hk using 1
    simp only [map_mul, map_pow, map_natCast]
  refine ⟨h_step_hyp_15784.comap (algebraMap K' K''), h_step_hyp_6878, h_eq_hyp_4600, ?_, h_step_hyp_5792⟩
  have h_step_hyp_18298 : ∀ j, algebraMap (mvpolyPolyDef_804 hM ρ) K' (m.coord j : mvpolyPolyDef_804 hM ρ) ≠ 0 :=
    fun j => hx.1.ne_zero j
  set contDef_48 : Fin g → K'ˣ := fun j => Units.mk0 _ (h_step_hyp_18298 j)
  obtain ⟨k, hk⟩ := h_eq_hyp_4600 (algebraMap (mvpolyPolyDef_804 hM ρ) K' (m.coeff : mvpolyPolyDef_804 hM ρ) *
    ∏ j, (contDef_48 j : K'))
  have h_ideal_norm_ideal_ne_zero_hyp_8 : ((Ideal.absNorm w.asIdeal : ℕ) : L') ≠ 0 := by
    rw [← map_natCast (algebraMap L L')]
    rw [ne_eq, map_eq_zero_iff _ (algebraMap L L').injective]
    exact h_deg_tot_deg_le_hyp.1
  refine ⟨_, ((Ideal.absNorm w.asIdeal : ℕ) : L')⁻¹ ^ k, pow_ne_zero _ (inv_ne_zero h_ideal_norm_ideal_ne_zero_hyp_8),
    ⟨1, fun _ => _, fun _ => contDef_48, fun _ => hk, ?_⟩, rfl⟩
  rw [AbelianHeightsNs168.primeSpectrumCoeffDef, Fin.sum_univ_one, smul_smul]
  dsimp only
  rw [show (fun j => D L' K' (algebraMap (mvpolyPolyDef_804 hM ρ) K'
      (m.coord j : mvpolyPolyDef_804 hM ρ))) = fun j => D L' K' ((contDef_48 j : K'ˣ) : K') from rfl,
    prod_eq_lem_178]
  congr 1
  rw [← mul_assoc, IsScalarTower.algebraMap_apply L L' K', ← map_mul, map_pow, map_natCast,
    ← mul_pow, inv_mul_cancel₀ h_ideal_norm_ideal_ne_zero_hyp_8, one_pow, map_one, one_mul]

theorem witt_subspace_eq_lem_3310 : IsAbelianHeightsEqPred1116 := by
  intro h_step_hyp_13586 h_step_hyp_45946 hLog h_eq_hyp_1572 h_step_hyp_54796 g M hM L _ _ y F _ _ ρ m m₀ a N₁ δ h_lt_hyp_894 hy ha hN₁ hInt
    h_step_hyp_31798 sumDef_264 w L' _ _ _ K' _ _ _ _ _ _ w' hinj htop hw'
  exact witt_subspace_prop_of_mvpoly_poly_lem_130 h_step_hyp_13586 h_step_hyp_45946 hLog h_eq_hyp_1572 h_step_hyp_54796 g M hM L y F ρ m m₀ a N₁ δ hN₁ h_lt_hyp_894
    hy ha hInt h_step_hyp_31798 sumDef_264 w L' K' w' hinj htop hw'

end Arithmetic2.AbelianHeights

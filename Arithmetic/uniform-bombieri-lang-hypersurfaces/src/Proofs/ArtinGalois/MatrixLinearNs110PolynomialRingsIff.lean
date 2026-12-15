import Proofs.ArtinGalois.MatrixLinearNs110ProdEqPred16

noncomputable section

namespace Arithmetic2.MilnorWood.MatrixLinearNs110

open NumberField Height Module Polynomial

namespace ArtinGaloisNs1322

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem polynomial_rings_iff_lem_186 {d : ℕ} {f : F[X]} {β : Fin d → K}
    (h : f.map (algebraMap F K) = ∏ i, (X - C (β i))) (x : K) : aeval x f = 0 ↔ ∃ j, x = β j := by
  rw [aeval_def, eval₂_eq_eval_map, h, eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

theorem combinatoricsGraphDef_24 {d : ℕ} {f : F[X]} {β : Fin d → K}
    (h : f.map (algebraMap F K) = ∏ i, (X - C (β i))) (σ : K ≃ₐ[F] K) (i : Fin d) :
    ∃ j, σ (β i) = β j := by
  rw [← polynomial_rings_iff_lem_186 h, aeval_algHom_apply, (polynomial_rings_iff_lem_186 h _).2 ⟨i, rfl⟩, map_zero]

theorem finrank_le_lem [FiniteDimensional F K] [IsGalois F K] {d : ℕ} {f : F[X]} {β : Fin d → K}
    (h : f.map (algebraMap F K) = ∏ i, (X - C (β i)))
    (htop : IntermediateField.adjoin F (Set.range β) = ⊤) : finrank F K ≤ d ^ d := by
  classical
  rw [← IsGalois.card_aut_eq_finrank]
  let φ : (K ≃ₐ[F] K) → (Fin d → Fin d) := fun σ i => (combinatoricsGraphDef_24 h σ i).choose
  have hφ : ∀ σ i, σ (β i) = β (φ σ i) := fun σ i => (combinatoricsGraphDef_24 h σ i).choose_spec
  have hadj : Algebra.adjoin F (Set.range β) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra, htop, IntermediateField.top_toSubalgebra]
  have hinj : Function.Injective φ := by
    intro σ τ hστ
    apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.ext_of_adjoin_eq_top hadj
    rintro _ ⟨i, rfl⟩
    change σ (β i) = τ (β i)
    rw [hφ, hφ, hστ]
  calc Nat.card (K ≃ₐ[F] K) ≤ Nat.card (Fin d → Fin d) := Nat.card_le_card_of_injective φ hinj
    _ = d ^ d := by simp


section
variable [NumberField F] [NumberField K]

theorem fin_place_abs_subset_of_inj_lem (sums : FinPlaceInjStruct4) (good : InjAbsStruct2) {d : ℕ} {f : F[X]} {β : Fin d → K}
    (coeff_ne_zero_of_val_lem : f ≠ 0) (hIs : IsProdEqPred16 f β) (hinj : Function.Injective β) :
    IsFinPlaceAbsExistsPred β ⊆ InjSurjStruct K {w : FinitePlace F | ¬ ArtinGaloisNs3078 f w} := by
  intro v core_arithmetic_eq_lem_15176
  obtain ⟨i, j, a, b, hij, hlt⟩ := core_arithmetic_eq_lem_15176
  by_contra h_mem_hyp_2832
  have hvu : v ∈ InjSurjStruct K (Set.univ : Set (FinitePlace F)) := by
    rw [(sums.2.2.1 F K).1]; trivial
  obtain ⟨w, -, hw⟩ := hvu
  have h_step_hyp_20044 : ArtinGaloisNs3078 f w := by
    by_contra hg
    exact h_mem_hyp_2832 ⟨w, hg, hw⟩
  obtain ⟨c, e, hc, hce⟩ := (good F K d f β coeff_ne_zero_of_val_lem hIs hinj).2 w h_step_hyp_20044
  have hv' : v ∈ InjSurjStruct K {w} := ⟨w, rfl, hw⟩
  have hc' : algebraMap F K c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have key : ∀ k l, k ≠ l → v (β k - β l) = v (algebraMap F K c) := by
    intro k l artin_galois_exists_lem_838
    have h1 := (hce v hv' k).2 l artin_galois_exists_lem_838
    rw [← div_mul_cancel₀ (β k - β l) hc', map_mul, h1, one_mul]
  by_cases hab : a = b
  · subst hab
    simp only [sub_self, map_zero] at hlt
    exact absurd hlt (not_lt.2 (apply_nonneg v _))
  · rw [key i j hij, key a b hab] at hlt
    exact lt_irrefl _ hlt

theorem discr_log_prime_le_lem (good : InjAbsStruct2) (core_arithmetic_eq_lem_11162 : FinPlaceGaloisIdealStruct) [IsGalois F K] {d : ℕ}
    {f : F[X]} {β : Fin d → K} (coeff_ne_zero_of_val_lem : f ≠ 0) (hIs : IsProdEqPred16 f β) (hinj : Function.Injective β)
    (mvpoly_poly_coeff_eq_lem_106 : f.map (algebraMap F K) = ∏ i, (X - C (β i)))
    (htop : IntermediateField.adjoin F (Set.range β) = ⊤) (w : FinitePlace F)
    (hw : w ∉ {w : FinitePlace F | ¬ ArtinGaloisNs3078 f w}) :
    Algebra.IsUnramifiedIn (𝓞 K) w.maximalIdeal.asIdeal := by
  have h_step_hyp_20044 : ArtinGaloisNs3078 f w := not_not.mp hw
  obtain ⟨a, b, ha, hab⟩ := (good F K d f β coeff_ne_zero_of_val_lem hIs hinj).2 w h_step_hyp_20044
  have ha' : algebraMap F K a ≠ 0 := (_root_.map_ne_zero _).2 ha
  let γ : Fin d → K := fun i => (β i - algebraMap F K b) / algebraMap F K a
  have hβ : ∀ i, β i = algebraMap F K a * γ i + algebraMap F K b := by
    intro i
    simp only [γ]
    rw [mul_div_cancel₀ _ ha', sub_add_cancel]
  apply core_arithmetic_eq_lem_11162 F K d γ w
  · rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [hβ i]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin F _ ⟨i, rfl⟩)) (IntermediateField.algebraMap_mem _ _)
  · intro σ i
    obtain ⟨j, hj⟩ := combinatoricsGraphDef_24 mvpoly_poly_coeff_eq_lem_106 σ i
    exact ⟨j, by simp only [γ, map_div₀, map_sub, AlgEquiv.commutes, hj]⟩
  · intro v core_arithmetic_eq_lem_15176 i
    refine ⟨(hab v core_arithmetic_eq_lem_15176 i).1, fun j hij => ?_⟩
    have := (hab v core_arithmetic_eq_lem_15176 i).2 j hij
    rwa [show γ i - γ j = (β i - β j) / algebraMap F K a by simp only [γ]; ring]

end

theorem artin_galois_prop_of_galois_discr_lem (sums : FinPlaceInjStruct4) (core_arithmetic_eq_lem_20108 : FinPlaceGaloisIdealStruct2) (good : InjAbsStruct2)
    (core_arithmetic_eq_lem_11162 : FinPlaceGaloisIdealStruct) {d r : ℕ} {ε B' : ℝ} (hε : 0 < ε)
    (hB' : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ r * d ^ d →
      ∀ y : Fin d → L, Function.Injective y →
        diffHeight y ≤ (1 + ε) * (primeSum (IsFinPlaceAbsExistsPred y) + Real.log |(NumberField.discr L : ℝ)|) + B')
    [NumberField F] [NumberField K] [IsGalois F K] (hF : finrank ℚ F ≤ r) (f : F[X])
    (β : Fin d → K) (hinj : Function.Injective β)
    (mvpoly_poly_coeff_eq_lem_106 : f.map (algebraMap F K) = ∏ i, (X - C (β i)))
    (htop : IntermediateField.adjoin F (Set.range β) = ⊤) :
    diffHeight β / finrank F K ≤ (1 + ε) * (primeSum {w : FinitePlace F | ¬ ArtinGaloisNs3078 f w} +
      Real.log |(NumberField.discr F : ℝ)|) + ((1 + ε) * r * Real.log ((d : ℝ) ^ d) + |B'|) := by
  have : FiniteDimensional F K := Module.Finite.of_restrictScalars_finite ℚ F K
  have h_step_hyp_18768 : f.Monic := by
    rw [← monic_map_iff (f := algebraMap F K), mvpoly_poly_coeff_eq_lem_106]
    exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have coeff_ne_zero_of_val_lem : f ≠ 0 := h_step_hyp_18768.ne_zero
  have hIs : IsProdEqPred16 f β := by
    unfold IsProdEqPred16
    rw [h_step_hyp_18768.leadingCoeff, map_one, C_1, one_mul, mvpoly_poly_coeff_eq_lem_106]
  obtain ⟨hfin, -⟩ := good F K d f β coeff_ne_zero_of_val_lem hIs hinj
  have IsPolyCoeffNatDegLePred6 := finrank_le_lem mvpoly_poly_coeff_eq_lem_106 htop
  have h_finrank_hyp_4 : finrank ℚ K = finrank ℚ F * finrank F K := (Module.finrank_mul_finrank ℚ F K).symm
  have h1 := hB' K (by rw [h_finrank_hyp_4]; exact Nat.mul_le_mul hF IsPolyCoeffNatDegLePred6) β hinj
  have h2 : primeSum (IsFinPlaceAbsExistsPred β) ≤ primeSum (InjSurjStruct K {w : FinitePlace F | ¬ ArtinGaloisNs3078 f w}) :=
    (sums.1 K _ _).2 ((sums.2.2.1 F K).2.1 _ hfin) (fin_place_abs_subset_of_inj_lem sums good coeff_ne_zero_of_val_lem hIs hinj)
  have h3 := core_arithmetic_eq_lem_20108 F K _ hfin (fun w hw => discr_log_prime_le_lem good core_arithmetic_eq_lem_11162 coeff_ne_zero_of_val_lem hIs hinj mvpoly_poly_coeff_eq_lem_106 htop w hw)
  have hn1 : 1 ≤ finrank F K := Module.finrank_pos
  have hn' : (1 : ℝ) ≤ finrank F K := by exact_mod_cast hn1
  have h_card_le_hyp_258 : 0 ≤ Real.log (finrank F K) := Real.log_nonneg hn'
  have h_log_hyp_370 : Real.log (finrank F K) ≤ Real.log ((d : ℝ) ^ d) :=
    Real.log_le_log (by linarith) (by exact_mod_cast IsPolyCoeffNatDegLePred6)
  have h_step_hyp_39358 : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hF
  have hq : (finrank ℚ K : ℝ) = finrank ℚ F * finrank F K := by rw [h_finrank_hyp_4]; push_cast; ring
  rw [hq] at h3
  rw [div_le_iff₀ (by linarith)]
  have e1 : (finrank ℚ F : ℝ) * Real.log (finrank F K) ≤ r * Real.log ((d : ℝ) ^ d) :=
    mul_le_mul h_step_hyp_39358 h_log_hyp_370 h_card_le_hyp_258 (by positivity)
  have e2 := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ (1 + ε) * finrank F K)
  have matrix_linear_eq_lem_9940 : |B'| ≤ |B'| * finrank F K := le_mul_of_one_le_right (abs_nonneg _) hn'
  have matrix_linear_eq_lem_662 := le_abs_self B'
  have matrix_linear_eq_lem_8308 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 + ε)
  have core_arithmetic_eq_lem_18972 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 1 + ε)
  linarith

end ArtinGaloisNs1322

theorem ArtinGaloisNs1322 : IsArtinGaloisEqPred56 := by
  intro schemes_curves_eq_lem_3492 h_eq_hyp_3384 h_step_hyp_49114 h_step_hyp_58940 h_step_hyp_28364 h_step_hyp_15272 d r ε hε
  obtain ⟨B', hB'⟩ := h_step_hyp_15272 d (r * d ^ d) ε hε
  refine ⟨(1 + ε) * r * Real.log ((d : ℝ) ^ d) + |B'|, ?_⟩
  intro F E _ _ _ _ _ hF f α hinj hf
  classical
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ i, (X - C (α i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hne' : f ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hf
    exact mvpoly_poly_tot_deg_le_lem_206.ne_zero hf.symm
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : f.rootSet E = Set.range α := by
    ext x
    rw [mem_rootSet_of_ne hne', aeval_def, eval₂_eq_eval_map, hf, eval_prod,
      Finset.prod_eq_zero_iff]
    simp [sub_eq_zero, eq_comm]
  set K : IntermediateField F E := IntermediateField.adjoin F (f.rootSet E) with hK
  have hmem : ∀ i, α i ∈ K := fun i => IntermediateField.subset_adjoin F _ (witt_subspace_prop_of_mvpoly_poly_lem_138 ▸ ⟨i, rfl⟩)
  let β : Fin d → K := fun i => ⟨α i, hmem i⟩
  have h_inj_hyp_278 : Function.Injective β := fun i j h => hinj (congrArg Subtype.val h)
  have : NumberField K := NumberField.of_intermediateField K
  have : IsSplittingField F K f := IntermediateField.adjoin_rootSet_isSplittingField
    (by rw [hf]; exact Splits.prod fun i _ => Splits.X_sub_C _)
  have h_step_hyp_34780 : f.map (algebraMap F K) = ∏ i, (X - C (β i)) := by
    apply map_injective (algebraMap K E) (algebraMap K E).injective
    rw [map_map, ← IsScalarTower.algebraMap_eq, hf, Polynomial.map_prod]
    simp [β]
  have : IsGalois F K := IsGalois.of_separable_splitting_field (p := f)
    ((separable_map (algebraMap F K)).1 (by rw [h_step_hyp_34780]; exact separable_prod_X_sub_C_iff.2 h_inj_hyp_278))
  have htop : IntermediateField.adjoin F (Set.range β) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    change IntermediateField.adjoin F (Set.range α) = K
    rw [← witt_subspace_prop_of_mvpoly_poly_lem_138]
  have h_eq_hyp_1326 := ArtinGaloisNs1322.artin_galois_prop_of_galois_discr_lem h_eq_hyp_3384 h_step_hyp_49114 h_step_hyp_58940 h_step_hyp_28364 hε hB' hF f β h_inj_hyp_278 h_step_hyp_34780 htop
  have hh : diffHeight α = finrank K E * diffHeight β := by
    unfold diffHeight
    rw [← schemes_curves_eq_lem_3492 K E (Fin d × Fin d)]
    congr 1
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  have hm : (0 : ℝ) < finrank K E := by exact_mod_cast Module.finrank_pos
  rw [hh, ← Module.finrank_mul_finrank F K E, Nat.cast_mul, mul_comm (finrank F K : ℝ),
    mul_div_mul_left _ _ hm.ne']
  exact h_eq_hyp_1326

end Arithmetic2.MilnorWood.MatrixLinearNs110

import Proofs.Galois.GaloisIntermediateFieldNumberField19

noncomputable section

namespace aux_sym_5167.aux_sym_7962.aux_sym_279

open NumberField Height Module Polynomial

namespace AuxNs3022

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem aux_iff_lem_739 {d : ℕ} {f : F[X]} {β : Fin d → K}
    (h : f.map (algebraMap F K) = ∏ i, (X - C (β i))) (x : K) : aeval x f = 0 ↔ ∃ j, x = β j := by
  rw [aeval_def, eval₂_eq_eval_map, h, eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

theorem aux_decl_290 {d : ℕ} {f : F[X]} {β : Fin d → K}
    (h : f.map (algebraMap F K) = ∏ i, (X - C (β i))) (σ : K ≃ₐ[F] K) (i : Fin d) :
    ∃ j, σ (β i) = β j := by
  rw [← aux_iff_lem_739 h, aeval_algHom_apply, (aux_iff_lem_739 h _).2 ⟨i, rfl⟩, map_zero]

theorem finrank_le_lem [FiniteDimensional F K] [IsGalois F K] {d : ℕ} {f : F[X]} {β : Fin d → K}
    (h : f.map (algebraMap F K) = ∏ i, (X - C (β i)))
    (htop : IntermediateField.adjoin F (Set.range β) = ⊤) : finrank F K ≤ d ^ d := by
  classical
  rw [← IsGalois.card_aut_eq_finrank]
  let φ : (K ≃ₐ[F] K) → (Fin d → Fin d) := fun σ i => (aux_decl_290 h σ i).choose
  have hφ : ∀ σ i, σ (β i) = β (φ σ i) := fun σ i => (aux_decl_290 h σ i).choose_spec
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

theorem place_subset_of_poly_lem (aux_sym_10018 : numberFieldPlaceAlgHomDef_4) (good : numberFieldPolyAlgHomDef_5) {d : ℕ} {f : F[X]} {β : Fin d → K}
    (aux_sym_8036 : f ≠ 0) (hIs : polyProdDef_14 f β) (hinj : Function.Injective β) :
    placeDef_6 β ⊆ aux_sym_325 K {w : FinitePlace F | ¬ AuxNs6688 f w} := by
  intro v aux_sym_6589
  obtain ⟨i, j, a, b, hij, hlt⟩ := aux_sym_6589
  by_contra h_step_36671
  have hvu : v ∈ aux_sym_325 K (Set.univ : Set (FinitePlace F)) := by
    rw [(aux_sym_10018.2.2.1 F K).1]; trivial
  obtain ⟨w, -, hw⟩ := hvu
  have h_step_17737 : AuxNs6688 f w := by
    by_contra hg
    exact h_step_36671 ⟨w, hg, hw⟩
  obtain ⟨c, e, hc, hce⟩ := (good F K d f β aux_sym_8036 hIs hinj).2 w h_step_17737
  have hv' : v ∈ aux_sym_325 K {w} := ⟨w, rfl, hw⟩
  have hc' : algebraMap F K c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have key : ∀ k l, k ≠ l → v (β k - β l) = v (algebraMap F K c) := by
    intro k l aux_sym_8910
    have h1 := (hce v hv' k).2 l aux_sym_8910
    rw [← div_mul_cancel₀ (β k - β l) hc', map_mul, h1, one_mul]
  by_cases hab : a = b
  · subst hab
    simp only [sub_self, map_zero] at hlt
    exact absurd hlt (not_lt.2 (apply_nonneg v _))
  · rw [key i j hij, key a b hab] at hlt
    exact lt_irrefl _ hlt

theorem aux_sym_6812 (good : numberFieldPolyAlgHomDef_5) (aux_sym_4975 : galoisIntermediateFieldNumberFieldDef_6) [IsGalois F K] {d : ℕ}
    {f : F[X]} {β : Fin d → K} (aux_sym_8036 : f ≠ 0) (hIs : polyProdDef_14 f β) (hinj : Function.Injective β)
    (aux_sym_5060 : f.map (algebraMap F K) = ∏ i, (X - C (β i)))
    (htop : IntermediateField.adjoin F (Set.range β) = ⊤) (w : FinitePlace F)
    (hw : w ∉ {w : FinitePlace F | ¬ AuxNs6688 f w}) :
    Algebra.IsUnramifiedIn (𝓞 K) w.maximalIdeal.asIdeal := by
  have h_step_17737 : AuxNs6688 f w := not_not.mp hw
  obtain ⟨a, b, ha, hab⟩ := (good F K d f β aux_sym_8036 hIs hinj).2 w h_step_17737
  have ha' : algebraMap F K a ≠ 0 := (_root_.map_ne_zero _).2 ha
  let γ : Fin d → K := fun i => (β i - algebraMap F K b) / algebraMap F K a
  have hβ : ∀ i, β i = algebraMap F K a * γ i + algebraMap F K b := by
    intro i
    simp only [γ]
    rw [mul_div_cancel₀ _ ha', sub_add_cancel]
  apply aux_sym_4975 F K d γ w
  · rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [hβ i]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin F _ ⟨i, rfl⟩)) (IntermediateField.algebraMap_mem _ _)
  · intro σ i
    obtain ⟨j, hj⟩ := aux_decl_290 aux_sym_5060 σ i
    exact ⟨j, by simp only [γ, map_div₀, map_sub, AlgEquiv.commutes, hj]⟩
  · intro v aux_sym_6589 i
    refine ⟨(hab v aux_sym_6589 i).1, fun j hij => ?_⟩
    have := (hab v aux_sym_6589 i).2 j hij
    rwa [show γ i - γ j = (β i - β j) / algebraMap F K a by simp only [γ]; ring]

end

theorem number_field_place_le_of_galois_lem (aux_sym_10018 : numberFieldPlaceAlgHomDef_4) (aux_sym_8652 : galoisNumberFieldPlaceDef_4) (good : numberFieldPolyAlgHomDef_5)
    (aux_sym_4975 : galoisIntermediateFieldNumberFieldDef_6) {d r : ℕ} {ε B' : ℝ} (hε : 0 < ε)
    (hB' : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ r * d ^ d →
      ∀ y : Fin d → L, Function.Injective y →
        diffHeight_2 y ≤ (1 + ε) * (primeSum_2 (placeDef_6 y) + Real.log |(NumberField.discr L : ℝ)|) + B')
    [NumberField F] [NumberField K] [IsGalois F K] (hF : finrank ℚ F ≤ r) (f : F[X])
    (β : Fin d → K) (hinj : Function.Injective β)
    (aux_sym_5060 : f.map (algebraMap F K) = ∏ i, (X - C (β i)))
    (htop : IntermediateField.adjoin F (Set.range β) = ⊤) :
    diffHeight_2 β / finrank F K ≤ (1 + ε) * (primeSum_2 {w : FinitePlace F | ¬ AuxNs6688 f w} +
      Real.log |(NumberField.discr F : ℝ)|) + ((1 + ε) * r * Real.log ((d : ℝ) ^ d) + |B'|) := by
  have : FiniteDimensional F K := Module.Finite.of_restrictScalars_finite ℚ F K
  have h_step_16576 : f.Monic := by
    rw [← monic_map_iff (f := algebraMap F K), aux_sym_5060]
    exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have aux_sym_8036 : f ≠ 0 := h_step_16576.ne_zero
  have hIs : polyProdDef_14 f β := by
    unfold polyProdDef_14
    rw [h_step_16576.leadingCoeff, map_one, C_1, one_mul, aux_sym_5060]
  obtain ⟨hfin, -⟩ := good F K d f β aux_sym_8036 hIs hinj
  have aux_sym_8921 := finrank_le_lem aux_sym_5060 htop
  have h_step_7012 : finrank ℚ K = finrank ℚ F * finrank F K := (Module.finrank_mul_finrank ℚ F K).symm
  have h1 := hB' K (by rw [h_step_7012]; exact Nat.mul_le_mul hF aux_sym_8921) β hinj
  have h2 : primeSum_2 (placeDef_6 β) ≤ primeSum_2 (aux_sym_325 K {w : FinitePlace F | ¬ AuxNs6688 f w}) :=
    (aux_sym_10018.1 K _ _).2 ((aux_sym_10018.2.2.1 F K).2.1 _ hfin) (place_subset_of_poly_lem aux_sym_10018 good aux_sym_8036 hIs hinj)
  have h3 := aux_sym_8652 F K _ hfin (fun w hw => aux_sym_6812 good aux_sym_4975 aux_sym_8036 hIs hinj aux_sym_5060 htop w hw)
  have hn1 : 1 ≤ finrank F K := Module.finrank_pos
  have hn' : (1 : ℝ) ≤ finrank F K := by exact_mod_cast hn1
  have h_step_31351 : 0 ≤ Real.log (finrank F K) := Real.log_nonneg hn'
  have h_step_39531 : Real.log (finrank F K) ≤ Real.log ((d : ℝ) ^ d) :=
    Real.log_le_log (by linarith) (by exact_mod_cast aux_sym_8921)
  have h_step_34781 : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hF
  have hq : (finrank ℚ K : ℝ) = finrank ℚ F * finrank F K := by rw [h_step_7012]; push_cast; ring
  rw [hq] at h3
  rw [div_le_iff₀ (by linarith)]
  have e1 : (finrank ℚ F : ℝ) * Real.log (finrank F K) ≤ r * Real.log ((d : ℝ) ^ d) :=
    mul_le_mul h_step_34781 h_step_39531 h_step_31351 (by positivity)
  have e2 := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ (1 + ε) * finrank F K)
  have aux_sym_7858 : |B'| ≤ |B'| * finrank F K := le_mul_of_one_le_right (abs_nonneg _) hn'
  have aux_sym_755 := le_abs_self B'
  have aux_sym_6595 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 + ε)
  have aux_sym_8197 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 1 + ε)
  linarith

end AuxNs3022

theorem AuxNs3022 : auxDef_622 := by
  intro aux_sym_9549 h_step_19167 h_step_43446 h_step_52168 h_step_25068 h_step_13494 d r ε hε
  obtain ⟨B', hB'⟩ := h_step_13494 d (r * d ^ d) ε hε
  refine ⟨(1 + ε) * r * Real.log ((d : ℝ) ^ d) + |B'|, ?_⟩
  intro F E _ _ _ _ _ hF f α hinj hf
  classical
  have aux_sym_8200 : (∏ i, (X - C (α i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hne' : f ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hf
    exact aux_sym_8200.ne_zero hf.symm
  have aux_sym_5102 : f.rootSet E = Set.range α := by
    ext x
    rw [mem_rootSet_of_ne hne', aeval_def, eval₂_eq_eval_map, hf, eval_prod,
      Finset.prod_eq_zero_iff]
    simp [sub_eq_zero, eq_comm]
  set K : IntermediateField F E := IntermediateField.adjoin F (f.rootSet E) with hK
  have hmem : ∀ i, α i ∈ K := fun i => IntermediateField.subset_adjoin F _ (aux_sym_5102 ▸ ⟨i, rfl⟩)
  let β : Fin d → K := fun i => ⟨α i, hmem i⟩
  have h_step_43981 : Function.Injective β := fun i j h => hinj (congrArg Subtype.val h)
  have : NumberField K := NumberField.of_intermediateField K
  have : IsSplittingField F K f := IntermediateField.adjoin_rootSet_isSplittingField
    (by rw [hf]; exact Splits.prod fun i _ => Splits.X_sub_C _)
  have h_step_30650 : f.map (algebraMap F K) = ∏ i, (X - C (β i)) := by
    apply map_injective (algebraMap K E) (algebraMap K E).injective
    rw [map_map, ← IsScalarTower.algebraMap_eq, hf, Polynomial.map_prod]
    simp [β]
  have : IsGalois F K := IsGalois.of_separable_splitting_field (p := f)
    ((separable_map (algebraMap F K)).1 (by rw [h_step_30650]; exact separable_prod_X_sub_C_iff.2 h_step_43981))
  have htop : IntermediateField.adjoin F (Set.range β) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    change IntermediateField.adjoin F (Set.range α) = K
    rw [← aux_sym_5102]
  have h_step_7688 := AuxNs3022.number_field_place_le_of_galois_lem h_step_19167 h_step_43446 h_step_52168 h_step_25068 hε hB' hF f β h_step_43981 h_step_30650 htop
  have hh : diffHeight_2 α = finrank K E * diffHeight_2 β := by
    unfold diffHeight_2
    rw [← aux_sym_9549 K E (Fin d × Fin d)]
    congr 1
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  have hm : (0 : ℝ) < finrank K E := by exact_mod_cast Module.finrank_pos
  rw [hh, ← Module.finrank_mul_finrank F K E, Nat.cast_mul, mul_comm (finrank F K : ℝ),
    mul_div_mul_left _ _ hm.ne']
  exact h_step_7688

end aux_sym_5167.aux_sym_7962.aux_sym_279

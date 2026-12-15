import Proofs.SchemesCurves.SchemesCurvesNs640SchemesCurvesIdeal

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Arithmetic2.Hyperbolic.SchemesCurvesNs640

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}}

theorem schemes_curves_prop_of_ideal_lem_26 {π : X' ⟶ X} {J : X.IdealSheafData}
    (hπ : SchemesCurvesNs936.SchemesCurvesNs742 π J) {A A' : Subalgebra k K} (h_le_hyp_2876 : A ≤ A')
    {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (matrix_eq_zero_lem_168 : idealIdealDef_8 J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u)) (ha : am l ≠ 0)
    {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_le_hyp_2876).toRingHom) ≫ ι)
    {W : X'.Opens} (h_analytic_hyp_30 : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤))
    (hC : IsSchemesCurvesPropPred10 π ι am l W hW) : IsIso (ι' ∣_ W) := by
  obtain ⟨ρ₀, h_le_hyp_2296⟩ := schemes_curves_prop_of_ideal_lem_288 hπ h_le_hyp_2876 matrix_eq_zero_lem_168 u hu l hua hgen ha hι' h_analytic_hyp_30 hW hC
  have hρ : (h_analytic_hyp_30.isoSpec.hom ≫ ρ₀) ≫ ι' = W.ι := by
    rw [Category.assoc, h_le_hyp_2296, IsAffineOpen.isoSpec_hom_fromSpec]
  have hrange : Set.range (h_analytic_hyp_30.isoSpec.hom ≫ ρ₀) ⊆ Set.range (ι' ⁻¹ᵁ W).ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    change ι' ((h_analytic_hyp_30.isoSpec.hom ≫ ρ₀) w) ∈ W
    rw [← Scheme.Hom.comp_apply, hρ]
    exact w.2
  have hs := IsOpenImmersion.lift_fac (ι' ⁻¹ᵁ W).ι _ hrange
  have h1 : IsOpenImmersion.lift (ι' ⁻¹ᵁ W).ι _ hrange ≫ (ι' ∣_ W) = 𝟙 _ := by
    rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, reassoc_of% hs, Category.id_comp,
      ← Category.assoc, hρ]
  have hA : ((ι' ∣_ W) ≫ h_analytic_hyp_30.isoSpec.hom ≫ ρ₀) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_le_hyp_2876).toRingHom) =
      (ι' ⁻¹ᵁ W).ι ≫ Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_le_hyp_2876).toRingHom) := by
    rw [← cancel_mono ι, Category.assoc, Category.assoc, ← hι', Category.assoc,
      reassoc_of% hρ, morphismRestrict_ι_assoc, Category.assoc, hι']
  have hR := congrArg (fun g => (schemeSchemeDef_60 g).hom) hA
  simp only [schemes_curves_eq_of_scheme_lem_94, CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hR
  have coeff_ne_zero_of_val_lem : Subalgebra.inclusion h_le_hyp_2876 (am l) ≠ 0 := fun h => ha (Subtype.ext
    (by simpa using congrArg Subtype.val h))
  have heq := artin_galois_eq_lem_10012 h_le_hyp_2876 u hu (am l) (fun m => (hua m).symm ▸ (am m).2) hgen
    hR.symm (schemes_curves_mem_lem_96 (ι' ⁻¹ᵁ W) coeff_ne_zero_of_val_lem)
  have h2 : (ι' ∣_ W) ≫ IsOpenImmersion.lift (ι' ⁻¹ᵁ W).ι _ hrange = 𝟙 _ := by
    rw [← cancel_mono (ι' ⁻¹ᵁ W).ι, Category.assoc, hs, Category.id_comp]
    exact schemes_curves_eq_of_scheme_lem_956 (CommRingCat.hom_ext heq.symm)
  exact ⟨⟨_, h2, h1⟩⟩

theorem schemes_curves_prop_of_ideal_lem_400 {π : X' ⟶ X} {J : X.IdealSheafData}
    (hπ : SchemesCurvesNs936.SchemesCurvesNs742 π J) {A A' : Subalgebra k K} (h_le_hyp_2876 : A ≤ A')
    {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (matrix_eq_zero_lem_168 : idealIdealDef_8 J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (ha : am l ≠ 0) {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_le_hyp_2876).toRingHom) ≫ ι)
    (q : Spec (CommRingCat.of A')) :
    ∃ (W : X'.Opens) (_ : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)),
      IsSchemesCurvesPropPred10 π ι am l W hW ∧ ι' q ∈ W := by
  have hx : ι' q ∈ π ⁻¹ᵁ (ι ''ᵁ ⊤) := by
    change π (ι' q) ∈ ι ''ᵁ ⊤
    rw [← Scheme.Hom.comp_apply, hι', Scheme.Hom.comp_apply]
    exact ⟨_, trivial, rfl⟩
  obtain ⟨W₀, f, h_step_hyp_17334, h_step_hyp_49882, hf, coreArithmeticDef_2274⟩ := ideal_exists_of_scheme_lem hπ.1 hx
  have h_mem_hyp_2074 : Ideal.span {f} =
      Ideal.span (Set.range fun m => (mvpolyPolyDef_1234 π ι W₀.1 h_step_hyp_49882).hom (am m)) := by
    rw [← coreArithmeticDef_2274, schemes_curves_eq_of_ideal_lem_2 J π ι W₀ h_step_hyp_49882, matrix_eq_zero_lem_168, Ideal.map_span, ← Set.range_comp]
    rfl
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v, (mvpolyPolyDef_1234 π ι W₀.1 h_step_hyp_49882).hom (am l) = v * f := by
    have hmem : (mvpolyPolyDef_1234 π ι W₀.1 h_step_hyp_49882).hom (am l) ∈ Ideal.span {f} :=
      h_mem_hyp_2074 ▸ Ideal.subset_span ⟨l, rfl⟩
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    exact ⟨c, hc.symm⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin n → Γ(X', W₀.1),
      ∑ m, r m * (mvpolyPolyDef_1234 π ι W₀.1 h_step_hyp_49882).hom (am m) = f := by
    have hmem : f ∈ Ideal.span (Set.range fun m => (mvpolyPolyDef_1234 π ι W₀.1 h_step_hyp_49882).hom (am m)) :=
      h_mem_hyp_2074 ▸ Ideal.mem_span_singleton_self f
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem
    exact ⟨c, hc⟩
  have hq : q ∈ ι' ⁻¹ᵁ W₀.1 := h_step_hyp_17334
  have happ := scheme_le_lem_2 π ι (Subalgebra.inclusion h_le_hyp_2876).toRingHom ι' hι' W₀.1 h_step_hyp_49882
  have hβ : ∀ a : A, ι'.app W₀.1 ((mvpolyPolyDef_1234 π ι W₀.1 h_step_hyp_49882).hom a) =
      (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of A')).inv (Subalgebra.inclusion h_le_hyp_2876 a)) := fun a => by
    have h := congrArg (fun g => g.hom a) happ
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h
    exact h
  have : Nonempty (ι' ⁻¹ᵁ W₀.1) := ⟨⟨q, hq⟩⟩
  have hinj : Function.Injective fun y : A' =>
      (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of A')).inv y) := by
    have h1 := map_injective_of_isIntegral (X := Spec (CommRingCat.of A'))
      (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤))
    have h2 : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of A')).inv.hom :=
      ((Scheme.ΓSpecIso (CommRingCat.of A')).commRingCatIsoToRingEquiv.symm).injective
    exact h1.comp h2
  have hsplit : ∀ m, ι'.app W₀.1 ((mvpolyPolyDef_1234 π ι W₀.1 h_step_hyp_49882).hom (am m)) =
      (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of A')).inv ⟨u m, hu m⟩) *
      ι'.app W₀.1 ((mvpolyPolyDef_1234 π ι W₀.1 h_step_hyp_49882).hom (am l)) := by
    intro m
    rw [hβ, hβ, ← map_mul, ← map_mul]
    congr 2
    exact Subtype.ext (by simp [hua])
  have coeff_ne_zero_of_val_lem : ι'.app W₀.1 ((mvpolyPolyDef_1234 π ι W₀.1 h_step_hyp_49882).hom (am l)) ≠ 0 := by
    rw [hβ]
    intro h0
    refine ha (Subtype.ext ?_)
    have h3 : Subalgebra.inclusion h_le_hyp_2876 (am l) = 0 := by
      apply hinj
      dsimp only
      rw [h0, map_zero, map_zero]
    simpa using congrArg Subtype.val h3
  have key : ι'.app W₀.1 ((mvpolyPolyDef_1234 π ι W₀.1 h_step_hyp_49882).hom (am l)) =
      (ι'.app W₀.1 v * ∑ m, ι'.app W₀.1 (r m) *
        (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
          ((Scheme.ΓSpecIso (CommRingCat.of A')).inv ⟨u m, hu m⟩)) *
      ι'.app W₀.1 ((mvpolyPolyDef_1234 π ι W₀.1 h_step_hyp_49882).hom (am l)) := by
    conv_lhs => rw [core_arithmetic_eq_lem_15176, map_mul, ← hr, map_sum]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, hsplit, mul_assoc]
  have hunit : IsUnit (ι'.app W₀.1 v) :=
    IsUnit.of_mul_eq_one _ (mul_right_cancel₀ coeff_ne_zero_of_val_lem (key.symm.trans (one_mul _).symm))
  refine ⟨X'.basicOpen v, W₀.2.basicOpen v, (X'.basicOpen_le v).trans h_step_hyp_49882,
    schemes_curves_prop_of_ideal_lem_268 matrix_eq_zero_lem_168 W₀ h_step_hyp_49882 f hf coreArithmeticDef_2274 l v core_arithmetic_eq_lem_15176, ?_⟩
  have hmem : q ∈ ι' ⁻¹ᵁ X'.basicOpen v := by
    rw [Scheme.preimage_basicOpen, Scheme.basicOpen_of_isUnit _ hunit]
    exact hq
  exact hmem

theorem schemes_curves_prop_of_ideal_lem_264 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : SchemesCurvesNs936.SchemesCurvesNs742 π J)
    {A A' : Subalgebra k K} (h_le_hyp_2876 : A ≤ A') {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (matrix_eq_zero_lem_168 : idealIdealDef_8 J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u)) (ha : am l ≠ 0)
    {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_le_hyp_2876).toRingHom) ≫ ι) :
    IsOpenImmersion ι' := by
  refine IsZariskiLocalAtTarget.of_range_subset_iSup (P := @IsOpenImmersion)
    (fun W : {W : X'.Opens // IsAffineOpen W ∧
      ∃ hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤), IsSchemesCurvesPropPred10 π ι am l W hW} => W.1) ?_ ?_
  · rintro _ ⟨q, rfl⟩
    obtain ⟨W, h_analytic_hyp_30, hW, hC, hq⟩ :=
      schemes_curves_prop_of_ideal_lem_400 hπ h_le_hyp_2876 matrix_eq_zero_lem_168 u hu l hua ha hι' q
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W, h_analytic_hyp_30, hW, hC⟩, hq⟩
  · rintro ⟨W, h_analytic_hyp_30, hW, hC⟩
    have := schemes_curves_prop_of_ideal_lem_26 hπ h_le_hyp_2876 matrix_eq_zero_lem_168 u hu l hua hgen ha hι' h_analytic_hyp_30 hW hC
    infer_instance

end Arithmetic2.Hyperbolic.SchemesCurvesNs640

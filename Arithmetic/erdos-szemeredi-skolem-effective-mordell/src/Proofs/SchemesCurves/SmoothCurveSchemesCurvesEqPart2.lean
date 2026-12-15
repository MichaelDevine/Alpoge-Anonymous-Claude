import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace SchemesCurvesNs670

open CategoryTheory AlgebraicGeometry

attribute [local instance] CoreArithmeticNs3992.val_fld_5124 CoreArithmeticNs3992.val_fld_4572

theorem schemes_curves_eq_lem_2768 {R K : Type} [CommRing R] [Field K] [Algebra R K] {φ : K} (G : CoreArithmeticNs3992 R φ) :
    G.a.opensRange ⊔ G.b.opensRange = ⊤ := by
  ext x
  have hx : x ∈ Set.range G.a ∪ Set.range G.b := G.cover ▸ Set.mem_univ x
  simpa using hx

theorem matrix_linear_prop_lem_10 {R K : Type} [CommRing R] [Field K] [Algebra R K] {φ : K} (G : CoreArithmeticNs3992 R φ)
    (ha : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap R (convex_measure_eq_lem_122 R φ)))
    (hb : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap R (convex_measure_eq_lem_122 R φ⁻¹))) :
    SmoothOfRelativeDimension 1 G.t := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension 1)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension 1)
    (fun i : Bool => cond i G.a.opensRange G.b.opensRange) ?_ ?_
  · rw [iSup_bool_eq]
    exact schemes_curves_eq_lem_2768 G
  · intro i
    cases i
    · dsimp only [cond]
      rw [← IsOpenImmersion.isoOfRangeEq_inv_fac G.b (Scheme.Opens.ι _) (by simp),
        Category.assoc]
      refine IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension 1) ?_ _
      rw [G.prop_fld_1838]
      exact (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr hb
    · dsimp only [cond]
      rw [← IsOpenImmersion.isoOfRangeEq_inv_fac G.a (Scheme.Opens.ι _) (by simp),
        Category.assoc]
      refine IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension 1) ?_ _
      rw [G.abs_le_lem_908]
      exact (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr ha

theorem field {F K : Type} [Field F] [Field K] [Algebra F K] {φ : K} (G : CoreArithmeticNs3992 F φ)
    [IsIntegral G.X] (hA : ArtinGaloisStruct650 (convex_measure_eq_lem_122 F φ)) :
    ∃ e : G.X.functionField ≃+* K, ∀ c, e (constants_2 G.t c) = algebraMap F K c := by
  have := hA.fraction
  let gp := genericPoint (Spec (.of (convex_measure_eq_lem_122 F φ)))
  have hgp : G.a gp = genericPoint G.X := genericPoint_eq_of_isOpenImmersion G.a
  have mvpoly_poly_submodule_exists_lem_6 : G.a gp ⤳ genericPoint G.X := hgp ▸ specializes_rfl
  have : IsIso (G.X.presheaf.stalkSpecializes mvpoly_poly_submodule_exists_lem_6) :=
    (G.X.presheaf.stalkCongr (.of_eq hgp.symm)).isIso_hom
  let ψ : G.X.functionField ⟶ (Spec (.of (convex_measure_eq_lem_122 F φ))).functionField :=
    G.X.presheaf.stalkSpecializes mvpoly_poly_submodule_exists_lem_6 ≫ G.a.stalkMap gp
  let e1 : G.X.functionField ≃+* (Spec (.of (convex_measure_eq_lem_122 F φ))).functionField :=
    (asIso ψ).commRingCatIsoToRingEquiv
  have : IsDomain (CommRingCat.of (convex_measure_eq_lem_122 F φ)) := inferInstanceAs (IsDomain (convex_measure_eq_lem_122 F φ))
  let _ : Algebra (CommRingCat.of (convex_measure_eq_lem_122 F φ)) (Spec (.of (convex_measure_eq_lem_122 F φ))).functionField :=
    instAlgebraCarrierFunctionFieldSpec (CommRingCat.of (convex_measure_eq_lem_122 F φ))
  have := functionField_isFractionRing_of_affine (CommRingCat.of (convex_measure_eq_lem_122 F φ))
  let _ : Algebra (CommRingCat.of (convex_measure_eq_lem_122 F φ)) K := inferInstanceAs (Algebra (convex_measure_eq_lem_122 F φ) K)
  have : IsFractionRing (CommRingCat.of (convex_measure_eq_lem_122 F φ)) K := hA.fraction
  let e2 := IsLocalization.algEquiv (nonZeroDivisors (CommRingCat.of (convex_measure_eq_lem_122 F φ)))
    (Spec (.of (convex_measure_eq_lem_122 F φ))).functionField K
  have key : (Scheme.ΓSpecIso (.of F)).inv ≫ G.t.appTop ≫
      G.X.presheaf.germ ⊤ (genericPoint G.X) (by simp) ≫ ψ =
      CommRingCat.ofHom (algebraMap F (convex_measure_eq_lem_122 F φ)) ≫
        StructureSheaf.toStalk (convex_measure_eq_lem_122 F φ) gp := by
    simp only [ψ]
    rw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
    change _ ≫ (G.a ≫ G.t).appTop ≫ _ = _
    rw [G.abs_le_lem_908]
    change (Scheme.ΓSpecIso (.of F)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap F (convex_measure_eq_lem_122 F φ)))).appTop ≫
      (Spec (.of (convex_measure_eq_lem_122 F φ))).presheaf.germ ⊤ gp (by simp) = _
    rw [← Scheme.ΓSpecIso_inv_naturality_assoc]
    rfl
  refine ⟨e1.trans e2.toRingEquiv, fun c => ?_⟩
  have h1 : e1 (constants_2 G.t c) = algebraMap (CommRingCat.of (convex_measure_eq_lem_122 F φ))
      (Spec (.of (convex_measure_eq_lem_122 F φ))).functionField (algebraMap F (convex_measure_eq_lem_122 F φ) c) :=
    congrArg (fun f => f.hom c) key
  rw [RingEquiv.trans_apply, h1]
  exact e2.commutes _

end SchemesCurvesNs670

theorem schemes_curves_eq_lem_2906 : IsCoreArithmeticEqPred334 := by
  intro hE h_step_hyp_9082 h_step_hyp_3012 hSR h_eq_hyp_2758 h_mem_hyp_2910 F K _ _ _ _ φ G hK hφ
  have hV : IsArtinGaloisExistsPred16 F K := hK.1
  have h_ne_zero_hyp_34 : φ ≠ 0 := hφ.ne_zero
  have h_eq_hyp_890 : Transcendental F φ⁻¹ := fun h => hφ (by simpa using h.inv)
  have hcov := (h_step_hyp_3012 F K hV φ hφ).1
  have hfin : ∀ ψ ∈ ({φ, φ⁻¹} : Set K), Module.Finite (Algebra.adjoin F {ψ})
      (integralClosure (Algebra.adjoin F {ψ}) K) := by
    rintro ψ (rfl | rfl)
    · exact (hE.closure F K _ hφ ((h_step_hyp_9082 F K hV).1 _ hφ)).1
    · exact (hE.closure F K _ h_eq_hyp_890 ((h_step_hyp_9082 F K hV).1 _ h_eq_hyp_890)).1
  have : AlgebraicGeometry.IsProper G.t := (h_eq_hyp_2758 F K φ G h_ne_zero_hyp_34).1 hfin
  have : AlgebraicGeometry.SmoothOfRelativeDimension 1 G.t :=
    SchemesCurvesNs670.matrix_linear_prop_lem_10 G (hSR F K hV _ hcov.1).2 (hSR F K hV _ hcov.2.1).2
  have : AlgebraicGeometry.GeometricallyIntegral G.t := h_mem_hyp_2910 F K φ G hK hφ
  let C : SmoothCurve F := ⟨G.X, G.t⟩
  have : AlgebraicGeometry.IsIntegral G.X := SmoothCurve.instIsIntegralX C
  obtain ⟨e, he⟩ := SchemesCurvesNs670.field (G := G) hcov.1
  have := G.val_fld_5124; have := G.val_fld_4572
  exact ⟨C, CategoryTheory.Iso.refl _, by simp [C],
    (letI : Algebra F C.field := (constants_2 C.hom).toAlgebra; ⟨{ e with commutes' := he }⟩),
    G.a.opensRange, G.b.opensRange, AlgebraicGeometry.isAffineOpen_opensRange _,
    AlgebraicGeometry.isAffineOpen_opensRange _, SchemesCurvesNs670.schemes_curves_eq_lem_2768 G⟩

end Arithmetic2.SmoothCurve

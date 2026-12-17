import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs4855

open CategoryTheory AlgebraicGeometry

attribute [local instance] AuxNs6868.scheme_fld_17 AuxNs6868.scheme_fld_15

theorem aux_sym_7629 {R K : Type} [CommRing R] [Field K] [Algebra R K] {φ : K} (G : AuxNs6868 R φ) :
    G.a.opensRange ⊔ G.b.opensRange = ⊤ := by
  ext x
  have hx : x ∈ Set.range G.a ∪ Set.range G.b := G.cover ▸ Set.mem_univ x
  simpa using hx

theorem aux_lem_163 {R K : Type} [CommRing R] [Field K] [Algebra R K] {φ : K} (G : AuxNs6868 R φ)
    (ha : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap R (aux_sym_354 R φ)))
    (hb : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap R (aux_sym_354 R φ⁻¹))) :
    SmoothOfRelativeDimension 1 G.t := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension 1)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension 1)
    (fun i : Bool => cond i G.a.opensRange G.b.opensRange) ?_ ?_
  · rw [iSup_bool_eq]
    exact aux_sym_7629 G
  · intro i
    cases i
    · dsimp only [cond]
      rw [← IsOpenImmersion.isoOfRangeEq_inv_fac G.b (Scheme.Opens.ι _) (by simp),
        Category.assoc]
      refine IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension 1) ?_ _
      rw [G.alg_hom_fld_32]
      exact (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr hb
    · dsimp only [cond]
      rw [← IsOpenImmersion.isoOfRangeEq_inv_fac G.a (Scheme.Opens.ι _) (by simp),
        Category.assoc]
      refine IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension 1) ?_ _
      rw [G.aux_sym_4442]
      exact (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr ha

theorem field {F K : Type} [Field F] [Field K] [Algebra F K] {φ : K} (G : AuxNs6868 F φ)
    [IsIntegral G.X] (hA : SubalgebraStruct2 (aux_sym_354 F φ)) :
    ∃ e : G.X.functionField ≃+* K, ∀ c, e (aux_sym_391 G.t c) = algebraMap F K c := by
  have := hA.fraction
  let gp := genericPoint (Spec (.of (aux_sym_354 F φ)))
  have hgp : G.a gp = genericPoint G.X := genericPoint_eq_of_isOpenImmersion G.a
  have aux_sym_2720 : G.a gp ⤳ genericPoint G.X := hgp ▸ specializes_rfl
  have : IsIso (G.X.presheaf.stalkSpecializes aux_sym_2720) :=
    (G.X.presheaf.stalkCongr (.of_eq hgp.symm)).isIso_hom
  let ψ : G.X.functionField ⟶ (Spec (.of (aux_sym_354 F φ))).functionField :=
    G.X.presheaf.stalkSpecializes aux_sym_2720 ≫ G.a.stalkMap gp
  let e1 : G.X.functionField ≃+* (Spec (.of (aux_sym_354 F φ))).functionField :=
    (asIso ψ).commRingCatIsoToRingEquiv
  have : IsDomain (CommRingCat.of (aux_sym_354 F φ)) := inferInstanceAs (IsDomain (aux_sym_354 F φ))
  let _ : Algebra (CommRingCat.of (aux_sym_354 F φ)) (Spec (.of (aux_sym_354 F φ))).functionField :=
    instAlgebraCarrierFunctionFieldSpec (CommRingCat.of (aux_sym_354 F φ))
  have := functionField_isFractionRing_of_affine (CommRingCat.of (aux_sym_354 F φ))
  let _ : Algebra (CommRingCat.of (aux_sym_354 F φ)) K := inferInstanceAs (Algebra (aux_sym_354 F φ) K)
  have : IsFractionRing (CommRingCat.of (aux_sym_354 F φ)) K := hA.fraction
  let e2 := IsLocalization.algEquiv (nonZeroDivisors (CommRingCat.of (aux_sym_354 F φ)))
    (Spec (.of (aux_sym_354 F φ))).functionField K
  have key : (Scheme.ΓSpecIso (.of F)).inv ≫ G.t.appTop ≫
      G.X.presheaf.germ ⊤ (genericPoint G.X) (by simp) ≫ ψ =
      CommRingCat.ofHom (algebraMap F (aux_sym_354 F φ)) ≫
        StructureSheaf.toStalk (aux_sym_354 F φ) gp := by
    simp only [ψ]
    rw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
    change _ ≫ (G.a ≫ G.t).appTop ≫ _ = _
    rw [G.aux_sym_4442]
    change (Scheme.ΓSpecIso (.of F)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap F (aux_sym_354 F φ)))).appTop ≫
      (Spec (.of (aux_sym_354 F φ))).presheaf.germ ⊤ gp (by simp) = _
    rw [← Scheme.ΓSpecIso_inv_naturality_assoc]
    rfl
  refine ⟨e1.trans e2.toRingEquiv, fun c => ?_⟩
  have h1 : e1 (aux_sym_391 G.t c) = algebraMap (CommRingCat.of (aux_sym_354 F φ))
      (Spec (.of (aux_sym_354 F φ))).functionField (algebraMap F (aux_sym_354 F φ) c) :=
    congrArg (fun f => f.hom c) key
  rw [RingEquiv.trans_apply, h1]
  exact e2.commutes _

end AuxNs4855

theorem aux_lem_23789 : auxDef_1683 := by
  intro hE h_step_7988 h_step_2609 hSR h_step_15831 h_step_37741 F K _ _ _ _ φ G hK hφ
  have hV : auxDef_145 F K := hK.1
  have h_step_1004 : φ ≠ 0 := hφ.ne_zero
  have h_step_5317 : Transcendental F φ⁻¹ := fun h => hφ (by simpa using h.inv)
  have hcov := (h_step_2609 F K hV φ hφ).1
  have hfin : ∀ ψ ∈ ({φ, φ⁻¹} : Set K), Module.Finite (Algebra.adjoin F {ψ})
      (integralClosure (Algebra.adjoin F {ψ}) K) := by
    rintro ψ (rfl | rfl)
    · exact (hE.closure F K _ hφ ((h_step_7988 F K hV).1 _ hφ)).1
    · exact (hE.closure F K _ h_step_5317 ((h_step_7988 F K hV).1 _ h_step_5317)).1
  have : AlgebraicGeometry.IsProper G.t := (h_step_15831 F K φ G h_step_1004).1 hfin
  have : AlgebraicGeometry.SmoothOfRelativeDimension 1 G.t :=
    AuxNs4855.aux_lem_163 G (hSR F K hV _ hcov.1).2 (hSR F K hV _ hcov.2.1).2
  have : AlgebraicGeometry.GeometricallyIntegral G.t := h_step_37741 F K φ G hK hφ
  let C : AuxNs2369 F := ⟨G.X, G.t⟩
  have : AlgebraicGeometry.IsIntegral G.X := AuxNs2369.instIsIntegralX C
  obtain ⟨e, he⟩ := AuxNs4855.field (G := G) hcov.1
  have := G.scheme_fld_17; have := G.scheme_fld_15
  exact ⟨C, CategoryTheory.Iso.refl _, by simp [C],
    (letI : Algebra F C.field := (aux_sym_391 C.hom).toAlgebra; ⟨{ e with commutes' := he }⟩),
    G.a.opensRange, G.b.opensRange, AlgebraicGeometry.isAffineOpen_opensRange _,
    AlgebraicGeometry.isAffineOpen_opensRange _, AuxNs4855.aux_sym_7629 G⟩

end aux_sym_5167.AuxNs2369

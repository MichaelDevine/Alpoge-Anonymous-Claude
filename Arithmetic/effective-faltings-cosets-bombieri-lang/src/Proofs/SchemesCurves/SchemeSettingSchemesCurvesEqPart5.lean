module
public import Proofs.ArtinGalois.SchemeSettingAttributeArtinGaloisEq

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry CategoryTheory

attribute [-instance] SchemesCurvesNs610.witt_eq_lem_2

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma schemes_curves_eq_lem_1582 {F : Type} [Field F] [NumberField F] (x : F)
    (S : Subfield (IntermediateField.adjoin ℚ {x}))
    (hS : (⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ :
      IntermediateField.adjoin ℚ {x}) ∈ S) : S = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro ⟨y, hy⟩ -
  induction hy using IntermediateField.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact hS
  | algebraMap c =>
    change algebraMap ℚ (IntermediateField.adjoin ℚ {x}) c ∈ S
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem S c
  | add z w _ _ hz hw => exact S.add_mem hz hw
  | inv z _ hz => exact S.inv_mem hz
  | mul z w _ _ hz hw => exact S.mul_mem hz hw

theorem schemes_curves_eq_lem_3016 : IsArtinGaloisEqPred688 := by
  intro matrix_linear_eq_of_mvpoly_poly_lem_444 F _ _ x
  obtain ⟨e, he⟩ := matrix_linear_eq_of_mvpoly_poly_lem_444 0
  let ξ : IntermediateField.adjoin ℚ {x} :=
    ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  let φ : Γ(mvpolyPolySchemeDef_2, coreArithmeticDef_2152 0) →+* IntermediateField.adjoin ℚ {x} :=
    (Polynomial.aeval ξ).toRingHom.comp e.toRingHom
  have hU : IsAffineOpen (coreArithmeticDef_2152 0) :=
    Proj.isAffineOpen_basicOpen _ _ (mvpoly_poly_mem_lem_104 0) one_pos
  let f : Spec (CommRingCat.of (IntermediateField.adjoin ℚ {x})) ⟶ mvpolyPolySchemeDef_2 :=
    Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec
  let pt := f (IsLocalRing.closedPoint (CommRingCat.of (IntermediateField.adjoin ℚ {x})))
  let ψ : mvpolyPolySchemeDef_2.residueField pt ⟶ _ :=
    mvpolyPolySchemeDef_2.descResidueField (Scheme.stalkClosedPointTo f)
  have matrix_linear_exists_lem_288 : pt ∈ coreArithmeticDef_2152 0 := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]
    exact ⟨_, rfl⟩
  have h1 : mvpolyPolySchemeDef_2.presheaf.germ (coreArithmeticDef_2152 0) pt matrix_linear_exists_lem_288 ≫
      mvpolyPolySchemeDef_2.residue pt ≫ ψ = CommRingCat.ofHom φ := by
    rw [Scheme.residue_descResidueField]
    change mvpolyPolySchemeDef_2.presheaf.germ (coreArithmeticDef_2152 0) pt matrix_linear_exists_lem_288 ≫
      Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) = _
    rw [Scheme.stalkClosedPointTo_comp]
    erw [Scheme.Hom.germ_stalkMap_assoc]
    rw [IsAffineOpen.fromSpec_app_self, Category.assoc]
    erw [TopCat.Presheaf.germ_res_assoc, Scheme.germ_stalkClosedPointTo_Spec]
    rw [Iso.inv_hom_id_assoc]
  have key : ∀ σ, ψ.hom ((mvpolyPolySchemeDef_2.residue pt).hom
      (mvpolyPolySchemeDef_2.presheaf.germ (coreArithmeticDef_2152 0) pt matrix_linear_exists_lem_288 σ)) = φ σ := fun σ =>
    congrArg (fun g => CommRingCat.Hom.hom g σ) h1
  have hgen : φ (e.symm Polynomial.X) = ξ := by
    change Polynomial.aeval ξ (e (e.symm Polynomial.X)) = ξ
    rw [e.apply_symm_apply, Polynomial.aeval_X]
  have hsurj : Function.Surjective ψ.hom := by
    intro y
    have hS := schemes_curves_eq_lem_1582 x ψ.hom.fieldRange
      ⟨_, (key (e.symm Polynomial.X)).trans hgen⟩
    exact (hS ▸ Subfield.mem_top y : y ∈ ψ.hom.fieldRange)
  refine ⟨⟨pt, RingEquiv.ofBijective ψ.hom ⟨ψ.hom.injective, hsurj⟩, fun c => ?_⟩,
    mvpolyPolySchemeDef_2.presheaf.germ (coreArithmeticDef_2152 0) pt matrix_linear_exists_lem_288 (e.symm Polynomial.X), ?_, ?_⟩
  · exact congrArg (fun g : ℚ →+* IntermediateField.adjoin ℚ {x} => g c)
      (Subsingleton.elim (ψ.hom.comp ((mvpolyPolySchemeDef_2.residue pt).hom.comp
        ((mvpolyPolySchemeDef_2.presheaf.germ ⊤ pt trivial).hom.comp schemesCurvesDef_468.const)))
        (algebraMap ℚ _))
  · refine (he pt matrix_linear_exists_lem_288).trans ?_
    change schemesCurvesDef_714 (0 + 1) / schemesCurvesDef_714 0 = schemesCurvesDef_714 1
    simp [schemesCurvesDef_714]
  · exact (key _).trans hgen

end Arithmetic2.V.SchemeSetting

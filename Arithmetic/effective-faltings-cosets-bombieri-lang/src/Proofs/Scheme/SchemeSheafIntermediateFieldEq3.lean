module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly25

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry CategoryTheory

attribute [-instance] AuxNs4306.witt_lem_2

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma eq_of_intermediate_field_number_field_lem_3 {F : Type} [Field F] [NumberField F] (x : F)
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

theorem aux_lem_24692 : auxDef_4281 := by
  intro aux_sym_8159 F _ _ x
  obtain ⟨e, he⟩ := aux_sym_8159 0
  let ξ : IntermediateField.adjoin ℚ {x} :=
    ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  let φ : Γ(aux_sym_3157, auxDef_10157 0) →+* IntermediateField.adjoin ℚ {x} :=
    (Polynomial.aeval ξ).toRingHom.comp e.toRingHom
  have hU : IsAffineOpen (auxDef_10157 0) :=
    Proj.isAffineOpen_basicOpen _ _ (aux_sym_3373 0) one_pos
  let f : Spec (CommRingCat.of (IntermediateField.adjoin ℚ {x})) ⟶ aux_sym_3157 :=
    Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec
  let pt := f (IsLocalRing.closedPoint (CommRingCat.of (IntermediateField.adjoin ℚ {x})))
  let ψ : aux_sym_3157.residueField pt ⟶ _ :=
    aux_sym_3157.descResidueField (Scheme.stalkClosedPointTo f)
  have aux_sym_2202 : pt ∈ auxDef_10157 0 := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]
    exact ⟨_, rfl⟩
  have h1 : aux_sym_3157.presheaf.germ (auxDef_10157 0) pt aux_sym_2202 ≫
      aux_sym_3157.residue pt ≫ ψ = CommRingCat.ofHom φ := by
    rw [Scheme.residue_descResidueField]
    change aux_sym_3157.presheaf.germ (auxDef_10157 0) pt aux_sym_2202 ≫
      Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) = _
    rw [Scheme.stalkClosedPointTo_comp]
    erw [Scheme.Hom.germ_stalkMap_assoc]
    rw [IsAffineOpen.fromSpec_app_self, Category.assoc]
    erw [TopCat.Presheaf.germ_res_assoc, Scheme.germ_stalkClosedPointTo_Spec]
    rw [Iso.inv_hom_id_assoc]
  have key : ∀ σ, ψ.hom ((aux_sym_3157.residue pt).hom
      (aux_sym_3157.presheaf.germ (auxDef_10157 0) pt aux_sym_2202 σ)) = φ σ := fun σ =>
    congrArg (fun g => CommRingCat.Hom.hom g σ) h1
  have hgen : φ (e.symm Polynomial.X) = ξ := by
    change Polynomial.aeval ξ (e (e.symm Polynomial.X)) = ξ
    rw [e.apply_symm_apply, Polynomial.aeval_X]
  have hsurj : Function.Surjective ψ.hom := by
    intro y
    have hS := eq_of_intermediate_field_number_field_lem_3 x ψ.hom.fieldRange
      ⟨_, (key (e.symm Polynomial.X)).trans hgen⟩
    exact (hS ▸ Subfield.mem_top y : y ∈ ψ.hom.fieldRange)
  refine ⟨⟨pt, RingEquiv.ofBijective ψ.hom ⟨ψ.hom.injective, hsurj⟩, fun c => ?_⟩,
    aux_sym_3157.presheaf.germ (auxDef_10157 0) pt aux_sym_2202 (e.symm Polynomial.X), ?_, ?_⟩
  · exact congrArg (fun g : ℚ →+* IntermediateField.adjoin ℚ {x} => g c)
      (Subsingleton.elim (ψ.hom.comp ((aux_sym_3157.residue pt).hom.comp
        ((aux_sym_3157.presheaf.germ ⊤ pt trivial).hom.comp matrixDef_191.const)))
        (algebraMap ℚ _))
  · refine (he pt aux_sym_2202).trans ?_
    change aux_sym_8884 (0 + 1) / aux_sym_8884 0 = aux_sym_8884 1
    simp [aux_sym_8884]
  · exact (key _).trans hgen

end aux_sym_5167.V.aux_sym_956

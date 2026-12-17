module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry CategoryTheory MvPolynomial AuxNs4306

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev aux_sym_8591 : ℕ → Submodule ℚ (MvPolynomial (Fin 2) ℚ) :=
  homogeneousSubmodule (Fin 2) ℚ

noncomputable abbrev aux_sym_3157 : Scheme := Proj aux_sym_8591

theorem aux_sym_3373 (i : Fin 2) : (X i : MvPolynomial (Fin 2) ℚ) ∈ aux_sym_8591 1 :=
  isHomogeneous_X ℚ i

noncomputable abbrev auxDef_10157 (i : Fin 2) : aux_sym_3157.Opens :=
  Proj.basicOpen aux_sym_8591 (X i)

noncomputable def schemeAlgHomDef_15 : aux_sym_3157 ⟶ Spec (CommRingCat.of ℚ) :=
  Proj.toSpecZero aux_sym_8591 ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (aux_sym_8591 0)))

@[instance_reducible]
noncomputable def schemeRingHomDef_11 [IsIntegral aux_sym_3157] :
    Algebra ℚ aux_sym_3157.functionField :=
  RingHom.toAlgebra ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ schemeAlgHomDef_15.appTop ≫
    aux_sym_3157.presheaf.germ ⊤ (genericPoint aux_sym_3157) trivial).hom

noncomputable def auxDef_1694 [IsIntegral aux_sym_3157] [Nonempty (auxDef_10157 0)] :
    aux_sym_3157.functionField :=
  aux_sym_3157.germToFunctionField (auxDef_10157 0)
    ((Proj.basicOpenIsoAway aux_sym_8591 (X 0) (aux_sym_3373 0) one_pos).hom
      (HomogeneousLocalization.Away.mk aux_sym_8591 (aux_sym_3373 0) 1 (X 1) (by
        simpa using aux_sym_3373 1)))

def auxDef_6418 : Prop := IsIntegral aux_sym_3157

def auxDef_745 : Prop := IsProper schemeAlgHomDef_15

def auxDef_5112 : Prop := SmoothOfRelativeDimension 1 schemeAlgHomDef_15

def auxDef_3032 : Prop := ∀ i, Nonempty (auxDef_10157 i)

def auxDef_3691 : Prop := ∀ x : aux_sym_3157, x ∈ auxDef_10157 0 ∨ x ∈ auxDef_10157 1

def auxDef_793 : Prop :=
  ∀ [IsIntegral aux_sym_3157] [Nonempty (auxDef_10157 0)], auxDef_1694 ≠ 0

def auxDef_4988 : Prop :=
  ∀ [IsIntegral aux_sym_3157] [Nonempty (auxDef_10157 0)] (x : aux_sym_3157),
    (x ∈ auxDef_10157 0 ↔ AuxNs1037 x auxDef_1694) ∧
      (x ∈ auxDef_10157 1 ↔ AuxNs1037 x auxDef_1694⁻¹)

def auxDef_11996 : Prop :=
  ∀ [IsIntegral aux_sym_3157] [Nonempty (auxDef_10157 0)] (y : aux_sym_3157.functionField),
    ((∀ x ∈ auxDef_10157 0, AuxNs1037 x y) ↔
      y ∈ @Algebra.adjoin ℚ _ _ _ schemeRingHomDef_11 {auxDef_1694}) ∧
    ((∀ x ∈ auxDef_10157 1, AuxNs1037 x y) ↔
      y ∈ @Algebra.adjoin ℚ _ _ _ schemeRingHomDef_11 {auxDef_1694⁻¹})

def kaehlerDef_2 : Prop :=
  ∀ [IsIntegral aux_sym_3157] [Nonempty (auxDef_10157 0)],
    @KaehlerDifferential.D ℚ aux_sym_3157.functionField _ _ schemeRingHomDef_11 auxDef_1694 ≠ 0

def schemeRingHomDef_5 : Prop :=
  ∃ (pt : aux_sym_3157) (iso : aux_sym_3157.residueField pt ≃+* ℚ), ∀ c : ℚ,
    iso ((aux_sym_3157.residue pt).hom (aux_sym_3157.presheaf.germ ⊤ pt trivial
      (((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ schemeAlgHomDef_15.appTop).hom c))) = c

def auxDef_2220 : Prop :=
  auxDef_6418 → auxDef_745 → auxDef_5112 → auxDef_3032 → auxDef_3691 →
    auxDef_793 → auxDef_4988 → auxDef_11996 → kaehlerDef_2 →
    schemeRingHomDef_5 → auxDef_2428

end aux_sym_5167.V.aux_sym_956

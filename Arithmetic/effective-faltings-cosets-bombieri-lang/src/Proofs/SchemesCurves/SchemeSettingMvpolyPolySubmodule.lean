module
public import Proofs.SchemesCurves.SchemeSettingSchemesCurvesStruct38

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry CategoryTheory MvPolynomial SchemesCurvesNs610

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev mvpolyPolySubmoduleDef_20 : ℕ → Submodule ℚ (MvPolynomial (Fin 2) ℚ) :=
  homogeneousSubmodule (Fin 2) ℚ

noncomputable abbrev mvpolyPolySchemeDef_2 : Scheme := Proj mvpolyPolySubmoduleDef_20

theorem mvpoly_poly_mem_lem_104 (i : Fin 2) : (X i : MvPolynomial (Fin 2) ℚ) ∈ mvpolyPolySubmoduleDef_20 1 :=
  isHomogeneous_X ℚ i

noncomputable abbrev coreArithmeticDef_2152 (i : Fin 2) : mvpolyPolySchemeDef_2.Opens :=
  Proj.basicOpen mvpolyPolySubmoduleDef_20 (X i)

noncomputable def schemesCurvesDef_668 : mvpolyPolySchemeDef_2 ⟶ Spec (CommRingCat.of ℚ) :=
  Proj.toSpecZero mvpolyPolySubmoduleDef_20 ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (mvpolyPolySubmoduleDef_20 0)))

@[instance_reducible]
noncomputable def schemesCurvesDef_262 [IsIntegral mvpolyPolySchemeDef_2] :
    Algebra ℚ mvpolyPolySchemeDef_2.functionField :=
  RingHom.toAlgebra ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ schemesCurvesDef_668.appTop ≫
    mvpolyPolySchemeDef_2.presheaf.germ ⊤ (genericPoint mvpolyPolySchemeDef_2) trivial).hom

noncomputable def schemesCurvesDef_108 [IsIntegral mvpolyPolySchemeDef_2] [Nonempty (coreArithmeticDef_2152 0)] :
    mvpolyPolySchemeDef_2.functionField :=
  mvpolyPolySchemeDef_2.germToFunctionField (coreArithmeticDef_2152 0)
    ((Proj.basicOpenIsoAway mvpolyPolySubmoduleDef_20 (X 0) (mvpoly_poly_mem_lem_104 0) one_pos).hom
      (HomogeneousLocalization.Away.mk mvpolyPolySubmoduleDef_20 (mvpoly_poly_mem_lem_104 0) 1 (X 1) (by
        simpa using mvpoly_poly_mem_lem_104 1)))

def IsSchemesCurvesEqPred192 : Prop := IsIntegral mvpolyPolySchemeDef_2

def IsSchemesCurvesEqPred22 : Prop := IsProper schemesCurvesDef_668

def IsSchemesCurvesEqPred148 : Prop := SmoothOfRelativeDimension 1 schemesCurvesDef_668

def IsSchemesCurvesEqPred82 : Prop := ∀ i, Nonempty (coreArithmeticDef_2152 i)

def IsSchemesCurvesMemPred8 : Prop := ∀ x : mvpolyPolySchemeDef_2, x ∈ coreArithmeticDef_2152 0 ∨ x ∈ coreArithmeticDef_2152 1

def IsSchemesCurvesNeZeroPred2 : Prop :=
  ∀ [IsIntegral mvpolyPolySchemeDef_2] [Nonempty (coreArithmeticDef_2152 0)], schemesCurvesDef_108 ≠ 0

def IsSchemesCurvesIffPred12 : Prop :=
  ∀ [IsIntegral mvpolyPolySchemeDef_2] [Nonempty (coreArithmeticDef_2152 0)] (x : mvpolyPolySchemeDef_2),
    (x ∈ coreArithmeticDef_2152 0 ↔ PolynomialRingsNs314 x schemesCurvesDef_108) ∧
      (x ∈ coreArithmeticDef_2152 1 ↔ PolynomialRingsNs314 x schemesCurvesDef_108⁻¹)

def IsSchemesCurvesIffPred32 : Prop :=
  ∀ [IsIntegral mvpolyPolySchemeDef_2] [Nonempty (coreArithmeticDef_2152 0)] (y : mvpolyPolySchemeDef_2.functionField),
    ((∀ x ∈ coreArithmeticDef_2152 0, PolynomialRingsNs314 x y) ↔
      y ∈ @Algebra.adjoin ℚ _ _ _ schemesCurvesDef_262 {schemesCurvesDef_108}) ∧
    ((∀ x ∈ coreArithmeticDef_2152 1, PolynomialRingsNs314 x y) ↔
      y ∈ @Algebra.adjoin ℚ _ _ _ schemesCurvesDef_262 {schemesCurvesDef_108⁻¹})

def IsSchemesCurvesNeZeroPred4 : Prop :=
  ∀ [IsIntegral mvpolyPolySchemeDef_2] [Nonempty (coreArithmeticDef_2152 0)],
    @KaehlerDifferential.D ℚ mvpolyPolySchemeDef_2.functionField _ _ schemesCurvesDef_262 schemesCurvesDef_108 ≠ 0

def IsSchemeExistsPred : Prop :=
  ∃ (pt : mvpolyPolySchemeDef_2) (iso : mvpolyPolySchemeDef_2.residueField pt ≃+* ℚ), ∀ c : ℚ,
    iso ((mvpolyPolySchemeDef_2.residue pt).hom (mvpolyPolySchemeDef_2.presheaf.germ ⊤ pt trivial
      (((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ schemesCurvesDef_668.appTop).hom c))) = c

def IsSchemesCurvesEqPred56 : Prop :=
  IsSchemesCurvesEqPred192 → IsSchemesCurvesEqPred22 → IsSchemesCurvesEqPred148 → IsSchemesCurvesEqPred82 → IsSchemesCurvesMemPred8 →
    IsSchemesCurvesNeZeroPred2 → IsSchemesCurvesIffPred12 → IsSchemesCurvesIffPred32 → IsSchemesCurvesNeZeroPred4 →
    IsSchemeExistsPred → IsSchemesCurvesExistsPred34

end Arithmetic2.V.SchemeSetting

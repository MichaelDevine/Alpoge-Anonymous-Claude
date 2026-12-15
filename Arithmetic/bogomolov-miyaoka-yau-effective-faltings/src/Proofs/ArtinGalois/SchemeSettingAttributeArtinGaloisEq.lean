module
public import Proofs.SchemesCurves.SchemeSettingAttributeSchemesCurves714
public import Proofs.AbelianHeights.SchemeSettingIdealFinrankSupp
public import Proofs.CoreArithmetic.AbcStatementSharpInequalityAt

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry NumberField Module SchemesCurvesNs610

section

attribute [-instance] SchemesCurvesNs610.witt_eq_lem_2

def IsArtinGaloisEqPred114 : Prop := IdealFinrankSuppStruct → AbcStatement.IsCoreArithmeticExistsPred98

def IsPolyExistsPred20 : Prop :=
  ∀ b : Fin 2, ∃ e : Γ(mvpolyPolySchemeDef_2, coreArithmeticDef_2152 b) ≃+* Polynomial ℚ,
    ∀ (x : mvpolyPolySchemeDef_2) (hx : x ∈ coreArithmeticDef_2152 b),
      algebraMap _ mvpolyPolySchemeDef_2.functionField
          (mvpolyPolySchemeDef_2.presheaf.germ (coreArithmeticDef_2152 b) x hx (e.symm Polynomial.X)) =
        schemesCurvesDef_714 (b + 1) / schemesCurvesDef_714 b

def IsArtinGaloisEqPred300 : Prop :=
  ∀ y : mvpolyPolySchemeDef_2, IsRegularLocalRing (mvpolyPolySchemeDef_2.presheaf.stalk y)

def IsArtinGaloisEqPred158 : Prop := IsPolyExistsPred20 → IsArtinGaloisEqPred300

def IsIdealPrimeExistsPred26 : Prop :=
  ∀ b : Fin 2, ∃ h : Γ(mvpolyPolySchemeDef_2, coreArithmeticDef_2152 b),
    (schemesCurvesDef_322 b).2.fromSpec ⁻¹' (idealDef_306 : Set mvpolyPolySchemeDef_2) =
        PrimeSpectrum.zeroLocus {h} ∧
      (Ideal.span {h}).IsRadical ∧
      ∀ (x : mvpolyPolySchemeDef_2) (hx : x ∈ coreArithmeticDef_2152 b),
        algebraMap _ mvpolyPolySchemeDef_2.functionField
            (mvpolyPolySchemeDef_2.presheaf.germ (coreArithmeticDef_2152 b) x hx h) =
          schemesCurvesDef_608 b

def IsArtinGaloisEqPred2072 : Prop := IsPolyExistsPred20 → IsIdealPrimeExistsPred26

def IsIdealExistsPred40 : Prop :=
  ∀ b : Fin 2, ∃ h : Γ(mvpolyPolySchemeDef_2, coreArithmeticDef_2152 b),
    idealSchemeDef_44.ideal (schemesCurvesDef_322 b) = Ideal.span {h} ∧
      ∀ (x : mvpolyPolySchemeDef_2) (hx : x ∈ coreArithmeticDef_2152 b),
        algebraMap _ mvpolyPolySchemeDef_2.functionField
            (mvpolyPolySchemeDef_2.presheaf.germ (coreArithmeticDef_2152 b) x hx h) =
          schemesCurvesDef_608 b

def IsArtinGaloisEqPred50 : Prop := IsIdealPrimeExistsPred26 → IsIdealExistsPred40

def IsIdealProdExistsPred : Prop :=
  ∀ y : mvpolyPolySchemeDef_2, ∃ (U : mvpolyPolySchemeDef_2.affineOpens) (hy : y ∈ U.1) (n : ℕ)
    (f : Fin n → Γ(mvpolyPolySchemeDef_2, U.1)) (J : Finset (Fin n)),
    IsSchemesCurvesPropPred (mvpolyPolySchemeDef_2.presheaf.stalk y) n
        (fun i => mvpolyPolySchemeDef_2.presheaf.germ U.1 y hy (f i)) ∧
      idealSchemeDef_44.ideal U = Ideal.span {∏ i ∈ J, f i}

def IsArtinGaloisEqPred2202 : Prop :=
  IsPolyExistsPred20 → IsIdealExistsPred40 → IsIdealProdExistsPred

def IsArtinGaloisEqPred1056 : Prop :=
  IsIdealExistsPred40 →
    ∀ i, schemesCurvesDef_468.IsMvpolyPolyIdealExistsPred140 idealSchemeDef_44 0 (schemesCurvesDef_450 i)

def IsArtinGaloisEqPred284 : Prop :=
  schemesCurvesDef_468.IsWittMvpolyPropPred12 idealSchemeDef_44 mvpolyPolyDef_560

def IsArtinGaloisEqPred1000 : Prop :=
  IsIdealExistsPred40 → IsArtinGaloisEqPred284

def ArtinGaloisStruct406 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra ℚ F] (x : F), x ≠ 0 → x ≠ 1 →
    schemesCurvesDef_468.idealDef_112 idealSchemeDef_44 ![1, x] ≤ AbcStatement.logarithmicRadical x

def IsArtinGaloisEqPred1418 : Prop := IsArtinGaloisEqPred284 → ArtinGaloisStruct406

def ArtinGaloisStruct620 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    ∃ (P : schemesCurvesDef_468.CoreArithmeticNs62 (IntermediateField.adjoin ℚ {x}))
      (s : schemesCurvesDef_468.X.presheaf.stalk P.pt),
      algebraMap _ schemesCurvesDef_468.K s = mvpolyPolyDef_254 ∧
        P.iso ((schemesCurvesDef_468.X.residue P.pt).hom s) =
          ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩

def IsArtinGaloisEqPred688 : Prop := IsPolyExistsPred20 → ArtinGaloisStruct620

def ArtinGaloisStruct456 : Prop :=
  ∀ (F : Type) [Field F] [Algebra ℚ F] (P : schemesCurvesDef_468.CoreArithmeticNs62 F)
    (s : schemesCurvesDef_468.X.presheaf.stalk P.pt) (x : F),
    algebraMap _ schemesCurvesDef_468.K s = mvpolyPolyDef_254 →
    P.iso ((schemesCurvesDef_468.X.residue P.pt).hom s) = x →
    IsSchemesCurvesPropPred26 P schemesCurvesDef_468.coord ![1, x] ∧ IsSchemesCurvesPropPred26 P schemesCurvesDef_450 ![1, x]

def IsSuppNeZeroPred : Prop :=
  IsIdealExistsPred40 →
    ∀ (F : Type) [Field F] [Algebra ℚ F] (P : schemesCurvesDef_468.CoreArithmeticNs62 F)
      (s : schemesCurvesDef_468.X.presheaf.stalk P.pt) (x : F),
      algebraMap _ schemesCurvesDef_468.K s = mvpolyPolyDef_254 →
      P.iso ((schemesCurvesDef_468.X.residue P.pt).hom s) = x → x ≠ 0 → x ≠ 1 →
      P.pt ∉ idealSchemeDef_44.support

def IsPolyExistsPred24 : Prop :=
  ∀ Z : TopologicalSpace.Closeds schemesCurvesDef_468.X, Z ≠ ⊤ →
    ∃ f : Polynomial ℚ, f.Monic ∧
      ∀ (F : Type) [Field F] [Algebra ℚ F] (P : schemesCurvesDef_468.CoreArithmeticNs62 F)
        (s : schemesCurvesDef_468.X.presheaf.stalk P.pt),
        algebraMap _ schemesCurvesDef_468.K s = mvpolyPolyDef_254 → P.pt ∈ Z →
        Polynomial.aeval (P.iso ((schemesCurvesDef_468.X.residue P.pt).hom s)) f = 0

def IsArtinGaloisEqPred1212 : Prop := IsPolyExistsPred20 → IsPolyExistsPred24

def LogHeightStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    Height.logHeight ![1, x] = Height.logHeight₁ x

def DiscrFinrankLogStruct34 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F] (x : L),
    x ≠ 0 → x ≠ 1 →
    AbcStatement.logarithmicRadical x + Real.log |(discr L : ℝ)| / finrank ℚ L ≤
      AbcStatement.logarithmicRadical (algebraMap L F x) + Real.log |(discr F : ℝ)| / finrank ℚ F

end

end Arithmetic2.V.SchemeSetting

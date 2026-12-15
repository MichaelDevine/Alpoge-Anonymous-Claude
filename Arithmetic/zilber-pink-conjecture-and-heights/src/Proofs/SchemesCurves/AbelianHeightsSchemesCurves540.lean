module
public import Proofs.SchemesCurves.AbelianHeightsMatrixDetStruct36

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open CategoryTheory AlgebraicGeometry Filter Topology TensorProduct

namespace AbelianVariety

variable {F : Type} [Field F]

@[instance_reducible] def schemesCurvesDef_540 (A : AbelianVariety F) (W : A.toOver.left.Opens) :
    Algebra F Γ(A.toOver.left, W) :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
    A.toOver.left.presheaf.map (homOfLE le_top).op).hom.toAlgebra

end AbelianVariety

def SchemesCurvesStruct292 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (W : A.toOver.left.Opens),
    Nonempty W → IsAffineOpen W →
      letI := σ.toAlgebra
      letI := A.schemesCurvesDef_540 W
      IsDomain (ℂ ⊗[F] Γ(A.toOver.left, W))

def SchemesCurvesStruct60 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F), Algebra.trdeg F A.SchemesCurvesStruct8 ≤ A.dim

def SchemesCurvesStruct262 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (W : A.toOver.left.Opens),
    Nonempty W → IsAffineOpen W →
      letI := σ.toAlgebra
      letI := A.schemesCurvesDef_540 W
      Algebra.trdeg ℂ (ℂ ⊗[F] Γ(A.toOver.left, W)) ≤ A.dim

def MatrixDetStruct10 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points_2 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety.SchemesCurvesStruct122 t u →
    N.det ≠ 0 →
    ∀ (W : A.toOver.left.Opens) (_ : Nonempty W), IsAffineOpen W → ∀ z₀ : Fin A.dim → ℂ,
      (∀ᶠ z in 𝓝 z₀, ⊤ ≤ (Additive.toMul (A.matrixDef_676 u N M z)).left ⁻¹ᵁ W) →
      ∃ (s : Fin A.dim → Γ(A.toOver.left, W)) (L : (Fin A.dim → ℂ) ≃L[ℂ] (Fin A.dim → ℂ)),
        HasStrictFDerivAt (fun z i =>
          AbelianVariety.sectionValue (Additive.toMul (A.matrixDef_676 u N M z)).left W (s i))
          (L : (Fin A.dim → ℂ) →L[ℂ] (Fin A.dim → ℂ)) z₀

def IsSchemesCurvesEqPred44 : Prop :=
  SchemesCurvesStruct292 → SchemesCurvesStruct60 → SchemesCurvesStruct262

def IsSchemesCurvesEqPred298 : Prop :=
  SchemesCurvesStruct292 → SchemesCurvesStruct262 → MatrixDetStruct10 → MatrixDetStruct36

end Arithmetic2.AbelianHeights

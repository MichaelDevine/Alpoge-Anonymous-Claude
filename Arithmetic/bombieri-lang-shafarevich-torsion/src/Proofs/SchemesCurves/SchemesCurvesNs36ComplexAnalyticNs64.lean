import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesStruct78

namespace SchemesCurvesNs36

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ArtinGaloisNs790
variable {K F : AlgClosureLoc10}

structure ComplexAnalyticNs64 (X : SchemesCurvesNs602 K) where
  U : X.X.left.Opens
  t : Fin (dim X) → Γ(X.X.left, U)
  exp : ∀ σ : K →+* ℂ, ∃ u : (Fin (dim X) → ℂ) →+ ArtinGaloisNs1088 X σ, SchemesCurvesStruct78 t u

def IsSchemesCurvesEqPred340 : Prop := ∀ (K : AlgClosureLoc10) (X : SchemesCurvesNs602 K), Nonempty (ComplexAnalyticNs64 X)

def IsSubmoduleEqPred36 : Prop :=
  ∀ (K : AlgClosureLoc10) (X : SchemesCurvesNs602 K) (U : X.X.left.Opens) (t : Fin (dim X) → Γ(X.X.left, U))
    (σ : K →+* ℂ) (u : (Fin (dim X) → ℂ) →+ ArtinGaloisNs1088 X σ), SchemesCurvesStruct78 t u →
    DiscreteTopology u.ker ∧ Submodule.span ℝ (u.ker : Set (Fin (dim X) → ℂ)) = ⊤

def IsCardNeZeroPred : Prop :=
  ∀ (K : AlgClosureLoc10) (X : SchemesCurvesNs602 K) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (i : K →+* Ω) (n : ℕ), n ≠ 0 →
    Nat.card (nsmulAddMonoidHom (α := ArtinGaloisNs1088 X i) n).ker = n ^ (2 * dim X)

end SchemesCurvesNs36

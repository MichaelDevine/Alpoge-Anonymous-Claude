import Proofs.SchemesCurves.SchemesCurvesNs36PointsSpecMap

namespace SchemesCurvesNs36

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain ArtinGaloisNs790
open scoped DualNumber Polynomial
variable {K F : AlgClosureLoc10}
section Neron

open Classical in
noncomputable def ev {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure SchemesCurvesStruct78 {X : SchemesCurvesNs602 F} {σ : F →+* ℂ} {I : Type} [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ ArtinGaloisNs1088 X σ) : Prop where
  surj : Function.Surjective u
  artin_galois_prop_lem_1672 : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).artinGaloisDef_16 ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => ev (u z).artinGaloisDef_16 V s) {z | ⊤ ≤ (u z).artinGaloisDef_16 ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).artinGaloisDef_16 ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => ev (u z).artinGaloisDef_16 U (t i)) (ContinuousLinearMap.id ℂ (I → ℂ)) 0

variable [NumberField F] [NumberField K]
end Neron

variable [NumberField F]
end SchemesCurvesNs36

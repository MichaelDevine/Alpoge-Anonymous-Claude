import Proofs.Scheme.SchemeNumberFieldRingHom2

namespace AuxNs372

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain AuxNs1944
open scoped DualNumber Polynomial
variable {K F : AuxStruct297}
section AuxNs4886

open Classical in
noncomputable def ev {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure RingHomComplexDerivStruct {X : AuxNs4256 F} {σ : F →+* ℂ} {I : Type} [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ aux_sym_3628 X σ) : Prop where
  surj : Function.Surjective u
  aux_sym_5811 : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).aux_decl_92 ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => ev (u z).aux_decl_92 V s) {z | ⊤ ≤ (u z).aux_decl_92 ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).aux_decl_92 ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => ev (u z).aux_decl_92 U (t i)) (ContinuousLinearMap.id ℂ (I → ℂ)) 0

variable [NumberField F] [NumberField K]
end AuxNs4886

variable [NumberField F]
end AuxNs372

import Proofs.Computability.PrimeComputableFinset
import Proofs.Galois.GaloisAlgHomPrime
import Proofs.Scheme.SchemeMvpolyPolyLe

namespace aux_sym_2950.T

open CategoryTheory AlgebraicGeometry Matrix AuxNs1944
variable {p : Fin 6 → ℂ × ℂ} {M : AuxStruct297} {e : aux_sym_4014 →+* ℂ} {B : AuxNs4256 M} {σ τ : RingAut ℂ}
variable {w : B.X ⟶ B.X}

theorem eq_of_ring_hom_complex_lem_51 (e : aux_sym_4014 →+* ℂ) {K : AuxStruct297} {σ : RingAut ℂ} (hσ : ∀ x ∈ K, σ (e x) = e x) :
    ∃ g : AuxNs181 K, ∀ x, σ (e x) = e (g.1 x) := by
  have : IsAlgClosure ℚ aux_sym_4014 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ aux_sym_4014 := IsAlgClosure.isGalois ℚ aux_sym_4014
  let _ : Algebra aux_sym_4014 ℂ := e.toAlgebra
  have : IsScalarTower ℚ aux_sym_4014 ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let ψ : aux_sym_4014 →ₐ[ℚ] ℂ := (σ.toRingHom.comp e).toRatAlgHom
  have k : ∀ x, σ (e x) = e (ψ.restrictNormal' aux_sym_4014 x) := fun x =>
    (ψ.restrictNormal_commutes aux_sym_4014 x).symm
  exact ⟨⟨(ψ.restrictNormal' aux_sym_4014).toRingEquiv, fun x hx =>
    e.injective ((k x).symm.trans (hσ x hx))⟩, k⟩

theorem ring_hom_alg_hom_eq_lem_28 (hσ : ∀ z ∈ M, σ (e z) = e z) :
    (σ : ℂ →+* ℂ).comp (e.comp (algebraMap M aux_sym_4014)) = e.comp (algebraMap M aux_sym_4014) :=
  RingHom.ext fun z => hσ z z.2

end aux_sym_2950.T

import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs1714PolynomialRingsNs756

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs1714.C

open MvPolynomial
open PolynomialRingsNs1492 (mvpolyPolyIdealDef_142)

noncomputable section

def WittSubspaceStruct140 : Prop :=
  ∀ (n : ℕ) (linear_recurrence_eq_lem_476 : IntermediateField ℚ ℂ), (∀ z : ℂ, IsAlgebraic linear_recurrence_eq_lem_476 z → z ∈ linear_recurrence_eq_lem_476) → ∀ ξ : Fin n → ℂ,
    (Ideal.map (MvPolynomial.map (algebraMap linear_recurrence_eq_lem_476 ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) linear_recurrence_eq_lem_476 →ₐ[linear_recurrence_eq_lem_476] ℂ))).IsPrime ∧
    TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 (Ideal.map (MvPolynomial.map (algebraMap linear_recurrence_eq_lem_476 ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) linear_recurrence_eq_lem_476 →ₐ[linear_recurrence_eq_lem_476] ℂ))) = mvpolyPolyIdealDef_142 linear_recurrence_eq_lem_476 ξ

end

end ArtinGaloisNs1714.C

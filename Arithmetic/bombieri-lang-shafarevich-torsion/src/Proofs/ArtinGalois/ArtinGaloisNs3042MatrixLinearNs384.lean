import Proofs.ArtinGalois.ArtinGaloisNs3042MvpolyPolyNe
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open MvPolynomial IntermediateField Filter PolynomialRingsNs Pointwise Classical
noncomputable section
variable {κ Φ : Type} [Field κ] [Field Φ] [Algebra κ Φ]


def MatrixLinearNs384 (a : Finset Φ) : Prop := ∃ x ∈ a, x ≠ 0
def artinGaloisDef_1228 (a : Finset Φ) : Set Φ := linear_recurrence_le_lem fun x : a => (x : Φ)
def artin_galois_exists_lem_16 (v : Place κ Φ) (a : Finset Φ) : ℤ := WithZero.log (a.sup v.val)
def artinGaloisDef_974 (v : Place κ Φ) (a : Finset Φ) : Finset (TensorRestricts v) := a.image fun x => zmodZmodDef v (x * v.deriv_norm_eventually_lem ^ artin_galois_exists_lem_16 v a)

end
end ArtinGaloisNs3042

import Proofs.Galois.GaloisIntermediateFieldPlaceNeZero
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583
open MvPolynomial IntermediateField Filter AuxNs Pointwise Classical
noncomputable section
variable {κ Φ : Type} [Field κ] [Field Φ] [Algebra κ Φ]


def AuxNs1109 (a : Finset Φ) : Prop := ∃ x ∈ a, x ≠ 0
def finsetDef_343 (a : Finset Φ) : Set Φ := aux_sym_138 fun x : a => (x : Φ)
def aux_sym_308 (v : aux_sym_9762 κ Φ) (a : Finset Φ) : ℤ := WithZero.log (a.sup v.val)
def finsetDef_266 (v : aux_sym_9762 κ Φ) (a : Finset Φ) : Finset (AuxNs451 v) := a.image fun x => aux_sym_27 v (x * v.aux_sym_4795 ^ aux_sym_308 v a)

end
end aux_sym_10583

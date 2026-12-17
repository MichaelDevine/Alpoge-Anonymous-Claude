import Proofs.General.AuxLemmas303

namespace aux_sym_5167.AuxNs5459.AuxNs4058

open MvPolynomial

variable {k F : Type} [Field k] [CommRing F] [Algebra k F] {N : ℕ}

noncomputable def mvpolyAlgHomDef_26 (φ : MvPolynomial (Fin N) k →ₐ[k] F) (g : MvPolynomial (Fin N) k) :
    Fin N → F :=
  fun i => φ (pderiv i g)

end aux_sym_5167.AuxNs5459.AuxNs4058

import Mathlib
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace10

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.G

open MvPolynomial

def mvpolyDef_237 : Prop :=
  ∀ (j : ℕ) (i : Fin 5),
    ((⇑(aux_sym_8266.D ℤ))^[j] (X i)).totalDegree ≤ 1 + 2 * j ∧
      aux_sym_1060 ((⇑(aux_sym_8266.D ℤ))^[j] (X i)) ≤ (100 * (j + 1)) ^ j

end aux_sym_8266.G

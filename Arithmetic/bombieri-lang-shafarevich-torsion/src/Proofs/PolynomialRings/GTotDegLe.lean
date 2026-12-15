import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.WittSubspace.GMvpolyPolySupp

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.G

open MvPolynomial

def IsTotDegLePred8 : Prop :=
  ∀ (j : ℕ) (i : Fin 5),
    ((⇑(AbelianHeightsNs446.D ℤ))^[j] (X i)).totalDegree ≤ 1 + 2 * j ∧
      mvpolyPolySuppDef_6 ((⇑(AbelianHeightsNs446.D ℤ))^[j] (X i)) ≤ (100 * (j + 1)) ^ j

end AbelianHeightsNs446.G

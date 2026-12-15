import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs3042ArtinGaloisNs1476
import Proofs.MatrixLinear.ArtinGaloisNs3042FinrankSubmoduleAbs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open MvPolynomial PolynomialRingsNs
noncomputable section

theorem polynomial_rings_dvd_lem_44 {a b p : ℕ} (h : ¬ p ∣ a * b) : ¬ p ∣ a ∧ ¬ p ∣ b :=
  ⟨fun hd => h (dvd_mul_of_dvd_left hd b), fun hd => h (dvd_mul_of_dvd_right hd a)⟩

end
end ArtinGaloisNs3042

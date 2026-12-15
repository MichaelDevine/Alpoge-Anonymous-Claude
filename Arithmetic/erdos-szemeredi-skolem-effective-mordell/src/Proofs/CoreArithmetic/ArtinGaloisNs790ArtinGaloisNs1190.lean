import Mathlib

namespace ArtinGaloisNs790

open Height
section WittSubspaceNs360
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

def ArtinGaloisNs1190 : Prop :=
  ∀ (ι : k →+* PadicAlgCl p) (z : k), z ≠ 0 → ∃ m : ℤ, ‖ι z‖ = (p : ℝ) ^ m

variable {k}
end WittSubspaceNs360

end ArtinGaloisNs790

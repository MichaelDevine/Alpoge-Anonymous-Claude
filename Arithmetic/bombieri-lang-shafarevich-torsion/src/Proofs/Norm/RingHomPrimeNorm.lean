import Mathlib

namespace AuxNs1944

open Height
section AuxNs2209
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

def AuxNs2701 : Prop :=
  ∀ (ι : k →+* PadicAlgCl p) (z : k), z ≠ 0 → ∃ m : ℤ, ‖ι z‖ = (p : ℝ) ^ m

variable {k}
end AuxNs2209

end AuxNs1944

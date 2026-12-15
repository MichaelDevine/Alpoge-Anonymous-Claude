import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLePart2

section

namespace Arithmetic2.V.EffectiveForm
variable {G G' : ℕ → ℕ}

namespace CoreArithmeticNs3170

theorem tensor_liouville_le_lem_8 (h : CoreArithmeticNs3170 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x * y ≤
    G^[i + 1] b :=
  le_trans (by nlinarith [Nat.mul_le_mul hx hy])
      (h.core_arithmetic_le_lem_5132 (i := i) (b := b) (y := 2) le_rfl (by omega))

end CoreArithmeticNs3170

end Arithmetic2.V.EffectiveForm

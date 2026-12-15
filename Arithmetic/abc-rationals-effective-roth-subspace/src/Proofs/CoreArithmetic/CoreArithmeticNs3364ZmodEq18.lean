import Proofs.CoreArithmetic.CoreArithmeticNs3364LogLe1218
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticEqPart18
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLePart19
import Proofs.CombinatoricsGraph.CoreArithmeticNs3364FrameZmodPrime
import Proofs.CombinatoricsGraph.CoreArithmeticNs1428CardAbsLe
import Proofs.CoreArithmetic.CoreArithmeticNs1428CoreArithmeticEqPart3

namespace ExplicitBounds.CoreArithmeticNs3364

theorem zmod_eq_lem_18 {N q k e : ℕ} {y y' : ℤ} (he : e ≤ k)
    (h : (q : ℤ) ^ e * y' ≡ y [ZMOD (N : ℤ)]) :
    (q : ZMod N) ^ k * ((y' : ℤ) : ZMod N) = ((y * (q : ℤ) ^ (k - e) : ℤ) : ZMod N) := by
  have h₂ := (ZMod.intCast_eq_intCast_iff _ _ N).2 h
  push_cast at h₂ ⊢
  rw [← Nat.sub_add_cancel he, pow_add, mul_assoc, h₂, Nat.add_sub_cancel, mul_comm]

end ExplicitBounds.CoreArithmeticNs3364

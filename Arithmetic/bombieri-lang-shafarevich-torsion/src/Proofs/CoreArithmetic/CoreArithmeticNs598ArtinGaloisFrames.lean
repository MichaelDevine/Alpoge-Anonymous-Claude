import Proofs.CoreArithmetic.CoreArithmeticUnitPart41
import Proofs.CoreArithmetic.CoreArithmeticNs3620PolynomialRingsChain
import Proofs.CoreArithmetic.CoreArithmeticNs3620MatrixEqPred44
import Mathlib

open Module
namespace CoreArithmeticNs1650.CoreArithmeticNs598

structure ArtinGaloisFramesNs {V : Type} [AddCommGroup V] (L : AddSubgroup V) : Prop where
  fg : L.FG
  full : ∀ a, ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ L

end CoreArithmeticNs1650.CoreArithmeticNs598

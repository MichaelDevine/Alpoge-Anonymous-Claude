module
public import Proofs.PolynomialRings.MatrixLinearNs370CombinatoricsGraphNs4Part2
import Proofs.MatrixLinear.MatrixLinearNs370CoreArithmeticNs12Part2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem Plane.sum_le_lem_4 (P : Plane p M) : ∀ᶠ n : ℕ in atTop,
    ((n + 2).choose 2 : ℕ) * M.mass_2 - (n + 1) * (polynomialRingsDef_558 P.c.z P.c.R + ∑ j, ∑ a, polynomialRingsDef_558 (P.z j a) P.c.R) -
      p * (matrixPrimeZmodDef P.c.z P.c.R + ∑ j, ∑ a, matrixPrimeZmodDef (P.z j a) P.c.R) +
      (∑ j, matrixPrimeZmodDef (P.zmodZmodDef_14 j) ((p + 1) * P.c.R) + ∑ a, ∑ b, matrixPrimeZmodDef (P.zmodZmodDef_144 a b) ((p + 1) * P.c.R)) ≤
    ConvexMeasureNs826.matrixLinearDef_900 (P.E n) := by
  let z : PolynomialRingsNs356.CoreArithmeticNs12 p → M.F := fun l => l.elim P.c.z fun x => P.z x.1 x.2
  have hz : ∀ l, ConvexMeasureNs836 (z l) P.c.R := fun l => by
    cases l <;> first | exact P.c.int | exact P.int _ _
  filter_upwards [PolynomialRingsNs356.sum_le_lem_4 hz] with n hn
  refine (le_of_eq_of_le ?_ hn).trans_eq (congrArg _ ((iInf_option _).trans (congrArg _ iInf_prod)))
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine congrArg (_ + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
    (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_))
  all_goals refine congrArg₂ matrixPrimeZmodDef (congrArg (cardDef_78 _ · _ _) (congrArg (zmodZmodDef_100 p) ?_)) rfl
  all_goals exact funext fun t => by cases t <;> rfl
end PlacedTensorLiouville.MatrixLinearNs370

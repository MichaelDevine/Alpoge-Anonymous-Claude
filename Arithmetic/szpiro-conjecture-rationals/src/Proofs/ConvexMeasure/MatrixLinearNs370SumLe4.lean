module

public import Proofs.PolynomialRings.MatrixLinearNs370CombinatoricsGraphNs4
import Proofs.MatrixLinear.MatrixLinearNs370CoreArithmeticNs12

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
    cases l with
    | none => exact P.c.int
    | some x => exact P.int x.1 x.2
  have star : ∀ j, (zmodZmodDef_100 p fun t => z (PolynomialRingsNs356.absZmodDef_4 (.inl j) t)) = zmodZmodDef_222 P.c.z P.z j := fun j =>
    congrArg (zmodZmodDef_100 p) (funext fun t => by induction t using OnePoint.rec <;> rfl)
  have off : ∀ a b, (zmodZmodDef_100 p fun t => z (PolynomialRingsNs356.absZmodDef_4 (.inr (a, b)) t)) = zmodDef_70 P.z a b := fun a b =>
    congrArg (zmodZmodDef_100 p) (funext fun t => by induction t using OnePoint.rec <;> rfl)
  filter_upwards [PolynomialRingsNs356.sum_le_lem_4 hz] with n hn
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type, iInf_option, iInf_prod, star, off] at hn
  exact hn
end PlacedTensorLiouville.MatrixLinearNs370

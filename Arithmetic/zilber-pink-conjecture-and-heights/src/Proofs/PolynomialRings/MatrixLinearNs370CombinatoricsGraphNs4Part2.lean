module
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCombinatoricsGraphNs2Part2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

abbrev CombinatoricsGraphNs4 (n : ℕ) : Type := ↥(Finset.piAntidiag (Finset.univ : Finset (Fin 3)) n)
def mvpolyPolyMatrixDef_74 (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : Matrix (CombinatoricsGraphNs4 n) (CombinatoricsGraphNs4 n) K := fun m m' =>
  (∏ r, (∑ i, MvPolynomial.C (g r i) * MvPolynomial.X i) ^ m'.1 r : MvPolynomial (Fin 3) K).coeff
    (Finsupp.equivFunOnFinite.symm m.1)
def matrixDef_664 (g : Matrix (Fin 3) (Fin 3) K) (z : M.F) (R n : ℕ) : M.Sub (CombinatoricsGraphNs4 n) :=
  (sum_eq_of_has_deriv_lem fun m : CombinatoricsGraphNs4 n => z.step (R - m.1 0)).map (mvpolyPolyMatrixDef_74 g n)
def polynomialRingsDef_558 (x : M.F) (c : ℝ) : ℝ := c * M.mass_2 - x.integrable_integral_eq_of_tendsto_lem
def matrixPrimeZmodDef (x : M.F) (c : ℝ) : ℝ := (norm_integral_eq_of_measurable_lem x ^ 2 - (2 * c - 1) * x.integrable_integral_eq_of_tendsto_lem + c * (c - 1) * M.mass_2) / 2

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
def matrixZmodZmodDef_8 (j : OnePoint (ZMod p)) (a : ZMod p) : Matrix (Fin 3) (Fin 3) K :=
  j.elim !![algebraMap _ K a, 0, 1; 1, 0, 0; 0, 1, 0] fun s => !![algebraMap _ K a, 1, algebraMap _ K s; 1, 0, 0; 0, 0, 1]
def zmodZmodDef_272 (K : Type) [Field K] [Algebra (ZMod p) K] : Finset (OnePoint K) := Finset.univ.map (linear_recurrence_le_lem p)
def zmodZmodDef_100 (y : OnePoint (ZMod p) → M.F) : OnePoint K → M.F := fun v => y (Function.invFun (linear_recurrence_le_lem p) v)
variable {p}
def zmodZmodDef_222 (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) : OnePoint K → M.F :=
  zmodZmodDef_100 p fun t => t.elim z₀ (z j)
def zmodDef_70 (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) : OnePoint K → M.F :=
  zmodZmodDef_100 p fun t => t.elim (z OnePoint.infty b) fun s => z s (a + s * b)

variable (p) in
structure Plane (M : ConvexMeasureNs826.{0} K) where
  c : ConvexMeasureNs20 M
  z : OnePoint (ZMod p) → ZMod p → M.F
  int : ∀ j a, ConvexMeasureNs836 (z j a) c.R
namespace Plane
variable (P : Plane p M)
def E (n : ℕ) : M.Sub (CombinatoricsGraphNs4 n) := matrixDef_664 1 P.c.z P.c.R n ⊓ ⨅ j, ⨅ a, matrixDef_664 (matrixZmodZmodDef_8 p j a) (P.z j a) P.c.R n
variable [Infinite K]
def zmodZmodDef_14 (j : OnePoint (ZMod p)) : M.F := cardDef_78 (zmodZmodDef_272 p K) (zmodZmodDef_222 P.c.z P.z j) P.c.R OnePoint.infty
def zmodZmodDef_144 (a b : ZMod p) : M.F := cardDef_78 (zmodZmodDef_272 p K) (zmodDef_70 P.z a b) P.c.R OnePoint.infty
def H (j : OnePoint (ZMod p)) : M.F := (cardDef_34 (zmodZmodDef_272 p K) (zmodZmodDef_222 P.c.z P.z j) P.c.R).matrixLinearDef_38.convexMeasureDef_436
  (matrixDef_26 OnePoint.infty) (by rw [det_ne_zero_lem_108]; exact one_ne_zero) P.c
def ConvexMeasureNs86 : M.F := cardDef_78 (zmodZmodDef_272 p K) (zmodZmodDef_100 p P.H) ((p + 1) * P.c.R) OnePoint.infty ⊞₂ (p : ℝ≥0) • P.c.z'
end Plane
end PlacedTensorLiouville.MatrixLinearNs370

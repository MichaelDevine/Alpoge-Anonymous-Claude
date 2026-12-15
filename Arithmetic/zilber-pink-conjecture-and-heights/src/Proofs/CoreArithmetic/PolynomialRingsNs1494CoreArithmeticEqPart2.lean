module

public import Proofs.ConvexMeasure.MatrixLinearNs370SplitNatDeg16Part2

@[expose] public section

open Polynomial
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.PolynomialRingsNs1494

variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k')

theorem core_arithmetic_eq_lem_12996 (f g : k[X]) : natDegDef_16 (f.map φ) (g.map φ) = natDegDef_16 f g := by
  simp [natDegDef_16]
theorem core_arithmetic_lt_lem_136 (l : OnePoint k) (f g : k[X]) :
    convexMeasureDef_430 (l.map φ) (f.map φ) (g.map φ) = (convexMeasureDef_430 l f g).map φ := by
  induction l using OnePoint.rec <;> simp [convexMeasureDef_430]
theorem core_arithmetic_eq_lem_4582 (b : OnePoint k) (D : ℕ) (q : k[X]) :
    valPrimeSpectrumDef_6 (b.map φ) D (q.map φ) = valPrimeSpectrumDef_6 b D q := by
  induction b using OnePoint.rec <;> simp [valPrimeSpectrumDef_6, ← eq_rootMultiplicity_map φ.injective]
theorem core_arithmetic_eq_lem_7514 (a : ℕ) (b l : OnePoint k) (f g : k[X]) :
    convex_measure_eq_lem_1400 a (b.map φ) (l.map φ) (f.map φ) (g.map φ) = convex_measure_eq_lem_1400 a b l f g := by
  unfold convex_measure_eq_lem_1400
  rw [core_arithmetic_lt_lem_136, core_arithmetic_eq_lem_12996, core_arithmetic_eq_lem_4582]
  split_ifs <;> simp_all
theorem core_arithmetic_eq_zero_lem_918 (x y : k) : artin_galois_eq_lem_56 (φ x) (φ y) = (artin_galois_eq_lem_56 x y).map φ := by
  by_cases x = 0 <;> simp_all [artin_galois_eq_lem_56]
theorem core_arithmetic_eq_lem_14900 (f g : k[X]) (s : OnePoint k) :
    coeffDef_78 (f.map φ) (g.map φ) (s.map φ) = (coeffDef_78 f g s).map φ := by
  induction s using OnePoint.rec <;> simp [coeffDef_78, core_arithmetic_eq_lem_12996, ← core_arithmetic_eq_zero_lem_918]
end PlacedTensorLiouville.MatrixLinearNs370.PolynomialRingsNs1494

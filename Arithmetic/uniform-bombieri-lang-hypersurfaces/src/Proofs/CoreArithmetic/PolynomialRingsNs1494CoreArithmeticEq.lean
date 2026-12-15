module

public import Proofs.ConvexMeasure.MatrixLinearNs370SplitNatDeg16

@[expose] public section

open Polynomial
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.PolynomialRingsNs1494

variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k')

theorem core_arithmetic_eq_lem_12996 (f g : k[X]) : natDegDef_16 (f.map φ) (g.map φ) = natDegDef_16 f g := by
  simp [natDegDef_16]

theorem core_arithmetic_lt_lem_136 (l : OnePoint k) (f g : k[X]) : convexMeasureDef_430 (l.map φ) (f.map φ) (g.map φ) = (convexMeasureDef_430 l f g).map φ := by
  cases l <;> simp [convexMeasureDef_430]

theorem core_arithmetic_eq_lem_4582 (b : OnePoint k) (D : ℕ) (q : k[X]) : valPrimeSpectrumDef_6 (b.map φ) D (q.map φ) = valPrimeSpectrumDef_6 b D q := by
  cases b
  · simp [valPrimeSpectrumDef_6]
  · exact (eq_rootMultiplicity_map φ.injective _).symm

theorem core_arithmetic_eq_lem_7514 (a : ℕ) (b l : OnePoint k) (f g : k[X]) :
    convex_measure_eq_lem_1400 a (b.map φ) (l.map φ) (f.map φ) (g.map φ) = convex_measure_eq_lem_1400 a b l f g := by
  by_cases h₀ : convexMeasureDef_430 l f g = 0 <;> simp [convex_measure_eq_lem_1400, core_arithmetic_eq_lem_12996, core_arithmetic_lt_lem_136, core_arithmetic_eq_lem_4582, h₀]

theorem core_arithmetic_eq_zero_lem_918 (x y : k) : artin_galois_eq_lem_56 (φ x) (φ y) = (artin_galois_eq_lem_56 x y).map φ := by
  by_cases hx : x = 0 <;> simp [artin_galois_eq_lem_56, hx]

theorem core_arithmetic_eq_lem_14900 (f g : k[X]) (s : OnePoint k) :
    coeffDef_78 (f.map φ) (g.map φ) (s.map φ) = (coeffDef_78 f g s).map φ := by
  cases s <;> simp [coeffDef_78, core_arithmetic_eq_lem_12996, core_arithmetic_eq_zero_lem_918]

end PlacedTensorLiouville.MatrixLinearNs370.PolynomialRingsNs1494

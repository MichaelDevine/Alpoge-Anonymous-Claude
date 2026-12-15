module
public import Proofs.CoreArithmetic.FieldMatrix8
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville MatrixLinearNs370

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

def zmodDef_370 (b : Module.Basis D ℤ O) (q : ℕ) (t : O) : convexMeasureDef_696 D q := fun j => ((b.repr t j : ℤ) : ZMod q)

def coreArithmeticDef_818 (b : Module.Basis D ℤ O) {q : ℕ} (x : convexMeasureDef_696 D q) (t : O) : convexMeasureDef_696 D q := x + zmodDef_370 b q t

def coreArithmeticDef_548 (b : Module.Basis D ℤ O) (t : O) : ℕ := Finset.univ.sup fun j => (b.repr t j).natAbs

def injDef_126 {q : ℕ} (Ω : ℕ) (x : convexMeasureDef_696 D q) : D → ℕ := fun j => (x j).val / Ω

end AnalyticZeroFree.Field

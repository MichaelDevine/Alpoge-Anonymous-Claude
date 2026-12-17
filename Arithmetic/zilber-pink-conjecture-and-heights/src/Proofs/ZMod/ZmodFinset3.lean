module
public import Proofs.NumberField.NumberFieldMatrixFinrank49
public import Proofs.Measure.MeasurableMeasureFinsetLe2

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_1256

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

def zmodDef_268 (b : Module.Basis D ℤ O) (q : ℕ) (t : O) : aux_sym_8728 D q := fun j => ((b.repr t j : ℤ) : ZMod q)

def auxDef_3892 (b : Module.Basis D ℤ O) {q : ℕ} (x : aux_sym_8728 D q) (t : O) : aux_sym_8728 D q := x + zmodDef_268 b q t

def finsetDef_86 (b : Module.Basis D ℤ O) (t : O) : ℕ := Finset.univ.sup fun j => (b.repr t j).natAbs

def auxDef_12181 {q : ℕ} (Ω : ℕ) (x : aux_sym_8728 D q) : D → ℕ := fun j => (x j).val / Ω

end aux_sym_9833.Field

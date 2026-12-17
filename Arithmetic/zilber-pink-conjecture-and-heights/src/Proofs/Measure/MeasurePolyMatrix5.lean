module

public import Proofs.Measure.MeasurePolySubmodule2
public import Proofs.Measure.MeasurePolyMatrixEq22

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

abbrev AuxStruct302 (M : aux_sym_3844.{0} K) := ∀ e : ℕ, M.Sub (Fin e)
def AuxStruct302.AuxNs387 (a : AuxStruct302 M) : Prop := ∀ α β e, (a e).map (auxDef_4167 α β e) ≤ a (e + 1)
def AuxStruct302.aux_sym_305 (a : AuxStruct302 M) : Prop := ∀ α β e, (α, β) ≠ 0 → (a (e + 1)).aux_sym_254 (auxDef_4167 α β e) = a e
def AuxStruct302.iSupProdDef (a : AuxStruct302 M) : AuxStruct302 M := fun e =>
  ⨆ (m : ℕ) (l : Fin m → K × K) (_ : ∀ i, l i ≠ 0),
    (a (e + m)).aux_sym_254 (polyMatrixCoeffDef_3 (∏ i, (C (l i).1 * X + C (l i).2)) e (e + m))
def aux_sym_357 (K : Type) [Field K] (q r e : ℕ) : Matrix (Fin ((e + q - 1 - r) / q)) (Fin e) K :=
  fun j i => if (i : ℕ) = q * j + r then 1 else 0
def AuxStruct302.pull (q : ℕ) (a : AuxStruct302 M) : AuxStruct302 M := fun e => ⨅ r : Fin q, (a _).aux_sym_254 (aux_sym_357 K q r e)
end aux_sym_10033
end aux_sym_4249

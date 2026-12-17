module
public import Proofs.Measure.MeasurableMeasureZmod55

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

def auxDef_6450 (t μ : ℝ) : ℝ := min 1 (max μ 0 / t)

def auxDef_5522 (lam μ : ℝ) : ℝ := max μ 0 / lam

def auxDef_8876 (t lam μ : ℝ) : ℝ := 2 * auxDef_6450 t μ - 1 - 2 * auxDef_5522 lam μ

def auxDef_3995 (H N' : ℕ) : aux_sym_1797 → ℤ := fun o => aux_sym_1850 (aux_sym_271 H 0) o + (H : ℤ) * aux_sym_1850 (aux_sym_271 N' 1) o

def auxDef_10829 (N' : ℕ) : aux_sym_1797 → ℤ := fun o => aux_sym_1850 (aux_sym_271 N' 2) o - aux_sym_1850 (aux_sym_271 N' 1) o

def auxDef_7976 (H N' : ℕ) : Fin 2 → aux_sym_1797 → ℤ := ![auxDef_3995 H N', auxDef_10829 N']

end aux_sym_9833

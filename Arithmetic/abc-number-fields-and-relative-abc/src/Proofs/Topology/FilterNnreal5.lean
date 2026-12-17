import Proofs.Topology.FilterNnrealLt
import Proofs.Measure.MeasureEventuallyFilter4

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.G
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_4249.AuxNs4096.MeasureTendstoNs3 (tendsto_nhds_lem_44 tendsto_nhds_lem_203 eventually_filter_le_of_tendsto_lem_4 aux_eq_zero_lem_880
  aux_eq_lem_9503
  prod_lem_22 aux_lem_27487)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def nnrealDef_108 (R : AuxNs6363) (τ : ι → ℝ≥0) : AuxStruct196 dep → ℕ → ℝ
  | (β, false) => fun i => τ (aux_sym_788.aux_sym_73 β) * R.J i
  | (_, true) => R.logDef_34

variable {dep} {R : AuxNs6363} {τ : ι → ℝ≥0} {Z : AuxStruct196 dep → auxDef_6683} {y : ι → auxDef_283}

variable {a b c : ℕ → ℕ} (W : AuxNs2914 R a b c)

variable {W} (hn : 0 < R.n) (hd : ∀ l, dep l ≤ R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2)
  (h : R.AuxNs212 Z (nnrealDef_108 dep R τ))
  (hy : AuxNs331 R τ y)
include hn hd hτ h

end aux_sym_5167.G

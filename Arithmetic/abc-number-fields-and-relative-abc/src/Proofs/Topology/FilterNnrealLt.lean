import Proofs.Topology.ZmodPrimeTendsto3
import Proofs.Measure.MeasureTendstoEventuallyEq

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.G
open aux_sym_4249 aux_sym_4249.AuxNs1028

section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}

theorem aux_lt_lem_1127 (hd : ∀ l, dep l ≤ n) (β : aux_sym_788 dep) : aux_sym_788.aux_decl_404 β < n := lt_of_lt_of_le β.2 (hd _)

end Weights

end aux_sym_5167.G

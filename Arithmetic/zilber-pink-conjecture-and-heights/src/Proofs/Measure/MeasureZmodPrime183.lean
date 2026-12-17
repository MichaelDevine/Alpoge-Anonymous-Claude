module

public import Proofs.Measure.MeasurableMeasureIntegral114
import Proofs.Measure.MeasurableMeasureIntegrableNe4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense]

theorem AuxNs413.aux_sym_11003 (D : AuxNs413 W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → aux_sym_1797 → ZMod p}
    (hE : AuxNs2909 fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, aux_sym_5666 p (γ α)) :
    AuxNs3858 (aux_sym_4518 Finset.univ fun α => D.aux_sym_2265 (γ α) (E α)) :=
  D.aux_lem_9637 hγ hE hp
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256

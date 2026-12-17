module

public import Proofs.Measure.MeasureEventuallyFilter17
public import Proofs.Measure.MeasureTendstoNhds2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs4012
open AuxNs6363
variable {R : AuxNs6363} {a b c : ℕ → ℕ}

variable {r : ℕ} {𝔭 𝔮 : aux_sym_360} {u v w : ℕ → ℕ}

theorem aux_le_lem_9002 (h_step_13091 : 𝔭.AuxNs149 R) : ∀ᶠ i in (R.U : Filter ℕ), (𝔭.aux_sym_199 i : ℝ) ≤ 𝔭.u i := by
  filter_upwards [h_step_13091.1] with i hu
  cases 𝔭 with
  | fin u => simp [aux_sym_360.aux_sym_199, aux_sym_360.u]
  | inf u => simpa [aux_sym_360.aux_sym_199] using one_le_two.trans hu

variable (W : AuxNs2914 R a b c)

end aux_sym_4249.AuxNs1028.AuxNs4012

module
public import Proofs.Measure.MeasureEventuallyFilter35
public import Proofs.Measure.MeasureTendstoNhds15

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs4012
open AuxNs6363
variable {R : AuxNs6363} {a b c : ℕ → ℕ}

variable {r : ℕ} {𝔭 𝔮 : aux_sym_360} {u v w : ℕ → ℕ}

theorem aux_le_lem_9002 (h_step_13091 : 𝔭.AuxNs149 R) : ∀ᶠ i in (R.U : Filter ℕ), (𝔭.aux_sym_199 i : ℝ) ≤ 𝔭.u i := by
  refine h_step_13091.1.mono fun i h2 => ?_
  rcases 𝔭 with u | u
  · simp [aux_sym_360.aux_sym_199, aux_sym_360.u, aux_sym_2745]
  · have : (2 : ℝ) ≤ u i := by exact_mod_cast h2
    simp only [aux_sym_360.aux_sym_199, aux_sym_360.u, Pi.one_apply, Int.cast_one]
    linarith

variable (W : AuxNs2914 R a b c)

end aux_sym_4249.AuxNs1028.AuxNs4012

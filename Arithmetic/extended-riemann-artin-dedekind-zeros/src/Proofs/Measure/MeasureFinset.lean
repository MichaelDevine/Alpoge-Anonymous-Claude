module

public import Proofs.Measure.MeasureIntegralComplex21

@[expose] public section

namespace aux_sym_10207.AuxNs1330

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem aux_lem_16635 {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι) (η : ℝ)
    (φ : G → ℕ → ℕ → ℕ → ℝ) (aux_sym_5829 : ι → G) (num start : ι → ℕ) :
    aux_decl_779 η φ (fun k => aux_sym_5829 (e k)) (fun k => num (e k)) (fun k => start (e k)) =
      aux_decl_779 η φ aux_sym_5829 num start := by
  classical
  funext τ u
  unfold aux_decl_779
  rw [Finset.sum_filter, Finset.sum_filter]
  convert Equiv.sum_comp e (fun i => if aux_sym_5829 i = τ then
    aux_sym_7892 η (φ τ ⌊(start i : ℝ) * η⌋₊ (num i)) (start i) u else 0) using 1

end aux_sym_10207.AuxNs1330

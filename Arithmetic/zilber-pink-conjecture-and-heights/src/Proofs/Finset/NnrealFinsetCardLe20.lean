module
public import Proofs.Measure.MeasurableMeasureZmod55
import Proofs.Finset.NnrealFinsetCardEq8

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

variable {Γ Δ : Type}

theorem le_of_finset_card_lem_12 [Fintype Γ] [Fintype Δ] [Nonempty Γ] [Nonempty Δ] [DecidableEq Γ] [DecidableEq Δ]
    {V : aux_sym_1797 → Γ × Δ} (hV : Loc V) {τ τ₀ : ℝ}
    (h_step_25479 : ∀ A : Finset (Γ × Δ), aux_sym_297 (fun o => V o ∈ A) ≤ A.card / Fintype.card (Γ × Δ) + τ)
    {Ê : aux_sym_1797 → Γ} (h_step_53101 : AuxNs2909 Ê) (h₀ : aux_sym_297 (fun o => Ê o ≠ (V o).1) ≤ τ₀) :
    ∃ Z : aux_sym_1797 → Δ, AuxNs2909 (aux_sym_352 Ê Z) ∧ aux_sym_297 (fun o => Z o ≠ (V o).2) ≤ τ + τ₀ :=
  NnrealFinsetNs8.le_of_finset_card_lem_11 hV h_step_25479 h_step_53101 h₀

theorem card_le_of_finset_lem_20 {α : Type} [Fintype α] [Fintype Γ] [DecidableEq Γ] {T : aux_sym_1797 → α} (hT : AuxNs2909 T)
    (φ : α → Γ) {G : Set α} (hφ : Set.InjOn φ G) (hc : Fintype.card Γ ≤ Fintype.card α) (A : Finset Γ) :
    aux_sym_297 (fun o => φ (T o) ∈ A) ≤ A.card / Fintype.card Γ + aux_sym_297 (fun o => T o ∉ G) :=
  NnrealFinsetNs8.card_le_of_finset_lem_65 hT φ hφ hc A

end aux_sym_9833

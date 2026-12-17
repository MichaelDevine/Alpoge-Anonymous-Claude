import Proofs.WittVector.MeasureWittZmod
import Proofs.Measure.MeasurableMeasureZmodEq3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs6222
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 zmodPrimeDef_17)

theorem aux_lem_32020 : wittZmodPrimeDef_2 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P ok h_step_26491 D m h s σ k V y a aux_sym_5944 hM hC h_step_32633 hA hN hΔ ha hY
  cases a with
  | t v T θ =>
    obtain ⟨i, hi⟩ := ha.1
    have hT : (aux_sym_325 dep T).Nonempty := ⟨⟨(i, 0), (h_step_32633 i).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    refine .inl ⟨y v, T, zmodFinsetDef_25 ξ E (fun j => (WittVector.frobenius)^[dep j - 1] (y v j)) T, θ * P.N, hT,
      hY v T θ rfl hT, ?_, rfl⟩
    exact hM dep p W n ζ ξ κ l E d P s σ hC ⟨⟨(i, 0), (h_step_32633 i).1⟩⟩ hA hN hΔ _ T θ
  | c ω γ =>
    obtain ⟨i, hi⟩ := ha.2.1
    refine .inr (.inr ⟨ω, γ * P.N, ha.1, ⟨⟨(i, 0), (h_step_32633 i).1⟩, hi⟩, ?_, rfl⟩)
    rw [G.auxDef_14061, (aux_sym_5944 dep p W n ζ ξ κ l E hC d.aux_sym_4795 σ s).2.2.2 ω γ]
    exact G.MeasurableZmodNs.aux_sym_2845 d ⟨⟨(i, 0), (h_step_32633 i).1⟩⟩ hA hN hΔ ω γ

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs6222

module

public import Proofs.Measure.MeasureGaloisNumberField23
public import Proofs.Measure.MeasureGaloisNumberField48

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6460
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_537 {E : AuxNs3964 L} (F : E.AuxNs1635) :
    ∀ {m : ℕ} (C : aux_sym_1797 → Fin m), AuxNs2909 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      auxDef_10189 C (fun ω => (F.X.V ω, F.X.A ω)) →
      auxDef_10189 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      finsetDef_164 F ⊞₂ finsetDef_405 F C = auxDef_2059 F := by
  intro m C hU hC h_step_17920
  rw [MeasureGaloisNs162.finset_lem_30 F C hU hC h_step_17920, MeasureGaloisNs162.finset_eq_lem_137 F]
  unfold aux_sym_4518
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [Finset.mem_toList, Finset.mem_range] at hj
  rw [MeasureGaloisNs162.aux_eq_lem_12073 F C hC h_step_17920 hj]

end aux_sym_10207.AuxNs3964.AuxNs6460

end

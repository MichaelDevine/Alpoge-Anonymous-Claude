module

public import Proofs.Measure.MeasureGaloisNumberField221
public import Proofs.Measure.MeasureLinIndepZmodEq2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs3204
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_10837 {E : AuxNs3964 L} (F : E.AuxNs6642) (j : Fin F.M) :
    AuxNs2909 fun ω => (aux_sym_9758 F j ω, fun k => F.aux_sym_2741 k ω) := by
  exact AuxNs2909.aux_lem_5600 F.aux_sym_4795 fun xs : Fin F.M → aux_sym_8728 E.w.D F.q₁ => fun d => (((xs j d).val : ℕ) : ZMod F.q)

end aux_sym_10207.AuxNs3964.AuxNs3204

end

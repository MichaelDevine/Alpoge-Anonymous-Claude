module
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3
public import Proofs.Measure.MeasureGaloisNumberField363

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field

theorem AuxNs263.of_galois_number_field_lem_11 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {aux_sym_9065 : ℝ} {m0 : ℕ}
    (hL : AuxNs263 h aux_sym_9065 m0) (τ : L ≃ₐ[ℚ] L) : AuxNs2825 (h.aux_decl_33 τ) aux_sym_9065 := by
  exact
    { one_le := le_trans (by norm_num) hL.hundred
      card_le := hL.aux_sym_2988
      cover := hL.cover τ
      aux_sym_9849 := fun a j => (hL.house τ a).1 j
      aux_sym_7599 := fun a => (hL.house τ a).2 }

end aux_sym_9833.Field

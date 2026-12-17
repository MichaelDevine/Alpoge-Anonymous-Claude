import Proofs.NumberField.NumberFieldMvpolyPowerSeries2

namespace aux_sym_5167.AuxNs108

theorem aux_lem_15789 : matrixDef_47 := by
  intro k σ ι ι' _ _ _ _ f x V g g' hg ⟨S, o, o', hS, hsum, hC⟩
  refine ⟨S, o, o', hS, le_trans (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)) hsum, fun C aux_sym_6395 => ⟨?_, ?_⟩⟩
  · intro w hw
    refine (hC C aux_sym_6395).1 w fun a => ?_
    obtain ⟨c, hc, hl⟩ := hw a
    exact ⟨c, hc, fun l => hl (f l)⟩
  · intro w hw
    exact (hC C aux_sym_6395).2 w fun a l => hw a (f l)

end aux_sym_5167.AuxNs108

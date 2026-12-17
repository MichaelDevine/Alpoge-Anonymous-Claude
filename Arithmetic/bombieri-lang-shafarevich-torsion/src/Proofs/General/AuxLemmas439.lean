import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.NumberField.NumberFieldMatrixLinearMap11

namespace AuxNs4304.AuxNs98

open AuxNs2092.K aux_sym_1701 SchemeGaloisNs CategoryTheory AlgebraicGeometry

theorem aux_sym_4623 : AuxNs6242 := by
  intro K _ A e m c U t u hu k Z
  obtain ⟨X, h_step_54887, aux_sym_5060, hact⟩ := AuxNs6242.aux_lem_19667 hu Z
  obtain ⟨Y, hY⟩ := X.aux_exists_lem_209
  refine ⟨Y, hY.period.trans h_step_54887, fun a => ?_, fun σ a a' => ?_⟩
  · rw [AuxNs3983.aux_iff_lem_123]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact aux_sym_5060 ▸ (hY.mem_iff b).1 hb
    · intro h
      obtain ⟨l, rfl⟩ := Z.kernel a h
      refine ⟨(fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)), (hY.mem_iff _).2 ?_, ?_⟩
      · rw [aux_sym_5060]
        convert h using 2
        ext <;> simp [aux_sym_5846, aux_sym_152]
      · ext <;> simp [aux_sym_5846, aux_sym_152]
  · rw [hY.fld_2272, AuxNs6204.AuxNs3684, ← hact, aux_sym_5060]
    exact ⟨fun h => (congrArg aux_sym_3628.aux_decl_92 h).symm, fun h => aux_sym_3628.ext h.symm⟩

end AuxNs4304.AuxNs98

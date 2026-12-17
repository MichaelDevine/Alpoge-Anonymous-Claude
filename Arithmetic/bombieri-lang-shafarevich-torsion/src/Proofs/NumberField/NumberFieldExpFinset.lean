import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankLe5
import Proofs.NumberField.NumberFieldMatrixDet4
import Proofs.NumberField.NumberFieldMatrixFinrankEq

namespace AuxNs4304

open AuxNs5712 NumberField Module AuxNs1944 aux_sym_4240 aux_sym_4240.aux_sym_7528 aux_sym_9917

theorem aux_lem_754 (h : aux_sym_5167.aux_sym_6953.numberFieldMatrixFinrankDef_14) : numberFieldMatrixDetDef_3 := fun g ε hε => by
  obtain ⟨M, hM, h_step_21241, C, hC⟩ := number_field_finrank_ne_zero_lem_5 h g hε
  obtain ⟨Φ, hΦ⟩ := number_field_finrank_le_lem_5
  refine ⟨M, hM, h_step_21241, fun d m hm => ⟨auxDef_743 (g + M + d + m), (g + ε) * Φ (auxDef_743 (g + M + d + m)) +
    ((Finset.range (auxDef_743 (g + M + d + m) + 1)).sup C : ℕ), ?_⟩⟩
  rintro K _ A S σ U t u Ω N hK rfl good x h_step_54887 hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ := aux_lem_8347 (A := aux_sym_3836 A) (g := SchemeGaloisNs.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_step_54887 hN hm ker exp
  obtain ⟨L, _, y, e, deg, le, aux_sym_4978⟩ := number_field_finrank_le_of_matrix_lem_3 (n := SchemeGaloisNs.dim A + M + d + m)
    (hK.trans (by omega)) (by omega) hM (by omega) h_step_21241 good (b.aux_decl_215 hm q) (by omega) hm (by omega) fun _ => b.aux_sym_4565 hm q
  refine ⟨L, inferInstance, y, e, deg, ?_⟩
  rw [← mul_div_assoc, ← add_assoc, ← mul_add]
  refine (div_le_div_of_nonneg_right (hC L y) (Nat.cast_nonneg _)).trans ?_
  rw [add_div, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (hΦ K L _ S le deg aux_sym_4978) (by positivity))
    ((div_le_self (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)).trans
      (Nat.cast_le.2 (Finset.le_sup (Finset.mem_range_succ_iff.2 deg))))

end AuxNs4304

module
public import Proofs.NumberField.NumberFieldMvpolyPoly86

@[expose] public section

namespace AuxNs3019.AuxNs1893

open aux_sym_4157

private theorem aux_lem_3285 (F : Type) [Field F] [NumberField F] (q : ℚ) :
    ht (q : F) = Real.log (Height.mulHeight₁ q) := by
  rw [← eq_ratCast (algebraMap ℚ F) q, alg_hom_eq_of_number_field_lem_2, ht, Module.finrank_self, Nat.cast_one,
    div_one, Height.logHeight₁_eq_log_mulHeight₁]

theorem aux_lem_11452 : numberFieldDef_94 := by
  intro F _ _ q g
  have hpos : 0 < Height.mulHeight₁ q := zero_lt_one.trans_le (Height.one_le_mulHeight₁ q)
  rw [aux_lem_3285]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (Real.log_le_log hpos (AuxNs4904.aux_iff_lem_1679.mp h)).trans
      (Real.log_le_self (Nat.cast_nonneg g))
  · rw [AuxNs4904.aux_iff_lem_1679, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.log_le_iff_le_exp hpos] at h
    refine h.trans ?_
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) g

end AuxNs3019.AuxNs1893

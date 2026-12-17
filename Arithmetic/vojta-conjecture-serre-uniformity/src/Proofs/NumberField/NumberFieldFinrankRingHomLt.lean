import Proofs.NumberField.NumberFieldMvpolyPoly25

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781
open NumberField aux_sym_5167.aux_sym_349

variable {F : Type} [Field F] [NumberField F]

private theorem aux_lt_lem_598 (x : F) : 0 < max 1 (house x) :=
  lt_max_of_lt_left one_pos

private theorem aux_le_lem_6087 {u v : ℝ} (aux_sym_6589 : 0 ≤ v) :
    max 1 (u * v) ≤ max 1 u * max 1 v :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) aux_sym_6589 (zero_le_one.trans (le_max_left _ _)))

private theorem aux_le_lem_1580 (x y : 𝓞 F) : aux_sym_2211 (x * y) ≤ aux_sym_2211 x + aux_sym_2211 y := by
  unfold aux_sym_2211
  rw [← Real.log_mul (aux_lt_lem_598 _).ne' (aux_lt_lem_598 _).ne']
  refine Real.log_le_log (aux_lt_lem_598 _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans
    (aux_le_lem_6087 (house_nonneg _))

private theorem finrank_norm_le_lem_2 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

private theorem aux_le_lem_10065 (x : 𝓞 F) : aux_sym_4393 x ≤ aux_sym_2211 x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold aux_sym_4393 aux_sym_17 aux_sym_2211
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((finrank_norm_le_lem_2 x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem aux_sym_8249 : AuxNs2119 := fun _ _ _ x y => ⟨aux_le_lem_1580 x y, aux_le_lem_10065 x⟩

end aux_sym_5167.aux_sym_10058.AuxNs781

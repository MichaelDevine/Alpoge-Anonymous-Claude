import Proofs.PolynomialRings.PolynomialRingsNs232MvpolyPolyStruct156

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232
open NumberField Arithmetic2.WittSubspaceNs70

variable {F : Type} [Field F] [NumberField F]

private theorem core_arithmetic_le_lem_3054 (x : F) : 0 < max 1 (house x) :=
  lt_max_of_lt_left one_pos

private theorem witt_subspace_le_lem_774 {u v : ℝ} (core_arithmetic_eq_lem_15176 : 0 ≤ v) :
    max 1 (u * v) ≤ max 1 u * max 1 v :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) core_arithmetic_eq_lem_15176 (zero_le_one.trans (le_max_left _ _)))

private theorem polynomial_rings_le_lem_316 (x y : 𝓞 F) : logHeightFinrankDef_2 (x * y) ≤ logHeightFinrankDef_2 x + logHeightFinrankDef_2 y := by
  unfold logHeightFinrankDef_2
  rw [← Real.log_mul (core_arithmetic_le_lem_3054 _).ne' (core_arithmetic_le_lem_3054 _).ne']
  refine Real.log_le_log (core_arithmetic_le_lem_3054 _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans
    (witt_subspace_le_lem_774 (house_nonneg _))

private theorem finrank_abs_le_lem_4 (x : 𝓞 F) :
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

private theorem finrank_le_lem_330 (x : 𝓞 F) : logNorm x ≤ logHeightFinrankDef_2 x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm artinGaloisDef logHeightFinrankDef_2
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((finrank_abs_le_lem_4 x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem core_arithmetic_eq_lem_19088 : WittSubspaceNs340 := fun _ _ _ x y => ⟨polynomial_rings_le_lem_316 x y, finrank_le_lem_330 x⟩

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232

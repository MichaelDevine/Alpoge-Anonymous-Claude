import Proofs.WittSubspace.WittSubspaceNs908InfPlaceFinrank

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open NumberField

namespace WittSubspaceNs194

theorem log_le_lem_1324 (a : ℤ) : 0 ≤ artinGaloisDef a := Real.log_nonneg (le_max_left _ _)

theorem log_abs_le_lem_66 (a b : ℤ) : artinGaloisDef (a * b) ≤ artinGaloisDef a + artinGaloisDef b := by
  unfold artinGaloisDef
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  refine max_le (one_le_mul_of_one_le_of_one_le ha hb) ?_
  rw [Int.cast_mul, abs_mul]
  exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem finrank_abs_le_lem_6 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty (F →+* ℂ))
  have h := norm_norm_le_norm_mul_house_pow (x : F) σ
  have hcast : ((Algebra.norm ℤ x : ℤ) : ℝ) = ((Algebra.norm ℚ (x : F) : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]; push_cast; rfl
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  rw [hcast, ← Real.norm_eq_abs]
  calc ‖((Algebra.norm ℚ (x : F) : ℚ) : ℝ)‖ = ‖Algebra.norm ℚ (x : F)‖ := Rat.norm_cast_real _
    _ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) := h
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) := by
        exact mul_le_mul_of_nonneg_right (norm_embedding_le_house (x : F) σ)
          (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

end WittSubspaceNs194

open WittSubspaceNs194 in
theorem finrank_lt_lem_84 : InfPlaceFinrankLogStruct4 := by
  intro F _ _ x y
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine ⟨fun hx => one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe x)
      (RingOfIntegers.coe_ne_zero_iff.mpr hx), fun w => ?_, ?_, ?_, ?_, ?_⟩
  · rw [← w.norm_embedding_eq]
    exact norm_embedding_le_house _ _
  · obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun φ : F →+* ℂ => ‖φ (x : F)‖₊)
    refine ⟨InfinitePlace.mk φ, ?_⟩
    rw [InfinitePlace.apply, house_eq_sup', hφ, coe_nnnorm]
  · exact div_nonneg (log_le_lem_1324 _) hd.le
  · unfold logNorm Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 artinGaloisDef
    rw [div_le_iff₀ hd, mul_comm, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    refine max_le (one_le_pow₀ (le_max_left _ _)) ((finrank_abs_le_lem_6 x).trans ?_)
    exact pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _
  · unfold logNorm
    rw [map_mul, ← add_div]
    exact div_le_div_of_nonneg_right (log_abs_le_lem_66 _ _) hd.le

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

import Proofs.WittSubspace.WittSubspaceNs696Kappa3
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2
open _root_.NumberField Arithmetic2

theorem finrank_abs_le_of_inf_place_lem {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (w :
    InfinitePlace F) :
    |(Algebra.norm ℤ x : ℝ)| ≤ w (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) := by
  have h := norm_norm_le_norm_mul_house_pow (x : F) w.embedding
  rw [InfinitePlace.norm_embedding_eq, ← Rat.norm_cast_real, Real.norm_eq_abs,
    ← Algebra.coe_norm_int] at h
  simpa using h

theorem artin_galois_le_of_inf_place_lem_2 {F : Type} [Field F] [NumberField F] (x : F) (w : InfinitePlace F) :
    w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem witt_subspace_le_lem_650 : IsInfPlaceFinrankLogNeZeroPred := by
  intro d F _ _ hd x
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := hd ▸ Module.finrank_pos
  set H := max 1 (house (x : F)) with hH
  have h_le_hyp_1782 : 1 ≤ H := le_max_left _ _
  have h_step_hyp_45232 : house (x : F) ≤ H := le_max_right _ _
  have h_ne_zero_hyp_280 : 0 < H := lt_of_lt_of_le one_pos h_le_hyp_1782
  have hlh : WittSubspaceNs70.logHeightFinrankDef_2 x = Real.log H := rfl
  have key : ∀ w : InfinitePlace F, |(Algebra.norm ℤ x : ℝ)| ≤ w (x : F) * H ^ (d - 1) := by
    intro w
    refine (finrank_abs_le_of_inf_place_lem x w).trans ?_
    rw [hd]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (house_nonneg _) h_step_hyp_45232 _) (by positivity)
  refine ⟨?_, ?_⟩
  · obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hN : |(Algebra.norm ℤ x : ℝ)| ≤ H ^ d := by
      refine (key w).trans ?_
      have hw : w (x : F) ≤ H := (artin_galois_le_of_inf_place_lem_2 _ w).trans h_step_hyp_45232
      calc w (x : F) * H ^ (d - 1) ≤ H * H ^ (d - 1) :=
            mul_le_mul_of_nonneg_right hw (by positivity)
        _ = H ^ d := by rw [← pow_succ']; congr 1; omega
    have hmax : max 1 |(Algebra.norm ℤ x : ℝ)| ≤ H ^ d := max_le (one_le_pow₀ h_le_hyp_1782) hN
    unfold Arithmetic2.artinGaloisDef
    rw [hlh, ← Real.log_pow]
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  · intro hx w
    have hN1 : (1 : ℝ) ≤ |(Algebra.norm ℤ x : ℝ)| := by
      have coeff_ne_zero_of_val_lem : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
      exact_mod_cast Int.one_le_abs coeff_ne_zero_of_val_lem
    have hw0 : 0 < w (x : F) := by
      rw [InfinitePlace.pos_iff]
      exact_mod_cast hx
    have h1 : 1 ≤ w (x : F) * H ^ (d - 1) := hN1.trans (key w)
    have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (w (x : F)) + ((d - 1 : ℕ) : ℝ) * Real.log H := by
      rw [← Real.log_pow, ← Real.log_mul hw0.ne' (by positivity)]
      exact Real.log_nonneg h1
    rw [hlh]
    have hc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub core_arithmetic_eq_lem_3242, Nat.cast_one]
    rw [hc] at diff_on_diff_exists_lem_8
    linarith

end ExplicitBounds.WittSubspaceNs696

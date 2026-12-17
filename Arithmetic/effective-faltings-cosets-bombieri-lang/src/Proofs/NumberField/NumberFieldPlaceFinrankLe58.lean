module
public import Proofs.NumberField.NumberFieldPlaceMatrix23

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField aux_sym_5167

theorem finrank_norm_le_of_number_field_lem_14 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (w : InfinitePlace F) :
    |(Algebra.norm ℤ x : ℝ)| ≤ w (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) := by
  have h := norm_norm_le_norm_mul_house_pow (x : F) w.embedding
  rw [InfinitePlace.norm_embedding_eq, ← Rat.norm_cast_real, Real.norm_eq_abs,
    ← Algebra.coe_norm_int] at h
  simpa using h

theorem le_of_place_lem_76 {F : Type} [Field F] [NumberField F] (x : F) (w : InfinitePlace F) :
    w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem aux_lem_16338 : numberFieldPlaceFinrankDef_94 := by
  intro d F _ _ hd x
  have aux_sym_1538 : 1 ≤ d := hd ▸ Module.finrank_pos
  set H := max 1 (house (x : F)) with hH
  have h_step_6656 : 1 ≤ H := le_max_left _ _
  have h_step_39941 : house (x : F) ≤ H := le_max_right _ _
  have h_step_8519 : 0 < H := lt_of_lt_of_le one_pos h_step_6656
  have hlh : aux_sym_349.aux_sym_2211 x = Real.log H := rfl
  have key : ∀ w : InfinitePlace F, |(Algebra.norm ℤ x : ℝ)| ≤ w (x : F) * H ^ (d - 1) := by
    intro w
    refine (finrank_norm_le_of_number_field_lem_14 x w).trans ?_
    rw [hd]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (house_nonneg _) h_step_39941 _) (by positivity)
  refine ⟨?_, ?_⟩
  · obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hN : |(Algebra.norm ℤ x : ℝ)| ≤ H ^ d := by
      refine (key w).trans ?_
      have hw : w (x : F) ≤ H := (le_of_place_lem_76 _ w).trans h_step_39941
      calc w (x : F) * H ^ (d - 1) ≤ H * H ^ (d - 1) :=
            mul_le_mul_of_nonneg_right hw (by positivity)
        _ = H ^ d := by rw [← pow_succ']; congr 1; omega
    have hmax : max 1 |(Algebra.norm ℤ x : ℝ)| ≤ H ^ d := max_le (one_le_pow₀ h_step_6656) hN
    unfold aux_sym_17
    rw [hlh, ← Real.log_pow]
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  · intro hx w
    have hN1 : (1 : ℝ) ≤ |(Algebra.norm ℤ x : ℝ)| := by
      have aux_sym_8036 : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
      exact_mod_cast Int.one_le_abs aux_sym_8036
    have hw0 : 0 < w (x : F) := by
      rw [InfinitePlace.pos_iff]
      exact_mod_cast hx
    have h1 : 1 ≤ w (x : F) * H ^ (d - 1) := hN1.trans (key w)
    have aux_sym_5417 : 0 ≤ Real.log (w (x : F)) + ((d - 1 : ℕ) : ℝ) * Real.log H := by
      rw [← Real.log_pow, ← Real.log_mul hw0.ne' (by positivity)]
      exact Real.log_nonneg h1
    rw [hlh]
    have hc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub aux_sym_1538, Nat.cast_one]
    rw [hc] at aux_sym_5417
    linarith

end aux_sym_5167.AuxNs191.AuxNs380

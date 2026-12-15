import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearIff

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open IntermediateField
open scoped NNReal

namespace ArtinGaloisNs522

theorem artin_galois_lt_lem_576 {x : ℝ≥0} (h : matrixLinearDef_900 x = -1) : 1 < x := by
  by_contra hx
  have := Real.log_nonpos (NNReal.coe_nonneg x) (by exact_mod_cast not_lt.mp hx)
  unfold matrixLinearDef_900 at h
  linarith

theorem core_arithmetic_ne_zero_lem_18 {x : ℝ≥0} (h : matrixLinearDef_900 x = 1) : x < 1 := by
  by_contra hx
  have := Real.log_nonneg (by exact_mod_cast not_lt.mp hx : (1 : ℝ) ≤ x)
  unfold matrixLinearDef_900 at h
  linarith

theorem log_le_lem_40 (x : ℝ≥0) : matrixLinearDef_900 x⁻¹ = -matrixLinearDef_900 x := by
  simp [matrixLinearDef_900, Real.log_inv]

theorem core_arithmetic_eq_lem_9774 (cl : LinearRecurrenceNs64) {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (ht : CoreArithmeticValuesNs L t) :
    ∃ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap L Ω c) = 0) ∧ d t = 1 := by
  have := ht.char
  have : CharZero L⟮t⟯ := charZero_of_injective_algebraMap (algebraMap L L⟮t⟯).injective
  have := ht.alg
  let x : L⟮t⟯ := ⟨t, mem_adjoin_simple_self L t⟩
  have hx : Transcendental L x := fun h => ht.trans (h.algHom (IsScalarTower.toAlgHom L L⟮t⟯ Ω))
  have htop : adjoin L {x} = ⊤ := by
    apply lift_injective
    rw [lift_adjoin_simple, lift_top]
  obtain ⟨A, hA, hAx⟩ := cl.val_fld_4538 L L⟮t⟯ x hx htop 0 1
  obtain ⟨d, hd, -⟩ := cl.val_fld_6060 L⟮t⟯ Ω A
  refine ⟨d, fun c => ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply L L⟮t⟯ Ω, hd, hA]
    simp
  · have := hd x
    rw [hAx, map_one] at this
    exact this

theorem artin_galois_exists_lem_4 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (b : ArtinGaloisDefsNs6 L t) (c : L) :
    b.1 (algebraMap L Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

end ArtinGaloisNs522

open ArtinGaloisNs522 in
theorem artin_galois_eq_lem_308 : IsMatrixLinearEqPred668 := by
  intro cl ld L Ω _ _ _ t ht
  obtain ⟨d, h_finrank_le_hyp_120, hdt⟩ := core_arithmetic_eq_lem_9774 cl ht
  refine ⟨d, h_finrank_le_hyp_120, fun b => ?_⟩
  rcases b.2.2 with hinf | ⟨c₀, hc₀⟩
  · have hbt := artin_galois_lt_lem_576 hinf
    have matrix_linear_exists_lem_1318 : t ≠ 0 := fun h => by simp [h] at hbt
    have hbu : b.1 t⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hbt
    have h_step_hyp_36800 : ((-t) • d) t⁻¹ = t⁻¹ := by
      rw [Derivation.smul_apply, Derivation.leibniz_inv, hdt, smul_eq_mul, smul_eq_mul]
      field_simp
    have h_step_hyp_45498 : matrixLinearDef_900 (b.1 t⁻¹) = 1 := by
      rw [map_inv₀, log_le_lem_40, hinf]
      norm_num
    obtain ⟨diff_on_diff_exists_lem_8, hres⟩ := ld L Ω t ht b ((-t) • d) t⁻¹ (fun c => ⟨0, by simp [h_finrank_le_hyp_120]⟩)
      (inv_ne_zero matrix_linear_exists_lem_1318) hbu (by rw [h_step_hyp_36800])
    refine ⟨-t, diff_on_diff_exists_lem_8, fun c hc => ?_, fun τ ρ h => ⟨fun _ => h, fun c hc => ?_⟩⟩
    · obtain ⟨ρ, h1, h2⟩ := hres (fun c => by simp [h_finrank_le_hyp_120]) h_step_hyp_36800 c hc
      refine ⟨ρ, by rw [h1, h_step_hyp_45498, mul_one], ?_⟩
      simpa [Derivation.smul_apply] using h2
    · rw [Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt (artin_galois_exists_lem_4 b c) hbt), hinf] at hc
      norm_num at hc
  · have hbu := core_arithmetic_ne_zero_lem_18 hc₀
    have hu0 : t - algebraMap L Ω c₀ ≠ 0 := fun h => by simp [h, matrixLinearDef_900] at hc₀
    have h_step_hyp_36800 : ((t - algebraMap L Ω c₀) • d) (t - algebraMap L Ω c₀) = t - algebraMap L Ω c₀ := by
      rw [Derivation.smul_apply, map_sub, hdt, h_finrank_le_hyp_120, sub_zero, smul_eq_mul, mul_one]
    obtain ⟨diff_on_diff_exists_lem_8, hres⟩ := ld L Ω t ht b ((t - algebraMap L Ω c₀) • d) (t - algebraMap L Ω c₀)
      (fun c => ⟨0, by simp [h_finrank_le_hyp_120]⟩) hu0 hbu (by rw [h_step_hyp_36800])
    refine ⟨t - algebraMap L Ω c₀, diff_on_diff_exists_lem_8, fun c hc => ?_, fun τ ρ h => ⟨fun hinf => ?_, fun c hc => ?_⟩⟩
    · obtain ⟨ρ, h1, h2⟩ := hres (fun c => by simp [h_finrank_le_hyp_120]) h_step_hyp_36800 c hc
      refine ⟨ρ, by rw [h1, hc₀, mul_one], ?_⟩
      simpa [Derivation.smul_apply] using h2
    · have hle : b.1 t ≤ 1 := by
        calc b.1 t = b.1 ((t - algebraMap L Ω c₀) + algebraMap L Ω c₀) := by rw [sub_add_cancel]
          _ ≤ max (b.1 (t - algebraMap L Ω c₀)) (b.1 (algebraMap L Ω c₀)) := Valuation.map_add _ _ _
          _ ≤ 1 := max_le hbu.le (artin_galois_exists_lem_4 b c₀)
      exact absurd (artin_galois_lt_lem_576 hinf) (not_lt.mpr hle)
    · by_cases hcc : c = c₀
      · subst hcc
        exact h
      · exfalso
        have coeff_ne_zero_of_val_lem : c₀ - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hcc)
        have hsplit : t - algebraMap L Ω c = (t - algebraMap L Ω c₀) + algebraMap L Ω (c₀ - c) := by
          rw [map_sub]
          ring
        rw [hsplit, Valuation.map_add_eq_of_lt_right _ (by rw [b.2.1 _ coeff_ne_zero_of_val_lem]; exact hbu), b.2.1 _ coeff_ne_zero_of_val_lem] at hc
        simp [matrixLinearDef_900] at hc

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

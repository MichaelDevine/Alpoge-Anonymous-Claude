import Proofs.Derivation.DerivationMatrixDet33

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs253

open IntermediateField
open scoped NNReal

namespace IntermediateFieldValuationNs14

theorem lt_of_nnreal_lem_13 {x : ℝ≥0} (h : aux_sym_6360 x = -1) : 1 < x := by
  by_contra hx
  have := Real.log_nonpos (NNReal.coe_nonneg x) (by exact_mod_cast not_lt.mp hx)
  unfold aux_sym_6360 at h
  linarith

theorem of_nnreal_lem_7 {x : ℝ≥0} (h : aux_sym_6360 x = 1) : x < 1 := by
  by_contra hx
  have := Real.log_nonneg (by exact_mod_cast not_lt.mp hx : (1 : ℝ) ≤ x)
  unfold aux_sym_6360 at h
  linarith

theorem aux_eq_lem_503 (x : ℝ≥0) : aux_sym_6360 x⁻¹ = -aux_sym_6360 x := by
  simp [aux_sym_6360, Real.log_inv]

theorem derivation_lem_3 (cl : AuxNs2638) {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (ht : AuxNs311 L t) :
    ∃ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap L Ω c) = 0) ∧ d t = 1 := by
  have := ht.char
  have : CharZero L⟮t⟯ := charZero_of_injective_algebraMap (algebraMap L L⟮t⟯).injective
  have := ht.alg
  let x : L⟮t⟯ := ⟨t, mem_adjoin_simple_self L t⟩
  have hx : Transcendental L x := fun h => ht.trans (h.algHom (IsScalarTower.toAlgHom L L⟮t⟯ Ω))
  have htop : adjoin L {x} = ⊤ := by
    apply lift_injective
    rw [lift_adjoin_simple, lift_top]
  obtain ⟨A, hA, hAx⟩ := cl.fld_1995 L L⟮t⟯ x hx htop 0 1
  obtain ⟨d, hd, -⟩ := cl.fld_2684 L⟮t⟯ Ω A
  refine ⟨d, fun c => ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply L L⟮t⟯ Ω, hd, hA]
    simp
  · have := hd x
    rw [hAx, map_one] at this
    exact this

theorem alg_hom_le_lem {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (b : aux_sym_3292 L t) (c : L) :
    b.1 (algebraMap L Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

end IntermediateFieldValuationNs14

open IntermediateFieldValuationNs14 in
theorem aux_lem_1170 : auxDef_5102 := by
  intro cl ld L Ω _ _ _ t ht
  obtain ⟨d, h_step_40507, hdt⟩ := derivation_lem_3 cl ht
  refine ⟨d, h_step_40507, fun b => ?_⟩
  rcases b.2.2 with hinf | ⟨c₀, hc₀⟩
  · have hbt := lt_of_nnreal_lem_13 hinf
    have aux_sym_9449 : t ≠ 0 := fun h => by simp [h] at hbt
    have hbu : b.1 t⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hbt
    have h_step_32482 : ((-t) • d) t⁻¹ = t⁻¹ := by
      rw [Derivation.smul_apply, Derivation.leibniz_inv, hdt, smul_eq_mul, smul_eq_mul]
      field_simp
    have h_step_40160 : aux_sym_6360 (b.1 t⁻¹) = 1 := by
      rw [map_inv₀, aux_eq_lem_503, hinf]
      norm_num
    obtain ⟨aux_sym_5417, hres⟩ := ld L Ω t ht b ((-t) • d) t⁻¹ (fun c => ⟨0, by simp [h_step_40507]⟩)
      (inv_ne_zero aux_sym_9449) hbu (by rw [h_step_32482])
    refine ⟨-t, aux_sym_5417, fun c hc => ?_, fun τ ρ h => ⟨fun _ => h, fun c hc => ?_⟩⟩
    · obtain ⟨ρ, h1, h2⟩ := hres (fun c => by simp [h_step_40507]) h_step_32482 c hc
      refine ⟨ρ, by rw [h1, h_step_40160, mul_one], ?_⟩
      simpa [Derivation.smul_apply] using h2
    · rw [Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt (alg_hom_le_lem b c) hbt), hinf] at hc
      norm_num at hc
  · have hbu := of_nnreal_lem_7 hc₀
    have hu0 : t - algebraMap L Ω c₀ ≠ 0 := fun h => by simp [h, aux_sym_6360] at hc₀
    have h_step_32482 : ((t - algebraMap L Ω c₀) • d) (t - algebraMap L Ω c₀) = t - algebraMap L Ω c₀ := by
      rw [Derivation.smul_apply, map_sub, hdt, h_step_40507, sub_zero, smul_eq_mul, mul_one]
    obtain ⟨aux_sym_5417, hres⟩ := ld L Ω t ht b ((t - algebraMap L Ω c₀) • d) (t - algebraMap L Ω c₀)
      (fun c => ⟨0, by simp [h_step_40507]⟩) hu0 hbu (by rw [h_step_32482])
    refine ⟨t - algebraMap L Ω c₀, aux_sym_5417, fun c hc => ?_, fun τ ρ h => ⟨fun hinf => ?_, fun c hc => ?_⟩⟩
    · obtain ⟨ρ, h1, h2⟩ := hres (fun c => by simp [h_step_40507]) h_step_32482 c hc
      refine ⟨ρ, by rw [h1, hc₀, mul_one], ?_⟩
      simpa [Derivation.smul_apply] using h2
    · have hle : b.1 t ≤ 1 := by
        calc b.1 t = b.1 ((t - algebraMap L Ω c₀) + algebraMap L Ω c₀) := by rw [sub_add_cancel]
          _ ≤ max (b.1 (t - algebraMap L Ω c₀)) (b.1 (algebraMap L Ω c₀)) := Valuation.map_add _ _ _
          _ ≤ 1 := max_le hbu.le (alg_hom_le_lem b c₀)
      exact absurd (lt_of_nnreal_lem_13 hinf) (not_lt.mpr hle)
    · by_cases hcc : c = c₀
      · subst hcc
        exact h
      · exfalso
        have aux_sym_8036 : c₀ - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hcc)
        have hsplit : t - algebraMap L Ω c = (t - algebraMap L Ω c₀) + algebraMap L Ω (c₀ - c) := by
          rw [map_sub]
          ring
        rw [hsplit, Valuation.map_add_eq_of_lt_right _ (by rw [b.2.1 _ aux_sym_8036]; exact hbu), b.2.1 _ aux_sym_8036] at hc
        simp [aux_sym_6360] at hc

end aux_sym_5167.AuxNs6291.AuxNs253

module

public import Proofs.WittSubspace.ConductorCountAbelianHeightsNs274

@[expose] public section

namespace Corollaries.ConductorCount

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private noncomputable def abelianHeightsDef_736 (w : ℤ_[p]ˣ) : VariableChange ℤ_[p] := ⟨w⁻¹, 0, 0, 0⟩

private theorem abelian_heights_prop_lem_380 (W : WeierstrassCurve ℤ_[p]) (w : ℤ_[p]ˣ) (κ : AbelianHeightsNs354)
    (h : IsAbsEqZeroPred26 W κ) : IsAbsEqZeroPred26 (abelianHeightsDef_736 w • W) κ := by
  have hd : cubicDisc (abelianHeightsDef_736 w • W) = (w : ℤ_[p]) ^ 12 * cubicDisc W := by
    simp only [cubicDisc, abelianHeightsDef_736, variableChange_a₂, variableChange_a₄, variableChange_a₆]
    simp
    ring
  have hq : (abelianHeightsDef_736 w • W).a₄ ^ 2 - 4 * (abelianHeightsDef_736 w • W).a₂ * (abelianHeightsDef_736 w • W).a₆ =
      (w : ℤ_[p]) ^ 8 * (W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) := by
    simp only [abelianHeightsDef_736, variableChange_a₂, variableChange_a₄, variableChange_a₆]
    simp
    ring
  rcases κ with n | _ | _ | _ | _ | n | _ | _ | _ <;>
  simp_all [IsAbsEqZeroPred26, HasCoefficientOrders, HasCuspAtOrigin, HasStarOrders, SatisfiesStarCondition,
    abelianHeightsDef_736, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, variableChange_b₂, variableChange_b₆, variableChange_b₈,
    variableChange_c₄, variableChange_Δ]


private theorem val_eq_of_norm_lem (hT : IsPrimeEqPred36)
    {W W' : WeierstrassCurve ℤ_[p]} {κ κ' : AbelianHeightsNs354} (D : VariableChange ℚ_[p])
    (hD : D • W.baseChange ℚ_[p] = W'.baseChange ℚ_[p]) (hu : ‖(D.u : ℚ_[p])‖ ≤ 1)
    (hΔ : W'.Δ ≠ 0) (hW : IsAbsEqZeroPred26 W κ) (hW' : IsAbsEqZeroPred26 W' κ') :
    κ = κ' ∧ W.Δ.valuation = W'.Δ.valuation := by
  set v : ℤ_[p] := ⟨D.u, hu⟩ with core_arithmetic_eq_lem_15176
  have h_ideal_eq_hyp_44 : (v : ℚ_[p]) = D.u := rfl
  set W'' : WeierstrassCurve ℤ_[p] :=
    ⟨v * W'.a₁, v ^ 2 * W'.a₂, v ^ 3 * W'.a₃, v ^ 4 * W'.a₄, v ^ 6 * W'.a₆⟩ with h_step_hyp_40918
  set S : VariableChange ℚ_[p] := ⟨D.u⁻¹, 0, 0, 0⟩ with hS
  have h_step_hyp_56438 : (S * D) • W.baseChange ℚ_[p] = W''.baseChange ℚ_[p] := by
    rw [mul_smul, hD]
    ext <;> simp [hS, h_step_hyp_40918, h_ideal_eq_hyp_44, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆]
  have h_step_hyp_52776 : algebraMap ℤ_[p] ℚ_[p] ((1 : ℤ_[p]ˣ) : ℤ_[p]) = (S * D).u := by
    simp [hS, VariableChange.mul_def]
  have : IsIntegral ℤ_[p] (W.baseChange ℚ_[p]) := ⟨⟨W, rfl⟩⟩
  have : IsIntegral ℤ_[p] (W''.baseChange ℚ_[p]) := ⟨⟨W'', rfl⟩⟩
  obtain ⟨r, hr⟩ := r_integral_of_u_integral h_step_hyp_56438 h_step_hyp_52776
  obtain ⟨s, hs⟩ := s_integral_of_u_integral h_step_hyp_56438 h_step_hyp_52776
  obtain ⟨t, ht⟩ := t_integral_of_u_integral h_step_hyp_56438 h_step_hyp_52776
  have h_log_le_hyp_870 : W'' = (⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W := by
    refine WeierstrassCurve.map_injective (IsFractionRing.injective ℤ_[p] ℚ_[p]) ?_
    beta_reduce
    rw [← map_variableChange]
    refine h_step_hyp_56438.symm.trans ?_
    congr 1
    ext
    · rw [← h_step_hyp_52776]
      simp [VariableChange.map]
    all_goals simp [VariableChange.map, hr, hs, ht]
  have h_le_hyp_5486 : AbelianHeightsNs274 W W'' := ⟨r, s, t, h_log_le_hyp_870⟩
  have h_ne_zero_hyp_420 : W.Δ = W''.Δ := by simp [h_log_le_hyp_870, variableChange_Δ]
  by_cases hp : (p : ℤ_[p]) ∣ v
  · refine absurd ?_ (hT p W W'' κ h_le_hyp_5486 hW).2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [h_step_hyp_40918]
    · simpa using hp.mul_right W'.a₁
    all_goals exact (pow_dvd_pow_of_dvd hp _).mul_right _
  · obtain ⟨w, hw⟩ : IsUnit v :=
      PadicInt.isUnit_iff.mpr (le_antisymm v.norm_le_one
        (not_lt.mp fun h => hp ((PadicInt.norm_lt_one_iff_dvd v).mp h)))
    have mvpoly_poly_supp_mem_lem_114 : W'' = abelianHeightsDef_736 w • W' := by
      ext <;> simp [abelianHeightsDef_736, h_step_hyp_40918, hw, variableChange_a₁, variableChange_a₂,
        variableChange_a₃, variableChange_a₄, variableChange_a₆]
    refine ⟨(hT p W W'' κ h_le_hyp_5486 hW).1 κ' (mvpoly_poly_supp_mem_lem_114 ▸ abelian_heights_prop_lem_380 W' w κ' hW'), ?_⟩
    have hw0 : (w : ℤ_[p]).valuation = 0 := by
      have h := PadicInt.valuation_mul w.ne_zero w⁻¹.ne_zero
      rw [Units.mul_inv, PadicInt.valuation_one] at h
      omega
    rw [h_ne_zero_hyp_420, mvpoly_poly_supp_mem_lem_114, variableChange_Δ]
    simp only [abelianHeightsDef_736, inv_inv]
    rw [PadicInt.valuation_mul (pow_ne_zero _ w.ne_zero) hΔ, PadicInt.valuation_pow, hw0]
    simp

theorem abelian_heights_eq_lem_3046 : IsWittSubspaceEqPred30 := by
  intro hT p _ E hE W W' κ κ' ⟨C, hC⟩ ⟨C', hC'⟩ hW hW'
  have hD : (C' * C⁻¹) • W.baseChange ℚ_[p] = W'.baseChange ℚ_[p] := by
    rw [← hC, mul_smul, inv_smul_smul, hC']
  have hΔ : ∀ {V : WeierstrassCurve ℤ_[p]} {B : VariableChange ℚ_[p]},
      B • E = V.baseChange ℚ_[p] → V.Δ ≠ 0 := by
    intro V B hB h0
    have h := congr_arg WeierstrassCurve.Δ hB
    simp [WeierstrassCurve.baseChange, variableChange_Δ, map_Δ, h0, hE] at h
  set D := C' * C⁻¹ with h_step_hyp_8570
  rcases le_or_gt ‖(D.u : ℚ_[p])‖ 1 with hu | hu
  · exact val_eq_of_norm_lem hT D hD hu (hΔ hC') hW hW'
  · have hu' : ‖(D⁻¹.u : ℚ_[p])‖ ≤ 1 := by
      change ‖((D.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ 1
      rw [Units.val_inv_eq_inv_val, norm_inv]
      exact inv_le_one_of_one_le₀ hu.le
    have h := val_eq_of_norm_lem hT D⁻¹ (by rw [← hD, inv_smul_smul]) hu' (hΔ hC) hW' hW
    exact ⟨h.1.symm, h.2.symm⟩

end Corollaries.ConductorCount

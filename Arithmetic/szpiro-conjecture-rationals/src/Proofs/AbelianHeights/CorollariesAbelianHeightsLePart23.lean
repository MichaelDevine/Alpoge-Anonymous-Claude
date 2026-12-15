module
public import Proofs.WittSubspace.CorollariesWittSubspaceExistsPart2

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem abelian_heights_le_lem_376 {M N : ℕ} {s S : ℝ} (hM : 1 ≤ M) (hNM : N ∣ M)
    (hMN : M ∣ 2 ^ 12 * 3 ^ 3 * N) (hs : 0 ≤ s) (hsS : s ≤ S) :
    (M : ℝ) ^ s ≤ ((2 : ℝ) ^ 12 * 3 ^ 3) ^ S * (N : ℝ) ^ s := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by
    rw [h, zero_dvd_iff] at hNM
    omega
  have hle : M ≤ 2 ^ 12 * 3 ^ 3 * N := Nat.le_of_dvd (by positivity) hMN
  have h_le_hyp_16 : (M : ℝ) ≤ (2 : ℝ) ^ 12 * 3 ^ 3 * N := by exact_mod_cast hle
  calc (M : ℝ) ^ s ≤ ((2 : ℝ) ^ 12 * 3 ^ 3 * N) ^ s := rpow_le_rpow (Nat.cast_nonneg _) h_le_hyp_16 hs
    _ = ((2 : ℝ) ^ 12 * 3 ^ 3) ^ s * (N : ℝ) ^ s := mul_rpow (by positivity) (Nat.cast_nonneg _)
    _ ≤ ((2 : ℝ) ^ 12 * 3 ^ 3) ^ S * (N : ℝ) ^ s :=
      mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le (by norm_num) hsS)
        (rpow_nonneg (Nat.cast_nonneg _) _)

private theorem abelian_heights_exists_lem_156 (hU : IsAbelianHeightsExistsPred252) (hE : AbelianHeightsNs170)
    (hF : IsWittSubspaceNeZeroPred50) (hC : IsAbelianHeightsNeZeroPred66) (hL : IsWittSubspaceNeZeroPred36) (hMod : IsWittSubspaceExistsPred216)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W) :
    ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2), IsAbelianHeightsPropPred32 W L f ∧
      IsMatrixLinearExistsPred600 f ∧ abelianHeightsDef_422 W ∣ M ∧ M ∣ 2 ^ 12 * 3 ^ 3 * abelianHeightsDef_422 W := by
  have h_ne_zero_hyp_1198 : (W.baseChange ℚ).Δ ≠ 0 := by
    simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using hΔ
  have h_step_hyp_33052 : (W.map (Int.castRingHom ℂ)).Δ ≠ 0 := by
    simpa [WeierstrassCurve.map_Δ] using hΔ
  obtain ⟨M, f, hM, hf, hfr⟩ := hMod _ h_ne_zero_hyp_1198
  obtain ⟨L, h_step_hyp_31524⟩ := hU _ h_step_hyp_33052
  have ha := hE W hΔ hW
  have h_eq_hyp_4524 := hF M f _ hM hf (by rw [ha.2.1]; exact one_ne_zero) hfr
  exact ⟨L, M, f, ⟨hΔ, hW, h_step_hyp_31524, hM, hf⟩, hfr, hC W M f _ hΔ ha hf, hL W _ M hΔ ha h_eq_hyp_4524⟩

theorem abelian_heights_eq_lem_3150 : IsWittSubspaceEqPred1276 := by
  intro hU hE hF hC hL _ _ h_step_hyp_31798 h_step_hyp_54644 hMod
  refine ⟨fun δ hδ => ?_, fun r k δ hδ => ?_⟩
  · obtain ⟨C, hC'⟩ := h_step_hyp_31798 δ hδ
    refine ⟨C * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ (2 + δ), fun W hΔ hW => ?_⟩
    obtain ⟨L, M, f, hD, -, hNM, hMN⟩ := abelian_heights_exists_lem_156 hU hE hF hC hL hMod W hΔ hW
    obtain ⟨c, D, hc, hP, IsPolyCoeffNatDegLePred6, h_prod_le_hyp_10⟩ := hC' W L M f hD
    refine ⟨L, M, f, c, D, hD, hNM, hMN, hc, hP, IsPolyCoeffNatDegLePred6, ?_⟩
    have deriv_coeff_nat_deg_le_lem_6 := abelian_heights_le_lem_376 (s := 2 + δ) hD.2.2.2.1 hNM hMN (by positivity) le_rfl
    have h_lt_hyp_2154 : 0 < (M : ℝ) ^ (2 + δ) := rpow_pos_of_pos (Nat.cast_pos.mpr hD.2.2.2.1) _
    have val_fld_5594 : 0 ≤ C := by
      by_contra h
      have hneg : C * (M : ℝ) ^ (2 + δ) < 0 := mul_neg_of_neg_of_pos (not_le.mp h) h_lt_hyp_2154
      linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
    calc (D : ℝ) ≤ C * (M : ℝ) ^ (2 + δ) := h_prod_le_hyp_10
      _ ≤ C * (((2 : ℝ) ^ 12 * 3 ^ 3) ^ (2 + δ) * (abelianHeightsDef_422 W : ℝ) ^ (2 + δ)) :=
        mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 val_fld_5594
      _ = C * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ (2 + δ) * (abelianHeightsDef_422 W : ℝ) ^ (2 + δ) := by ring
  · obtain ⟨C, hC'⟩ := h_step_hyp_54644 r k δ hδ
    refine ⟨C * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ (3 / 4 + δ), fun W G θ hΔ hW hG hθ P hP => ?_⟩
    obtain ⟨L, M, f, hD, hfr, hNM, hMN⟩ := abelian_heights_exists_lem_156 hU hE hF hC hL hMod W hΔ hW
    have hadm : MatrixLinearNs106 f G θ := hθ.elim (fun h => Or.inr ⟨h, hfr⟩) Or.inl
    have hB := hC' W L M f G θ hD hG hadm P hP
    have h_ne_zero_hyp_2022 : 0 ≤ θ := by
      rcases hθ with h | h
      · rw [h]; norm_num
      · rw [h.1]
    have h_le_hyp_10488 : θ ≤ 1 / 4 := by
      rcases hθ with h | h
      · rw [h]
      · rw [h.1]; norm_num
    have deriv_coeff_nat_deg_le_lem_6 := abelian_heights_le_lem_376 (s := 1 / 2 + θ + δ) (S := 3 / 4 + δ) hD.2.2.2.1 hNM hMN
      (by linarith) (by linarith)
    have h_lt_hyp_2154 : 0 < (M : ℝ) ^ (1 / 2 + θ + δ) :=
      rpow_pos_of_pos (Nat.cast_pos.mpr hD.2.2.2.1) _
    by_cases hCX : 0 ≤ C * (IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P)
    · calc ‖iteratedDeriv r G 1‖ / r.factorial * (cardDef_30 (W.baseChange ℚ) : ℝ) ^ 2
          ≤ C * (M : ℝ) ^ (1 / 2 + θ + δ) * IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) *
              core_arithmetic_eq_lem_88 (W.baseChange ℚ) P := hB
        _ = C * (IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P) *
              (M : ℝ) ^ (1 / 2 + θ + δ) := by ring
        _ ≤ C * (IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P) *
              (((2 : ℝ) ^ 12 * 3 ^ 3) ^ (3 / 4 + δ) * (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + θ + δ)) :=
          mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 hCX
        _ = C * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ (3 / 4 + δ) * (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + θ + δ) *
              IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P := by ring
    · exfalso
      have hQ : 0 ≤ ‖iteratedDeriv r G 1‖ / r.factorial *
          (cardDef_30 (W.baseChange ℚ) : ℝ) ^ 2 := by positivity
      have hneg : C * (IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P) *
          (M : ℝ) ^ (1 / 2 + θ + δ) < 0 := mul_neg_of_neg_of_pos (not_le.mp hCX) h_lt_hyp_2154
      have heq : C * (M : ℝ) ^ (1 / 2 + θ + δ) * IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) *
          core_arithmetic_eq_lem_88 (W.baseChange ℚ) P = C * (IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) *
            core_arithmetic_eq_lem_88 (W.baseChange ℚ) P) * (M : ℝ) ^ (1 / 2 + θ + δ) := by ring
      linarith

end Corollaries

module
public import Proofs.MatrixLinear.CorollariesMatrixLinear880

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem abelian_heights_le_lem_376 {M N : ℕ} {s S : ℝ} (hM : 1 ≤ M) (hNM : N ∣ M)
    (hMN : M ∣ 2 ^ 12 * 3 ^ 3 * N) (hs : 0 ≤ s) (hsS : s ≤ S) :
    (M : ℝ) ^ s ≤ ((2 : ℝ) ^ 12 * 3 ^ 3) ^ S * (N : ℝ) ^ s := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, zero_dvd_iff] at hNM
      omega
    · exact h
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

private theorem abelian_heights_le_lem_28 (n : ℕ) : 0 ≤ 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem abelian_heights_eq_lem_1512 : IsMatrixLinearEqPred1278 := by
  intro D S hU hE hF hC hL h_step_hyp_31798 h_step_hyp_54644 hMod
  refine ⟨fun n W hΔ hW => ?_, fun r k n W G θ hΔ hW hG hθ P hP => ?_⟩
  · obtain ⟨-, hδ1⟩ := abelian_heights_le_lem_28 n
    obtain ⟨L, M, f, hD, -, hNM, hMN⟩ := abelian_heights_exists_lem_156 hU hE hF hC hL hMod W hΔ hW
    obtain ⟨c, d, hc, hP, IsPolyCoeffNatDegLePred6, h_prod_le_hyp_10⟩ := h_step_hyp_31798 n W L M f hD
    refine ⟨L, M, f, c, d, hD, hNM, hMN, hc, hP, IsPolyCoeffNatDegLePred6, ?_⟩
    have deriv_coeff_nat_deg_le_lem_6 := abelian_heights_le_lem_376 (s := 2 + 1 / ((n : ℝ) + 1)) (S := 3) hD.2.2.2.1 hNM hMN
      (by positivity) (by linarith)
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast] at deriv_coeff_nat_deg_le_lem_6
    have hD0 : (0 : ℝ) ≤ D n := Nat.cast_nonneg _
    calc (d : ℝ) ≤ D n * (M : ℝ) ^ (2 + 1 / ((n : ℝ) + 1)) := h_prod_le_hyp_10
      _ ≤ D n * (((2 : ℝ) ^ 12 * 3 ^ 3) ^ 3 *
            (abelianHeightsDef_422 W : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 hD0
      _ = (matrixLinearDef_1250 D n : ℝ) *
            (abelianHeightsDef_422 W : ℝ) ^ (2 + 1 / ((n : ℝ) + 1)) := by
        simp only [matrixLinearDef_1250]
        push_cast
        ring
  · obtain ⟨prop_fld_1244, hδ1⟩ := abelian_heights_le_lem_28 n
    obtain ⟨L, M, f, hD, hfr, hNM, hMN⟩ := abelian_heights_exists_lem_156 hU hE hF hC hL hMod W hΔ hW
    have hadm : MatrixLinearNs106 f G θ := hθ.elim (fun h => Or.inr ⟨h, hfr⟩) Or.inl
    have hB := h_step_hyp_54644 r k n W L M f G θ hD hG hadm P hP
    have h_ne_zero_hyp_2022 : 0 ≤ θ := by
      rcases hθ with h | h
      · rw [h]; norm_num
      · rw [h.1]
    have h_le_hyp_10488 : θ ≤ 1 / 4 := by
      rcases hθ with h | h
      · rw [h]
      · rw [h.1]; norm_num
    set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
    have deriv_coeff_nat_deg_le_lem_6 := abelian_heights_le_lem_376 (s := 1 / 2 + θ + δ) (S := 2) hD.2.2.2.1 hNM hMN
      (by linarith) (by linarith)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast] at deriv_coeff_nat_deg_le_lem_6
    have h_lt_hyp_2154 : 0 < (M : ℝ) ^ (1 / 2 + θ + δ) :=
      rpow_pos_of_pos (Nat.cast_pos.mpr hD.2.2.2.1) _
    have hQ : 0 ≤ ‖iteratedDeriv r G 1‖ / r.factorial *
        (cardDef_30 (W.baseChange ℚ) : ℝ) ^ 2 := by positivity
    set X : ℝ := IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P with hX
    have hconst : (matrixLinearDef_1574 S r k n : ℝ) = S r k n * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ 2 := by
      simp only [matrixLinearDef_1574]
      push_cast
      ring
    rw [hconst]
    by_cases hCX : 0 ≤ (S r k n : ℝ) * X
    · calc ‖iteratedDeriv r G 1‖ / r.factorial * (cardDef_30 (W.baseChange ℚ) : ℝ) ^ 2
          ≤ S r k n * (M : ℝ) ^ (1 / 2 + θ + δ) * IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) *
              core_arithmetic_eq_lem_88 (W.baseChange ℚ) P := hB
        _ = S r k n * X * (M : ℝ) ^ (1 / 2 + θ + δ) := by rw [hX]; ring
        _ ≤ S r k n * X * (((2 : ℝ) ^ 12 * 3 ^ 3) ^ 2 * (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + θ + δ)) :=
          mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 hCX
        _ = S r k n * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ 2 * (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + θ + δ) *
              IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P := by
          rw [hX]; ring
    · exfalso
      have hneg : (S r k n : ℝ) * X * (M : ℝ) ^ (1 / 2 + θ + δ) < 0 :=
        mul_neg_of_neg_of_pos (not_le.mp hCX) h_lt_hyp_2154
      have heq : (S r k n : ℝ) * (M : ℝ) ^ (1 / 2 + θ + δ) *
          IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P =
            S r k n * X * (M : ℝ) ^ (1 / 2 + θ + δ) := by
        rw [hX]; ring
      linarith

end Corollaries

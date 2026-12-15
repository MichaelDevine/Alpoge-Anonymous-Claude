module
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyEqPart3
public import Proofs.ArtinGalois.LogCotangentDiscrFinrankAbs

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Module Arithmetic2.V.EffectiveForm

theorem core_arithmetic_eq_lem_18610 : IsPolynomialRingsEqPred740 := by
  intro Γ Γ' matrix_eq_zero_lem_168 hL g k _ _ θ r ι ι' _ ρ hρ ω G mvpoly_poly_submodule_exists_lem_6 polynomial_rings_eq_lem_148 h_step_hyp_17138 h_eq_hyp_9320 K _ _ o ζ hgen σ hσ log_height_finrank_log_le_lem_8 F E _ _ _ _ _ _ _ _ N
  have hΓ : CoreArithmeticNs3170 Γ := matrix_eq_zero_lem_168.1
  have hr : r + 1 ≤ g := h_step_hyp_17138.2.2.2.1
  set d := finrank ℚ F with h_abs_hyp_130
  set CoreArithmeticNs3878 := (discr F).natAbs with h_step_hyp_37460
  have hd : d ≤ CoreArithmeticNs3878 := discr_finrank_abs_le_lem_10 F
  have h_exists_hyp_264 : 1 ≤ CoreArithmeticNs3878 := le_trans (Module.finrank_pos (R := ℚ) (M := F)) hd
  obtain ⟨s, hs, hon, hmem⟩ := card_exists_lem_42 hΓ G σ (a := Γ g) (hr.trans (hΓ.core_arithmetic_le_lem_262 1 g)) F E
    (Γ g * d) (3 ^ (Γ g * N) * (3 * CoreArithmeticNs3878) ^ Γ (g + d))
  refine ⟨s, hs.trans ?_, hon, fun z P hP h_step_hyp_23300 hN => ?_⟩
  · set b := g + N + CoreArithmeticNs3878
    have hg : g ≤ Γ^[0] b := by show g ≤ b; omega
    have h1 : Γ g ≤ Γ^[1] b := hΓ.abelian_heights_le_lem_2 hg
    have h_step_hyp_48100 : Γ^[9] (Γ g) ≤ Γ^[10] b := hΓ.core_arithmetic_le_lem_6198 9 h1
    have h3 : 3 ≤ Γ^[2] b := le_trans (by norm_num) (hΓ.core_arithmetic_le_lem_2840 b)
    have hD : Γ g * d ≤ Γ^[2] b := hΓ.tensor_liouville_le_lem_8 h1 (hΓ.up (show d ≤ Γ^[0] b by show d ≤ b; omega) (by norm_num))
    have h_le_hyp_7400 : Γ g * N ≤ Γ^[2] b := hΓ.tensor_liouville_le_lem_8 h1 (hΓ.up (show N ≤ Γ^[0] b by show N ≤ b; omega) (by norm_num))
    have hp1 : 3 ^ (Γ g * N) ≤ Γ^[3] b := hΓ.artin_galois_le_of_nat_deg_lem h3 h_le_hyp_7400
    have h3D : 3 * CoreArithmeticNs3878 ≤ Γ^[3] b := hΓ.tensor_liouville_le_lem_8 h3 (hΓ.up (show CoreArithmeticNs3878 ≤ Γ^[0] b by show CoreArithmeticNs3878 ≤ b; omega) (by norm_num))
    have hgd : Γ (g + d) ≤ Γ^[1] b := hΓ.abelian_heights_le_lem_2 (show g + d ≤ Γ^[0] b by show g + d ≤ b; omega)
    have hp2 : (3 * CoreArithmeticNs3878) ^ Γ (g + d) ≤ Γ^[4] b := hΓ.artin_galois_le_of_nat_deg_lem h3D (hΓ.up hgd (by norm_num))
    have hB : 3 ^ (Γ g * N) * (3 * CoreArithmeticNs3878) ^ Γ (g + d) ≤ Γ^[5] b := hΓ.tensor_liouville_le_lem_8 (hΓ.up hp1 (by norm_num)) hp2
    have h_step_hyp_40508 : Γ g * d + 3 ^ (Γ g * N) * (3 * CoreArithmeticNs3878) ^ Γ (g + d) ≤ Γ^[6] b :=
      hΓ.log_le_lem_14 (hΓ.up hD (by norm_num)) hB
    have hS := hΓ.core_arithmetic_le_lem_6198 9 h_step_hyp_40508
    have deriv_coeff_nat_deg_le_lem_6 : Γ^[9] (Γ g * d + 3 ^ (Γ g * N) * (3 * CoreArithmeticNs3878) ^ Γ (g + d)) ^ (r + 1) ≤ Γ^[16] b :=
      hΓ.artin_galois_le_of_nat_deg_lem hS (hΓ.up (show r + 1 ≤ Γ^[0] b by show r + 1 ≤ b; omega) (by norm_num))
    exact (matrix_eq_zero_lem_168.lift (i := 0)).le (hΓ.tensor_liouville_le_lem_8 (hΓ.up h_step_hyp_48100 (by norm_num)) deriv_coeff_nat_deg_le_lem_6) (by norm_num)
  · obtain ⟨H, Q, F', hF', y, hH, hQ, hPQ, h_step_hyp_342, IsPolyCoeffNatDegLePred6, h_eq_hyp_7622⟩ :=
      hL g k θ r ι ι' ρ hρ ω G mvpoly_poly_submodule_exists_lem_6 polynomial_rings_eq_lem_148 h_step_hyp_17138 h_eq_hyp_9320 K o ζ hgen σ hσ log_height_finrank_log_le_lem_8 F E z P hP h_step_hyp_23300
    refine ⟨(Q, H), hmem H Q F' hF' y hH hQ h_step_hyp_342 ?_ ?_, hPQ⟩
    · rw [← Module.finrank_mul_finrank ℚ F F', mul_comm]
      exact Nat.mul_le_mul_right _ IsPolyCoeffNatDegLePred6
    · refine artin_galois_le_of_log_height_log_lem y h_exists_hyp_264 (x := Γ g * ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z) ?_ ?_
      · have : (0 : ℝ) ≤ Γ g := Nat.cast_nonneg _
        push_cast
        exact mul_le_mul_of_nonneg_left hN this
      · have h2 : |(discr F : ℝ)| = (CoreArithmeticNs3878 : ℝ) := by
          rw [h_step_hyp_37460, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        simpa [wittSubspaceDef_390, h2] using h_eq_hyp_7622

end Corollaries.LogCotangent

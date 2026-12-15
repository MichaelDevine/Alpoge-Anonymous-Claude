module
public import Proofs.AbelianHeights.CorollariesCardZmod

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace AbelianHeightsNs560

theorem witt_subspace_le_lem_614 {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 ≤ x → log (2 * x) ^ 2 ≤ K * x ^ ε := by
  refine ⟨2 ^ ε * (2 / ε) ^ 2, by positivity, fun x hx => ?_⟩
  have h_step_hyp_60530 : 0 < 2 * x := by linarith
  have diff_on_diff_exists_lem_8 : 0 ≤ log (2 * x) := Real.log_nonneg (by linarith)
  have h := Real.log_le_rpow_div h_step_hyp_60530.le (half_pos hε)
  have hsq : ((2 * x) ^ (ε / 2)) ^ 2 = 2 ^ ε * x ^ ε := by
    rw [sq, ← Real.rpow_add h_step_hyp_60530, add_halves, Real.mul_rpow (by norm_num) (by linarith)]
  calc log (2 * x) ^ 2 ≤ ((2 * x) ^ (ε / 2) / (ε / 2)) ^ 2 := pow_le_pow_left₀ diff_on_diff_exists_lem_8 h 2
    _ = 2 ^ ε * (2 / ε) ^ 2 * x ^ ε := by
      rw [div_pow, hsq]
      field_simp

theorem abelian_heights_lt_lem_64 {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) :
    0 < normDef (W.map (Int.castRingHom ℂ)) := by
  unfold normDef
  rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
  by_contra h
  have h_eq_hyp_1048 : W.c₄ = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    have h0 : 0 < ‖(Int.castRingHom ℂ) W.c₄‖ := norm_pos_iff.mpr (by simpa using coeff_ne_zero_of_val_lem)
    exact h ((pow_pos h0 3).trans_le (le_max_left _ _))
  have h_ne_zero_hyp_922 : W.c₆ = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    have h0 : 0 < ‖(Int.castRingHom ℂ) W.c₆‖ := norm_pos_iff.mpr (by simpa using coeff_ne_zero_of_val_lem)
    exact h ((pow_pos h0 2).trans_le (le_max_right _ _))
  have hrel := W.c_relation
  rw [h_eq_hyp_1048, h_ne_zero_hyp_922] at hrel
  apply hΔ
  omega

theorem abs_le_lem_594 (W : WeierstrassCurve ℤ) :
    normDef (W.map (Int.castRingHom ℂ)) ≤
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) := by
  unfold normDef
  rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
  simp only [eq_intCast, Complex.norm_intCast, sq_abs]
  push_cast
  exact le_max_left _ _

end AbelianHeightsNs560

open AbelianHeightsNs560

theorem abelian_heights_eq_lem_622 : AbelianHeightsNs560 := by
  intro hLE hCB h_step_hyp_38464 hML h_eq_hyp_4562 h_le_hyp_15198 h_step_hyp_47968 h_step_hyp_45194 δ hδ
  obtain ⟨C₁, hC₁⟩ := hML
  obtain ⟨C₂, hC₂⟩ := h_le_hyp_15198 (δ / 3) (by positivity)
  obtain ⟨C₃, h_lt_hyp_1176⟩ := h_step_hyp_45194 (2 * δ) (by positivity)
  obtain ⟨K, hK0, hK⟩ := witt_subspace_le_lem_614 (ε := δ / 3) (by positivity)
  refine ⟨8 * π ^ 2 * (C₁ ^ 2 * K) * max C₂ 0 * max C₃ 1 ^ (1 / 6 : ℝ), ?_⟩
  rintro W L M f ⟨hΔ, artin_galois_exists_of_submodule_matrix_lem, hper, hM, hcoeff⟩
  have hE := hLE W hΔ artin_galois_exists_of_submodule_matrix_lem
  have hN := h_step_hyp_38464 W M f _ hΔ hE hcoeff
  obtain ⟨c, hc1, h_eq_zero_hyp_128, h_step_hyp_54798⟩ := hC₁ W L M f _ hΔ hper hM hE hcoeff
  obtain ⟨D, hD, h_prod_le_hyp_10⟩ := h_eq_hyp_4562 M f _ c L hM hc1 (by simp [hE.2.1]) hcoeff h_step_hyp_54798
  refine ⟨c, D, hc1, h_step_hyp_54798, hD, ?_⟩
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have prop_fld_1538 : (0 : ℝ) < M := by linarith
  have hc : (c : ℝ) ^ 2 ≤ C₁ ^ 2 * K * (M : ℝ) ^ (δ / 3) := by
    calc (c : ℝ) ^ 2 ≤ (C₁ * log (2 * M)) ^ 2 := pow_le_pow_left₀ (by positivity) h_eq_zero_hyp_128 2
      _ = C₁ ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ C₁ ^ 2 * (K * (M : ℝ) ^ (δ / 3)) := mul_le_mul_of_nonneg_left (hK _ hMr) (sq_nonneg _)
      _ = _ := by ring
  have hP : normSumIntegralDef f ≤ max C₂ 0 * (M : ℝ) ^ (1 + δ / 3) :=
    (hC₂ M f _ hM hcoeff (hCB W _ hE)).trans (by gcongr; exact le_max_left _ _)
  set S := normDef (W.map (Int.castRingHom ℂ))
  have hS0 : 0 < S := abelian_heights_lt_lem_64 hΔ
  have hNM : (abelianHeightsDef_422 W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hM hN
  have h_le_hyp_13786 : S ≤ max C₃ 1 * (abelianHeightsDef_422 W : ℝ) ^ (6 + 2 * δ) :=
    (abs_le_lem_594 W).trans ((h_lt_hyp_1176 W hΔ artin_galois_exists_of_submodule_matrix_lem).trans (by gcongr; exact le_max_left _ _))
  have h_norm_le_hyp_38 : S ^ (1 / 6 : ℝ) ≤ max C₃ 1 ^ (1 / 6 : ℝ) * (M : ℝ) ^ (1 + δ / 3) := by
    calc S ^ (1 / 6 : ℝ) ≤ (max C₃ 1 * (abelianHeightsDef_422 W : ℝ) ^ (6 + 2 * δ)) ^ (1 / 6 : ℝ) := by
          gcongr
      _ = max C₃ 1 ^ (1 / 6 : ℝ) * (abelianHeightsDef_422 W : ℝ) ^ (1 + δ / 3) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
        congr 2
        ring
      _ ≤ _ := by gcongr
  have hA := h_step_hyp_47968 _ L hper
  have h_lt_hyp_2038 : 0 < S ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hS0 _
  have h_lt_hyp_124 : 0 < S ^ (-(1 / 6 : ℝ)) := Real.rpow_pos_of_pos hS0 _
  have h_ne_zero_hyp_1938 : 0 < absDef_354 L := by linarith
  have hA1 : 1 ≤ 2 * S ^ (1 / 6 : ℝ) * absDef_354 L := by
    have hinv : S ^ (1 / 6 : ℝ) * S ^ (-(1 / 6 : ℝ)) = 1 := by
      rw [← Real.rpow_add hS0]
      simp
    nlinarith
  have hDA : (D : ℝ) * absDef_354 L ≤
      4 * π ^ 2 * (C₁ ^ 2 * K * (M : ℝ) ^ (δ / 3)) * (max C₂ 0 * (M : ℝ) ^ (1 + δ / 3)) := by
    have hY : 0 ≤ max C₂ 0 * (M : ℝ) ^ (1 + δ / 3) := by
      have := le_max_right C₂ 0
      positivity
    calc (D : ℝ) * absDef_354 L ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * normSumIntegralDef f := h_prod_le_hyp_10
      _ ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * (max C₂ 0 * (M : ℝ) ^ (1 + δ / 3)) := by gcongr
      _ ≤ _ := by gcongr
  have deriv_coeff_nat_deg_le_lem_6 : (M : ℝ) ^ (δ / 3) * (M : ℝ) ^ (1 + δ / 3) * (M : ℝ) ^ (1 + δ / 3) =
      (M : ℝ) ^ (2 + δ) := by
    rw [← Real.rpow_add prop_fld_1538, ← Real.rpow_add prop_fld_1538]
    ring_nf
  calc (D : ℝ) ≤ D * (2 * S ^ (1 / 6 : ℝ) * absDef_354 L) :=
        le_mul_of_one_le_right (by positivity) hA1
    _ = 2 * S ^ (1 / 6 : ℝ) * (D * absDef_354 L) := by ring
    _ ≤ 2 * (max C₃ 1 ^ (1 / 6 : ℝ) * (M : ℝ) ^ (1 + δ / 3)) *
          (4 * π ^ 2 * (C₁ ^ 2 * K * (M : ℝ) ^ (δ / 3)) * (max C₂ 0 * (M : ℝ) ^ (1 + δ / 3))) :=
        mul_le_mul (by linarith) hDA (by positivity) (by positivity)
    _ = _ := by
      rw [← deriv_coeff_nat_deg_le_lem_6]
      ring

end Corollaries

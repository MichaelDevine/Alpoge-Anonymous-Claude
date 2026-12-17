module
public import Proofs.Weierstrass.MeasureIntegralWeierstrass2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace AuxNs6705

theorem log_le_lem_401 {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 ≤ x → log (2 * x) ^ 2 ≤ K * x ^ ε := by
  refine ⟨2 ^ ε * (2 / ε) ^ 2, by positivity, fun x hx => ?_⟩
  have h_step_53569 : 0 < 2 * x := by linarith
  have aux_sym_5417 : 0 ≤ log (2 * x) := Real.log_nonneg (by linarith)
  have h := Real.log_le_rpow_div h_step_53569.le (half_pos hε)
  have hsq : ((2 * x) ^ (ε / 2)) ^ 2 = 2 ^ ε * x ^ ε := by
    rw [sq, ← Real.rpow_add h_step_53569, add_halves, Real.mul_rpow (by norm_num) (by linarith)]
  calc log (2 * x) ^ 2 ≤ ((2 * x) ^ (ε / 2) / (ε / 2)) ^ 2 := pow_le_pow_left₀ aux_sym_5417 h 2
    _ = 2 ^ ε * (2 / ε) ^ 2 * x ^ ε := by
      rw [div_pow, hsq]
      field_simp

theorem complex_lt_of_weierstrass_lem_3 {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) :
    0 < auxDef_564 (W.map (Int.castRingHom ℂ)) := by
  unfold auxDef_564
  rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
  by_contra h
  have h_step_6129 : W.c₄ = 0 := by
    by_contra aux_sym_8036
    have h0 : 0 < ‖(Int.castRingHom ℂ) W.c₄‖ := norm_pos_iff.mpr (by simpa using aux_sym_8036)
    exact h ((pow_pos h0 3).trans_le (le_max_left _ _))
  have h_step_25839 : W.c₆ = 0 := by
    by_contra aux_sym_8036
    have h0 : 0 < ‖(Int.castRingHom ℂ) W.c₆‖ := norm_pos_iff.mpr (by simpa using aux_sym_8036)
    exact h ((pow_pos h0 2).trans_le (le_max_right _ _))
  have hrel := W.c_relation
  rw [h_step_6129, h_step_25839] at hrel
  apply hΔ
  omega

theorem complex_le_of_weierstrass_lem (W : WeierstrassCurve ℤ) :
    auxDef_564 (W.map (Int.castRingHom ℂ)) ≤
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) := by
  unfold auxDef_564
  rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
  simp only [eq_intCast, Complex.norm_intCast, sq_abs]
  push_cast
  exact le_max_left _ _

end AuxNs6705

open AuxNs6705

theorem aux_lem_6507 : AuxNs6705 := by
  intro hLE hCB h_step_33966 hML h_step_26455 h_step_55255 h_step_42432 h_step_39906 δ hδ
  obtain ⟨C₁, hC₁⟩ := hML
  obtain ⟨C₂, hC₂⟩ := h_step_55255 (δ / 3) (by positivity)
  obtain ⟨C₃, h_step_28926⟩ := h_step_39906 (2 * δ) (by positivity)
  obtain ⟨K, hK0, hK⟩ := log_le_lem_401 (ε := δ / 3) (by positivity)
  refine ⟨8 * π ^ 2 * (C₁ ^ 2 * K) * max C₂ 0 * max C₃ 1 ^ (1 / 6 : ℝ), ?_⟩
  rintro W L M f ⟨hΔ, aux_sym_2099, hper, hM, hcoeff⟩
  have hE := hLE W hΔ aux_sym_2099
  have hN := h_step_33966 W M f _ hΔ hE hcoeff
  obtain ⟨c, hc1, h_step_43568, h_step_48520⟩ := hC₁ W L M f _ hΔ hper hM hE hcoeff
  obtain ⟨D, hD, h_step_19628⟩ := h_step_26455 M f _ c L hM hc1 (by simp [hE.2.1]) hcoeff h_step_48520
  refine ⟨c, D, hc1, h_step_48520, hD, ?_⟩
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have aux_sym_7333 : (0 : ℝ) < M := by linarith
  have hc : (c : ℝ) ^ 2 ≤ C₁ ^ 2 * K * (M : ℝ) ^ (δ / 3) := by
    calc (c : ℝ) ^ 2 ≤ (C₁ * log (2 * M)) ^ 2 := pow_le_pow_left₀ (by positivity) h_step_43568 2
      _ = C₁ ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ C₁ ^ 2 * (K * (M : ℝ) ^ (δ / 3)) := mul_le_mul_of_nonneg_left (hK _ hMr) (sq_nonneg _)
      _ = _ := by ring
  have hP : integralComplexNormDef_2 f ≤ max C₂ 0 * (M : ℝ) ^ (1 + δ / 3) :=
    (hC₂ M f _ hM hcoeff (hCB W _ hE)).trans (by gcongr; exact le_max_left _ _)
  set S := auxDef_564 (W.map (Int.castRingHom ℂ))
  have hS0 : 0 < S := complex_lt_of_weierstrass_lem_3 hΔ
  have hNM : (aux_sym_5228 W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hM hN
  have h_step_49971 : S ≤ max C₃ 1 * (aux_sym_5228 W : ℝ) ^ (6 + 2 * δ) :=
    (complex_le_of_weierstrass_lem W).trans ((h_step_28926 W hΔ aux_sym_2099).trans (by gcongr; exact le_max_left _ _))
  have h_step_12023 : S ^ (1 / 6 : ℝ) ≤ max C₃ 1 ^ (1 / 6 : ℝ) * (M : ℝ) ^ (1 + δ / 3) := by
    calc S ^ (1 / 6 : ℝ) ≤ (max C₃ 1 * (aux_sym_5228 W : ℝ) ^ (6 + 2 * δ)) ^ (1 / 6 : ℝ) := by
          gcongr
      _ = max C₃ 1 ^ (1 / 6 : ℝ) * (aux_sym_5228 W : ℝ) ^ (1 + δ / 3) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
        congr 2
        ring
      _ ≤ _ := by gcongr
  have hA := h_step_42432 _ L hper
  have h_step_49122 : 0 < S ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hS0 _
  have h_step_3288 : 0 < S ^ (-(1 / 6 : ℝ)) := Real.rpow_pos_of_pos hS0 _
  have h_step_51935 : 0 < complexDef_387 L := by linarith
  have hA1 : 1 ≤ 2 * S ^ (1 / 6 : ℝ) * complexDef_387 L := by
    have hinv : S ^ (1 / 6 : ℝ) * S ^ (-(1 / 6 : ℝ)) = 1 := by
      rw [← Real.rpow_add hS0]
      simp
    nlinarith
  have hDA : (D : ℝ) * complexDef_387 L ≤
      4 * π ^ 2 * (C₁ ^ 2 * K * (M : ℝ) ^ (δ / 3)) * (max C₂ 0 * (M : ℝ) ^ (1 + δ / 3)) := by
    have hY : 0 ≤ max C₂ 0 * (M : ℝ) ^ (1 + δ / 3) := by
      have := le_max_right C₂ 0
      positivity
    calc (D : ℝ) * complexDef_387 L ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * integralComplexNormDef_2 f := h_step_19628
      _ ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * (max C₂ 0 * (M : ℝ) ^ (1 + δ / 3)) := by gcongr
      _ ≤ _ := by gcongr
  have aux_sym_5406 : (M : ℝ) ^ (δ / 3) * (M : ℝ) ^ (1 + δ / 3) * (M : ℝ) ^ (1 + δ / 3) =
      (M : ℝ) ^ (2 + δ) := by
    rw [← Real.rpow_add aux_sym_7333, ← Real.rpow_add aux_sym_7333]
    ring_nf
  calc (D : ℝ) ≤ D * (2 * S ^ (1 / 6 : ℝ) * complexDef_387 L) :=
        le_mul_of_one_le_right (by positivity) hA1
    _ = 2 * S ^ (1 / 6 : ℝ) * (D * complexDef_387 L) := by ring
    _ ≤ 2 * (max C₃ 1 ^ (1 / 6 : ℝ) * (M : ℝ) ^ (1 + δ / 3)) *
          (4 * π ^ 2 * (C₁ ^ 2 * K * (M : ℝ) ^ (δ / 3)) * (max C₂ 0 * (M : ℝ) ^ (1 + δ / 3))) :=
        mul_le_mul (by linarith) hDA (by positivity) (by positivity)
    _ = _ := by
      rw [← aux_sym_5406]
      ring

end AuxNs3019

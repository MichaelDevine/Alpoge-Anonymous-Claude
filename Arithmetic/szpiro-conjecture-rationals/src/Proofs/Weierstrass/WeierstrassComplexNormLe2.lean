module
public import Proofs.Computability.Computable122

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem log_le_lem_93 (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    log (2 * x) ^ 2 ≤ 72 * ((n : ℝ) + 1) ^ 2 * x ^ (1 / ((n : ℝ) + 1) / 3) := by
  set ε : ℝ := 1 / ((n : ℝ) + 1) / 3 with h_step_14735
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hε : 0 < ε := by positivity
  have aux_sym_3785 : ε ≤ 1 := by
    rw [h_step_14735, div_le_one (by norm_num), div_le_iff₀ hn]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h_step_53569 : 0 < 2 * x := by linarith
  have aux_sym_5417 : 0 ≤ log (2 * x) := Real.log_nonneg (by linarith)
  have h := Real.log_le_rpow_div h_step_53569.le (half_pos hε)
  have hsq : ((2 * x) ^ (ε / 2)) ^ 2 = 2 ^ ε * x ^ ε := by
    rw [sq, ← Real.rpow_add h_step_53569, add_halves, Real.mul_rpow (by norm_num) (by linarith)]
  have h_step_34907 : (2 : ℝ) ^ ε ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) aux_sym_3785
  have hinv : 2 / ε = 6 * ((n : ℝ) + 1) := by
    rw [h_step_14735]
    field_simp
    ring
  have h_step_7982 : 0 ≤ x ^ ε := by positivity
  calc log (2 * x) ^ 2 ≤ ((2 * x) ^ (ε / 2) / (ε / 2)) ^ 2 := pow_le_pow_left₀ aux_sym_5417 h 2
    _ = 2 ^ ε * (2 / ε) ^ 2 * x ^ ε := by
      rw [div_pow, hsq]
      field_simp
    _ ≤ 2 * (2 / ε) ^ 2 * x ^ ε := by
      apply mul_le_mul_of_nonneg_right _ h_step_7982
      exact mul_le_mul_of_nonneg_right h_step_34907 (sq_nonneg _)
    _ = 72 * ((n : ℝ) + 1) ^ 2 * x ^ ε := by
      rw [hinv]
      ring

private theorem aux_le_lem_2143 {x : ℝ} (hx : 0 ≤ x) : x ^ (1 / 6 : ℝ) ≤ x + 1 := by
  rcases le_or_gt x 1 with h | h
  · have := Real.rpow_le_one hx h (by norm_num : (0 : ℝ) ≤ 1 / 6)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h.le (by norm_num : (1 / 6 : ℝ) ≤ 1)
    rw [Real.rpow_one] at this
    linarith

private theorem complex_lt_of_weierstrass_lem {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) :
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

private theorem complex_le_of_weierstrass_lem_3 (W : WeierstrassCurve ℤ) :
    auxDef_564 (W.map (Int.castRingHom ℂ)) ≤
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) := by
  unfold auxDef_564
  rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
  simp only [eq_intCast, Complex.norm_intCast, sq_abs]
  push_cast
  exact le_max_left _ _

theorem aux_lem_10396 : auxDef_4129 := by
  intro c P S hLE hCB h_step_33966 hML h_step_26455 h_step_55255 h_step_42432 h_step_39906 n W L M f ⟨hΔ, aux_sym_2099, hper, hM, hcoeff⟩
  set δ : ℝ := 1 / ((n : ℝ) + 1) with h_step_52427
  have aux_sym_6035 : 0 < δ := by positivity
  have hE := hLE W hΔ aux_sym_2099
  have hN := h_step_33966 W M f _ hΔ hE hcoeff
  obtain ⟨k, aux_sym_6640, aux_sym_7198, aux_sym_10693⟩ := hML W L M f _ hΔ hper hM hE hcoeff
  obtain ⟨D, hD, h_step_19628⟩ := h_step_26455 M f _ k L hM aux_sym_6640 (by simp [hE.2.1]) hcoeff aux_sym_10693
  refine ⟨k, D, aux_sym_6640, aux_sym_10693, hD, ?_⟩
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have aux_sym_7333 : (0 : ℝ) < M := by linarith
  have hk : (k : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 3)) := by
    calc (k : ℝ) ^ 2 ≤ ((c : ℝ) * log (2 * M)) ^ 2 := pow_le_pow_left₀ (by positivity) aux_sym_7198 2
      _ = (c : ℝ) ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_le_lem_93 n hMr) (sq_nonneg _)
  have he : (1 : ℝ) / (((3 * n + 2 : ℕ) : ℝ) + 1) = δ / 3 := by
    rw [h_step_52427]
    push_cast
    field_simp
    ring
  have hPf : integralComplexNormDef_2 f ≤ (P (3 * n + 2) : ℝ) * (M : ℝ) ^ (1 + δ / 3) := by
    have h := h_step_55255 (3 * n + 2) M f _ hM hcoeff (hCB W _ hE)
    rwa [he] at h
  set sz := auxDef_564 (W.map (Int.castRingHom ℂ))
  have hS0 : 0 < sz := complex_lt_of_weierstrass_lem hΔ
  have hNM : (aux_sym_5228 W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hM hN
  have h_step_49971 : sz ≤ (S n : ℝ) * (aux_sym_5228 W : ℝ) ^ (6 + δ) :=
    (complex_le_of_weierstrass_lem_3 W).trans (h_step_39906 n W hΔ aux_sym_2099)
  have h_step_12023 : sz ^ (1 / 6 : ℝ) ≤ ((S n : ℝ) + 1) * (M : ℝ) ^ (1 + δ / 3) := by
    calc sz ^ (1 / 6 : ℝ) ≤ ((S n : ℝ) * (aux_sym_5228 W : ℝ) ^ (6 + δ)) ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow hS0.le h_step_49971 (by norm_num)
      _ = (S n : ℝ) ^ (1 / 6 : ℝ) * (aux_sym_5228 W : ℝ) ^ (1 + δ / 6) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
        congr 2
        ring
      _ ≤ ((S n : ℝ) + 1) * (M : ℝ) ^ (1 + δ / 3) := by
        apply mul_le_mul (aux_le_lem_2143 (by positivity)) _ (by positivity)
          (by positivity)
        calc (aux_sym_5228 W : ℝ) ^ (1 + δ / 6) ≤ (M : ℝ) ^ (1 + δ / 6) :=
              Real.rpow_le_rpow (by positivity) hNM (by positivity)
          _ ≤ (M : ℝ) ^ (1 + δ / 3) := Real.rpow_le_rpow_of_exponent_le hMr (by linarith)
  have hA := h_step_42432 _ L hper
  have h_step_49122 : 0 < sz ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hS0 _
  have h_step_3288 : 0 < sz ^ (-(1 / 6 : ℝ)) := Real.rpow_pos_of_pos hS0 _
  have h_step_51935 : 0 < complexDef_387 L := by linarith
  have hA1 : 1 ≤ 2 * sz ^ (1 / 6 : ℝ) * complexDef_387 L := by
    have hinv : sz ^ (1 / 6 : ℝ) * sz ^ (-(1 / 6 : ℝ)) = 1 := by
      rw [← Real.rpow_add hS0]
      simp
    nlinarith
  have hDA : (D : ℝ) * complexDef_387 L ≤
      4 * π ^ 2 * ((c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 3))) *
        ((P (3 * n + 2) : ℝ) * (M : ℝ) ^ (1 + δ / 3)) := by
    calc (D : ℝ) * complexDef_387 L ≤ 4 * π ^ 2 * (k : ℝ) ^ 2 * integralComplexNormDef_2 f := h_step_19628
      _ ≤ 4 * π ^ 2 * (k : ℝ) ^ 2 * ((P (3 * n + 2) : ℝ) * (M : ℝ) ^ (1 + δ / 3)) := by gcongr
      _ ≤ _ := by gcongr
  have aux_sym_5406 : (M : ℝ) ^ (δ / 3) * (M : ℝ) ^ (1 + δ / 3) * (M : ℝ) ^ (1 + δ / 3) =
      (M : ℝ) ^ (2 + δ) := by
    rw [← Real.rpow_add aux_sym_7333, ← Real.rpow_add aux_sym_7333]
    ring_nf
  have hpi : 8 * π ^ 2 ≤ 80 := by
    have h1 := Real.pi_lt_d2
    have h2 := Real.pi_pos
    nlinarith
  have h_step_12352 : 0 ≤ (c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2) * (P (3 * n + 2) : ℝ) *
      ((S n : ℝ) + 1) * (M : ℝ) ^ (2 + δ) := by positivity
  calc (D : ℝ) ≤ D * (2 * sz ^ (1 / 6 : ℝ) * complexDef_387 L) :=
        le_mul_of_one_le_right (by positivity) hA1
    _ = 2 * sz ^ (1 / 6 : ℝ) * (D * complexDef_387 L) := by ring
    _ ≤ 2 * (((S n : ℝ) + 1) * (M : ℝ) ^ (1 + δ / 3)) *
          (4 * π ^ 2 * ((c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 3))) *
            ((P (3 * n + 2) : ℝ) * (M : ℝ) ^ (1 + δ / 3))) :=
        mul_le_mul (by linarith) hDA (mul_nonneg (Nat.cast_nonneg _) h_step_51935.le) (by positivity)
    _ = 8 * π ^ 2 * ((c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2) * (P (3 * n + 2) : ℝ) *
          ((S n : ℝ) + 1) * (M : ℝ) ^ (2 + δ)) := by
      rw [← aux_sym_5406]
      ring
    _ ≤ 80 * ((c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2) * (P (3 * n + 2) : ℝ) *
          ((S n : ℝ) + 1) * (M : ℝ) ^ (2 + δ)) := mul_le_mul_of_nonneg_right hpi h_step_12352
    _ = (auxDef_5729 c P S n : ℝ) * (M : ℝ) ^ (2 + δ) := by
      simp only [auxDef_5729]
      push_cast
      ring

end AuxNs3019

module
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic1194

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem abelian_heights_le_lem_148 (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    log (2 * x) ^ 2 ≤ 72 * ((n : ℝ) + 1) ^ 2 * x ^ (1 / ((n : ℝ) + 1) / 3) := by
  set ε : ℝ := 1 / ((n : ℝ) + 1) / 3 with h_step_hyp_16728
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hε : 0 < ε := by positivity
  have prop_fld_734 : ε ≤ 1 := by
    rw [h_step_hyp_16728, div_le_one (by norm_num), div_le_iff₀ hn]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h_step_hyp_60530 : 0 < 2 * x := by linarith
  have diff_on_diff_exists_lem_8 : 0 ≤ log (2 * x) := Real.log_nonneg (by linarith)
  have h := Real.log_le_rpow_div h_step_hyp_60530.le (half_pos hε)
  have hsq : ((2 * x) ^ (ε / 2)) ^ 2 = 2 ^ ε * x ^ ε := by
    rw [sq, ← Real.rpow_add h_step_hyp_60530, add_halves, Real.mul_rpow (by norm_num) (by linarith)]
  have h_le_hyp_9798 : (2 : ℝ) ^ ε ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) prop_fld_734
  have hinv : 2 / ε = 6 * ((n : ℝ) + 1) := by
    rw [h_step_hyp_16728]
    field_simp
    ring
  have h_le_hyp_2172 : 0 ≤ x ^ ε := by positivity
  calc log (2 * x) ^ 2 ≤ ((2 * x) ^ (ε / 2) / (ε / 2)) ^ 2 := pow_le_pow_left₀ diff_on_diff_exists_lem_8 h 2
    _ = 2 ^ ε * (2 / ε) ^ 2 * x ^ ε := by
      rw [div_pow, hsq]
      field_simp
    _ ≤ 2 * (2 / ε) ^ 2 * x ^ ε := by
      apply mul_le_mul_of_nonneg_right _ h_le_hyp_2172
      exact mul_le_mul_of_nonneg_right h_le_hyp_9798 (sq_nonneg _)
    _ = 72 * ((n : ℝ) + 1) ^ 2 * x ^ ε := by
      rw [hinv]
      ring

private theorem abs_le_lem_472 {x : ℝ} (hx : 0 ≤ x) : x ^ (1 / 6 : ℝ) ≤ x + 1 := by
  rcases le_or_gt x 1 with h | h
  · have := Real.rpow_le_one hx h (by norm_num : (0 : ℝ) ≤ 1 / 6)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h.le (by norm_num : (1 / 6 : ℝ) ≤ 1)
    rw [Real.rpow_one] at this
    linarith

private theorem abelian_heights_lt_lem_4 {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) :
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

private theorem abs_le_lem_1280 (W : WeierstrassCurve ℤ) :
    normDef (W.map (Int.castRingHom ℂ)) ≤
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) := by
  unfold normDef
  rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
  simp only [eq_intCast, Complex.norm_intCast, sq_abs]
  push_cast
  exact le_max_left _ _

theorem coeff_eq_lem_334 : IsCoreArithmeticEqPred876 := by
  intro c P S hLE hCB h_step_hyp_38464 hML h_eq_hyp_4562 h_le_hyp_15198 h_step_hyp_47968 h_step_hyp_45194 n W L M f ⟨hΔ, artin_galois_exists_of_submodule_matrix_lem, hper, hM, hcoeff⟩
  set δ : ℝ := 1 / ((n : ℝ) + 1) with h_step_hyp_59250
  have prop_fld_1244 : 0 < δ := by positivity
  have hE := hLE W hΔ artin_galois_exists_of_submodule_matrix_lem
  have hN := h_step_hyp_38464 W M f _ hΔ hE hcoeff
  obtain ⟨k, schemes_curves_mem_lem_272, det_ne_zero_fld, primeZmodDef_58⟩ := hML W L M f _ hΔ hper hM hE hcoeff
  obtain ⟨D, hD, h_prod_le_hyp_10⟩ := h_eq_hyp_4562 M f _ k L hM schemes_curves_mem_lem_272 (by simp [hE.2.1]) hcoeff primeZmodDef_58
  refine ⟨k, D, schemes_curves_mem_lem_272, primeZmodDef_58, hD, ?_⟩
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have prop_fld_1538 : (0 : ℝ) < M := by linarith
  have hk : (k : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 3)) := by
    calc (k : ℝ) ^ 2 ≤ ((c : ℝ) * log (2 * M)) ^ 2 := pow_le_pow_left₀ (by positivity) det_ne_zero_fld 2
      _ = (c : ℝ) ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (abelian_heights_le_lem_148 n hMr) (sq_nonneg _)
  have he : (1 : ℝ) / (((3 * n + 2 : ℕ) : ℝ) + 1) = δ / 3 := by
    rw [h_step_hyp_59250]
    push_cast
    field_simp
    ring
  have hPf : normSumIntegralDef f ≤ (P (3 * n + 2) : ℝ) * (M : ℝ) ^ (1 + δ / 3) := by
    have h := h_le_hyp_15198 (3 * n + 2) M f _ hM hcoeff (hCB W _ hE)
    rwa [he] at h
  set sz := normDef (W.map (Int.castRingHom ℂ))
  have hS0 : 0 < sz := abelian_heights_lt_lem_4 hΔ
  have hNM : (abelianHeightsDef_422 W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hM hN
  have h_le_hyp_13786 : sz ≤ (S n : ℝ) * (abelianHeightsDef_422 W : ℝ) ^ (6 + δ) :=
    (abs_le_lem_1280 W).trans (h_step_hyp_45194 n W hΔ artin_galois_exists_of_submodule_matrix_lem)
  have h_norm_le_hyp_38 : sz ^ (1 / 6 : ℝ) ≤ ((S n : ℝ) + 1) * (M : ℝ) ^ (1 + δ / 3) := by
    calc sz ^ (1 / 6 : ℝ) ≤ ((S n : ℝ) * (abelianHeightsDef_422 W : ℝ) ^ (6 + δ)) ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow hS0.le h_le_hyp_13786 (by norm_num)
      _ = (S n : ℝ) ^ (1 / 6 : ℝ) * (abelianHeightsDef_422 W : ℝ) ^ (1 + δ / 6) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
        congr 2
        ring
      _ ≤ ((S n : ℝ) + 1) * (M : ℝ) ^ (1 + δ / 3) := by
        apply mul_le_mul (abs_le_lem_472 (by positivity)) _ (by positivity)
          (by positivity)
        calc (abelianHeightsDef_422 W : ℝ) ^ (1 + δ / 6) ≤ (M : ℝ) ^ (1 + δ / 6) :=
              Real.rpow_le_rpow (by positivity) hNM (by positivity)
          _ ≤ (M : ℝ) ^ (1 + δ / 3) := Real.rpow_le_rpow_of_exponent_le hMr (by linarith)
  have hA := h_step_hyp_47968 _ L hper
  have h_lt_hyp_2038 : 0 < sz ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hS0 _
  have h_lt_hyp_124 : 0 < sz ^ (-(1 / 6 : ℝ)) := Real.rpow_pos_of_pos hS0 _
  have h_ne_zero_hyp_1938 : 0 < absDef_354 L := by linarith
  have hA1 : 1 ≤ 2 * sz ^ (1 / 6 : ℝ) * absDef_354 L := by
    have hinv : sz ^ (1 / 6 : ℝ) * sz ^ (-(1 / 6 : ℝ)) = 1 := by
      rw [← Real.rpow_add hS0]
      simp
    nlinarith
  have hDA : (D : ℝ) * absDef_354 L ≤
      4 * π ^ 2 * ((c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 3))) *
        ((P (3 * n + 2) : ℝ) * (M : ℝ) ^ (1 + δ / 3)) := by
    calc (D : ℝ) * absDef_354 L ≤ 4 * π ^ 2 * (k : ℝ) ^ 2 * normSumIntegralDef f := h_prod_le_hyp_10
      _ ≤ 4 * π ^ 2 * (k : ℝ) ^ 2 * ((P (3 * n + 2) : ℝ) * (M : ℝ) ^ (1 + δ / 3)) := by gcongr
      _ ≤ _ := by gcongr
  have deriv_coeff_nat_deg_le_lem_6 : (M : ℝ) ^ (δ / 3) * (M : ℝ) ^ (1 + δ / 3) * (M : ℝ) ^ (1 + δ / 3) =
      (M : ℝ) ^ (2 + δ) := by
    rw [← Real.rpow_add prop_fld_1538, ← Real.rpow_add prop_fld_1538]
    ring_nf
  have hpi : 8 * π ^ 2 ≤ 80 := by
    have h1 := Real.pi_lt_d2
    have h2 := Real.pi_pos
    nlinarith
  have h_prod_mem_hyp_4 : 0 ≤ (c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2) * (P (3 * n + 2) : ℝ) *
      ((S n : ℝ) + 1) * (M : ℝ) ^ (2 + δ) := by positivity
  calc (D : ℝ) ≤ D * (2 * sz ^ (1 / 6 : ℝ) * absDef_354 L) :=
        le_mul_of_one_le_right (by positivity) hA1
    _ = 2 * sz ^ (1 / 6 : ℝ) * (D * absDef_354 L) := by ring
    _ ≤ 2 * (((S n : ℝ) + 1) * (M : ℝ) ^ (1 + δ / 3)) *
          (4 * π ^ 2 * ((c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 3))) *
            ((P (3 * n + 2) : ℝ) * (M : ℝ) ^ (1 + δ / 3))) :=
        mul_le_mul (by linarith) hDA (mul_nonneg (Nat.cast_nonneg _) h_ne_zero_hyp_1938.le) (by positivity)
    _ = 8 * π ^ 2 * ((c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2) * (P (3 * n + 2) : ℝ) *
          ((S n : ℝ) + 1) * (M : ℝ) ^ (2 + δ)) := by
      rw [← deriv_coeff_nat_deg_le_lem_6]
      ring
    _ ≤ 80 * ((c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2) * (P (3 * n + 2) : ℝ) *
          ((S n : ℝ) + 1) * (M : ℝ) ^ (2 + δ)) := mul_le_mul_of_nonneg_right hpi h_prod_mem_hyp_4
    _ = (coreArithmeticDef_1194 c P S n : ℝ) * (M : ℝ) ^ (2 + δ) := by
      simp only [coreArithmeticDef_1194]
      push_cast
      ring

end Corollaries

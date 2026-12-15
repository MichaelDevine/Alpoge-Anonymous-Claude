import Proofs.WittSubspace.CurvesInjAbsStruct6

noncomputable section

namespace Arithmetic2.MilnorWood.Curves

open NumberField Height Module Polynomial
open MatrixLinearNs110
open Arithmetic2.MilnorWood.MatrixLinearNs110

namespace CoreArithmeticNs276

theorem witt_subspace_le_lem_306 {x y S B₀ c e μ t : ℝ} (ht : 0 < t) (core_arithmetic_eq_lem_1284 : t ≤ 1) (hc : c = 1 - t)
    (he : e = μ * t / 4) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hy : 0 ≤ y) (hS : 0 ≤ S)
    (hx : x ≤ (1 + e) * (S + y) + B₀) (hyx : y ≤ c * x) :
    x - y ≤ (1 + 7 * μ / 12) * S + 2 * |B₀| := by
  have hc0 : 0 ≤ c := by linarith
  have hc1 : c ≤ 1 := by linarith
  have hB : B₀ ≤ |B₀| := le_abs_self B₀
  have hB0 : 0 ≤ |B₀| := abs_nonneg B₀
  have h1 : c * x ≤ c * ((1 + e) * (S + y) + B₀) := mul_le_mul_of_nonneg_left hx hc0
  have h2 : c * (1 + e) ≤ 1 - 3 * t / 4 := by
    rw [hc, he]; nlinarith [mul_pos hμ0 ht, mul_nonneg (mul_nonneg hμ0.le ht.le) ht.le]
  have h3 : c * B₀ ≤ |B₀| := by
    calc c * B₀ ≤ c * |B₀| := mul_le_mul_of_nonneg_left hB hc0
      _ ≤ 1 * |B₀| := mul_le_mul_of_nonneg_right hc1 hB0
      _ = |B₀| := one_mul _
  have h_step_hyp_3070 : 0 ≤ S + y := by linarith
  have h4 : c * (1 + e) * (S + y) ≤ (1 - 3 * t / 4) * (S + y) :=
    mul_le_mul_of_nonneg_right h2 h_step_hyp_3070
  have h5 : y ≤ (1 - 3 * t / 4) * (S + y) + |B₀| := by nlinarith
  have core_arithmetic_eq_lem_23628 : 3 * t / 4 * y ≤ S + |B₀| := by nlinarith [mul_nonneg ht.le hS]
  have h7 : e * y ≤ μ / 3 * (S + |B₀|) := by
    have : e * y = μ / 3 * (3 * t / 4 * y) := by rw [he]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_23628 (by linarith)
  have h_dvd_hyp_98 : e ≤ μ / 4 := by rw [he]; nlinarith
  have h_eq_hyp_32 : e * S ≤ μ / 4 * S := mul_le_mul_of_nonneg_right h_dvd_hyp_98 hS
  have h_step_hyp_48100 : μ / 3 * |B₀| ≤ |B₀| := by nlinarith
  nlinarith

end CoreArithmeticNs276

theorem CoreArithmeticNs276 : IsWittSubspaceEqPred1290 := by
  intro h_eq_hyp_6390 hCB val_fld_4704 hDiv d m r h_finrank_le_hyp_74 hdm ε hε
  have h_poly_hyp_102 : 3 ≤ d := by
    by_contra h
    have h' : d - 2 = 0 := by omega
    rw [h'] at hdm
    simp at hdm
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hdm
    · exact h
  have has_deriv_eq_lem_62 : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast h_poly_hyp_102
    linarith
  have h_abs_hyp_162 : (0 : ℝ) < m := by exact_mod_cast hm
  have hlt : (d : ℝ) < m * ((d : ℝ) - 2) := by
    have h := (Nat.cast_lt (α := ℝ)).mpr hdm
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ d)] at h
    simpa using h
  set c : ℝ := (d : ℝ) / (m * ((d : ℝ) - 2)) with h_step_hyp_13634
  have hc1 : c < 1 := by rw [h_step_hyp_13634, div_lt_one (by positivity)]; exact hlt
  have hc0 : 0 ≤ c := by positivity
  set t : ℝ := 1 - c with h_step_hyp_29808
  have ht : 0 < t := by linarith
  have core_arithmetic_eq_lem_1284 : t ≤ 1 := by linarith
  set μ : ℝ := min ε 1 with h_step_hyp_22160
  have hμ0 : 0 < μ := lt_min hε one_pos
  have hμ1 : μ ≤ 1 := min_le_right _ _
  have h_le_hyp_12460 : μ ≤ ε := min_le_left _ _
  set e : ℝ := μ * t / 4 with h_step_hyp_55846
  have he : 0 < e := by positivity
  obtain ⟨B₀, hB₀⟩ := hDiv d r e he
  refine ⟨2 * |B₀|, ?_⟩
  intro F E _ _ _ _ _ hr f α hinj mvpoly_poly_coeff_eq_lem_106
  have hD := hB₀ F E hr f α hinj mvpoly_poly_coeff_eq_lem_106
  have hL := val_fld_4704 F E d m f α h_poly_hyp_102 h_finrank_le_hyp_74 hinj mvpoly_poly_coeff_eq_lem_106
  obtain ⟨hiso, -, hk⟩ := hCB E d α h_poly_hyp_102 hinj
  have core_arithmetic_exists_lem_758 : 0 ≤ convex_measure_eq_lem_1400 α := finsum_nonneg fun w => Real.log_nonneg (hiso w)
  have hQ := (h_eq_hyp_6390.1 F {w | ¬IsMvpolyPolyDiscrExistsPred4 m f w} {w | ¬IsMvpolyPolyDiscrExistsPred4 m f w}).1
  have h_step_hyp_53560 : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  have hB0 : 0 ≤ |B₀| := abs_nonneg B₀
  rcases (Nat.cast_nonneg (finrank F E) : (0 : ℝ) ≤ _).eq_or_lt with hn | hn
  · rw [← hn, div_zero]
    have : 0 ≤ (1 + ε) *
        (primeSum {w | ¬IsMvpolyPolyDiscrExistsPred4 m f w} + Real.log |(NumberField.discr F : ℝ)|) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · set n : ℝ := (finrank F E : ℝ) with h_step_hyp_57984
    set S : ℝ := primeSum {w | ¬IsMvpolyPolyDiscrExistsPred4 m f w} + Real.log |(NumberField.discr F : ℝ)|
      with h_step_hyp_29150
    have hS : 0 ≤ S := by linarith
    have hy : 0 ≤ convex_measure_eq_lem_1400 α / m / n := by positivity
    have hx : diffHeight α / n ≤ (1 + e) * (S + convex_measure_eq_lem_1400 α / m / n) + B₀ := by
      have : primeSum {w | ¬ArtinGaloisNs3078 f w} + Real.log |(NumberField.discr F : ℝ)| ≤
          S + convex_measure_eq_lem_1400 α / m / n := by rw [h_step_hyp_29150]; linarith
      have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 1 + e)
      linarith
    have hyx : convex_measure_eq_lem_1400 α / m / n ≤ c * (diffHeight α / n) := by
      have h1 : convex_measure_eq_lem_1400 α ≤ d * diffHeight α / ((d : ℝ) - 2) := by
        rw [le_div_iff₀ has_deriv_eq_lem_62]; linarith
      have h2 : convex_measure_eq_lem_1400 α / m / n ≤ d * diffHeight α / ((d : ℝ) - 2) / m / n :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 h_abs_hyp_162.le) hn.le
      calc convex_measure_eq_lem_1400 α / m / n ≤ d * diffHeight α / ((d : ℝ) - 2) / m / n := h2
        _ = c * (diffHeight α / n) := by
          rw [h_step_hyp_13634]; field_simp
    have key := CoreArithmeticNs276.witt_subspace_le_lem_306 ht core_arithmetic_eq_lem_1284 (by rw [h_step_hyp_29808]; ring) h_step_hyp_55846 hμ0 hμ1 hy hS
      hx hyx
    have hfin : (1 + 7 * μ / 12) * S ≤ (1 + ε) * S :=
      mul_le_mul_of_nonneg_right (by linarith) hS
    rw [sub_div]
    linarith

end Arithmetic2.MilnorWood.Curves

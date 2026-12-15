import Proofs.WittSubspace.ArtinGaloisNs490ArtinGaloisNs20

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

theorem discr_log_abs_le_lem_40 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

theorem abs_le_lem_1770 {b b' c L h H d r : ℝ} (hb' : 0 ≤ b') (hb1 : b' < 1)
    (h_ne_zero_hyp_1932 : b ≤ b') (hL : 0 ≤ L) (h_eq_hyp_5348 : L ≤ (2 * d - 2) * h + d ^ 2) (core_arithmetic_eq_lem_3242 : 1 ≤ d) (hdr : d ≤ r)
    (hr : 2 ≤ r) (hh : 0 ≤ h) (h_eq_hyp_322 : (2 * r - 2) * h ≤ b * L + c) (h_mvpoly_poly_hyp_12 : r * h = d * H)
    (hH : 0 ≤ H) : (1 - b') * H ≤ r * (r ^ 2 + |c|) := by
  have h1 : b * L ≤ b' * L := mul_le_mul_of_nonneg_right h_ne_zero_hyp_1932 hL
  have h2 : (2 * d - 2) * h ≤ (2 * r - 2) * h := mul_le_mul_of_nonneg_right (by linarith) hh
  have h3 : d ^ 2 ≤ r ^ 2 := by nlinarith
  have h4 : b' * L ≤ b' * ((2 * r - 2) * h + r ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hb'
  have h5 : (1 - b') * ((2 * r - 2) * h) ≤ r ^ 2 + |c| := by
    have : b' * r ^ 2 ≤ r ^ 2 := by nlinarith
    have := le_abs_self c
    nlinarith
  have core_arithmetic_eq_lem_23628 : H ≤ r * h := by rw [h_mvpoly_poly_hyp_12]; nlinarith
  have h7 : r * h ≤ (2 * r - 2) * h * r := by nlinarith
  have hpos : 0 ≤ 1 - b' := by linarith
  calc (1 - b') * H ≤ (1 - b') * (r * h) := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_23628 hpos
    _ ≤ (1 - b') * ((2 * r - 2) * h * r) := mul_le_mul_of_nonneg_left h7 hpos
    _ = r * ((1 - b') * ((2 * r - 2) * h)) := by ring
    _ ≤ r * (r ^ 2 + |c|) := mul_le_mul_of_nonneg_left h5 (by linarith)

theorem artin_galois_not_lem_54 (fix : IsLogHeightDiscrFinrankExistsPred22) (polynomial_rings_iff_lem_290 : CoreArithmeticNs150) (h_step_hyp_24484 : IsLogHeightExistsPred4)
    (IsAbsExistsPred256 : WittSubspaceNs508) (norm_exists_of_closed_lem : MatrixLinearNs1456) (mvpoly_poly_sum_eq_lem_64 : LogHeightDiscrFinrankStruct16) {a b B : ℝ} (hb : b < 1) :
    ¬ FinPlaceDiscrFinrankStruct 2 2 a b B := by
  intro hF
  obtain ⟨c, hc⟩ := fix 1 2 (X ^ 6 - 2) 6 a b B (by norm_num) polynomial_rings_iff_lem_290.1 hF
  have h_ne_zero_hyp_1856 : 0 ≤ max b 0 := le_max_right _ _
  have h_lt_hyp_1966 : max b 0 < 1 := max_lt hb one_pos
  have h_ne_zero_hyp_1932 : b ≤ max b 0 := le_max_left _ _
  obtain ⟨⟨u, v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176, hsq, hM⟩, -⟩ := h_step_hyp_24484 ((3 + 2 * |c|) / (1 - max b 0))
  obtain ⟨F, h_step_hyp_48996, iN, θ, hθ, hgen, IsPolyCoeffNatDegLePred6, hh⟩ := IsAbsExistsPred256 u 2 two_pos
  have h_step_hyp_31844 : (v : F) ≠ 0 := by exact_mod_cast abs_sum_le_lem_246
  have heq : (v : F) ^ 2 = aeval θ (X ^ 6 - 2 : ℤ[X]) := by
    have core_arithmetic_eq_lem_23628 : θ ^ 6 = (u : F) ^ 3 := by rw [← hθ]; ring
    have h_le_hyp_120 := congrArg (fun q : ℚ => (q : F)) core_arithmetic_eq_lem_15176
    push_cast at h_le_hyp_120
    rw [map_sub, map_pow, aeval_X, map_ofNat, core_arithmetic_eq_lem_23628, h_le_hyp_120]
  have key := hc F θ v IsPolyCoeffNatDegLePred6 h_step_hyp_31844 heq
  have hL := discr_log_abs_le_lem_40 F
  have core_arithmetic_eq_lem_3242 : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hc' := le_abs_self c
  have hc0 := abs_nonneg c
  have hpos : 0 < 1 - max b 0 := by linarith
  have hM' : 3 + 2 * |c| ≤ (1 - max b 0) * logHeight₁ u := by
    rw [div_le_iff₀ hpos] at hM; linarith
  have hu0 : 0 ≤ logHeight₁ u := zero_le_logHeight₁ u
  have hbL : b * Real.log |(NumberField.discr F : ℝ)| ≤
      max b 0 * Real.log |(NumberField.discr F : ℝ)| := mul_le_mul_of_nonneg_right h_ne_zero_hyp_1932 hL
  simp only [Nat.cast_one, one_mul] at key
  rcases (by omega : finrank ℚ F = 1 ∨ finrank ℚ F = 2) with hd | hd
  · have hD := norm_exists_of_closed_lem F θ hgen
    rw [hd] at hD hh
    have hD' : Real.log |(NumberField.discr F : ℝ)| ≤ 1 := by
      have h' := hD
      simp only [Nat.cast_one, mul_one, sub_self, zero_mul, zero_add, one_pow] at h'
      exact h'
    have hh' : 2 * logHeight₁ θ = logHeight₁ u := by
      have h' := hh; push_cast at h'; linarith
    have : max b 0 * Real.log |(NumberField.discr F : ℝ)| ≤ max b 0 :=
      mul_le_of_le_one_right h_ne_zero_hyp_1856 hD'
    have : max b 0 * logHeight₁ u ≥ 0 := mul_nonneg h_ne_zero_hyp_1856 hu0
    nlinarith
  · have hD := mvpoly_poly_sum_eq_lem_64 F θ u hgen hθ hsq hd
    rw [hd] at hh
    have hh' : logHeight₁ θ = logHeight₁ u := by
      have h' := hh; push_cast at h'; linarith
    have : max b 0 * Real.log |(NumberField.discr F : ℝ)| ≤ max b 0 * (logHeight₁ u + 2) :=
      mul_le_mul_of_nonneg_left hD h_ne_zero_hyp_1856
    nlinarith

theorem artin_galois_not_lem_38 (fix : IsLogHeightDiscrFinrankExistsPred22) (polynomial_rings_iff_lem_290 : CoreArithmeticNs150) (h_step_hyp_24484 : IsLogHeightExistsPred4)
    (IsAbsExistsPred256 : WittSubspaceNs508) (norm_exists_of_closed_lem : MatrixLinearNs1456) {a b B : ℝ} (hb : b < 1) (r : ℕ) (hr : 2 ≤ r) :
    ¬ FinPlaceDiscrFinrankStruct (2 * r - 1) r a b B := by
  intro hF
  have he : 2 * r - 1 = (2 * r - 2) + 1 := by omega
  rw [he] at hF
  have hG := polynomial_rings_iff_lem_290.2 r (by omega)
  rw [he] at hG
  obtain ⟨c, hc⟩ := fix (2 * r - 2) r (sum_eq_lem_856.comp (X ^ r)) (930 * r) a b B (by omega) hG hF
  have h_ne_zero_hyp_1856 : 0 ≤ max b 0 := le_max_right _ _
  have h_lt_hyp_1966 : max b 0 < 1 := max_lt hb one_pos
  have h_ne_zero_hyp_1932 : b ≤ max b 0 := le_max_left _ _
  obtain ⟨-, z, v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176, hM⟩ := h_step_hyp_24484 (((r : ℝ) * ((r : ℝ) ^ 2 + |c|) + 1) / (1 - max b 0))
  obtain ⟨F, h_step_hyp_48996, iN, θ, hθ, hgen, IsPolyCoeffNatDegLePred6, hh⟩ := IsAbsExistsPred256 z r (by omega)
  have h_step_hyp_31844 : (v : F) ≠ 0 := by exact_mod_cast abs_sum_le_lem_246
  have heq : (v : F) ^ 2 = aeval θ (sum_eq_lem_856.comp (X ^ r)) := by
    rw [aeval_comp, map_pow, aeval_X, hθ, ← eq_ratCast (algebraMap ℚ F) z,
      aeval_algebraMap_apply, ← core_arithmetic_eq_lem_15176, map_pow, eq_ratCast]
  have key := hc F θ v IsPolyCoeffNatDegLePred6 h_step_hyp_31844 heq
  have hcast : (((2 * r - 2 : ℕ)) : ℝ) = 2 * (r : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at key
  have core_arithmetic_eq_lem_3242 : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hpos : 0 < 1 - max b 0 := by linarith
  have hM' : (r : ℝ) * ((r : ℝ) ^ 2 + |c|) + 1 ≤ (1 - max b 0) * logHeight₁ z := by
    rw [div_le_iff₀ hpos] at hM; linarith
  have := abs_le_lem_1770 h_ne_zero_hyp_1856 h_lt_hyp_1966 h_ne_zero_hyp_1932 (discr_log_abs_le_lem_40 F)
    (norm_exists_of_closed_lem F θ hgen) (by exact_mod_cast core_arithmetic_eq_lem_3242) (by exact_mod_cast IsPolyCoeffNatDegLePred6) (by exact_mod_cast hr)
    (zero_le_logHeight₁ θ) key hh (zero_le_logHeight₁ z)
  linarith

theorem artin_galois_eq_lem_576 : IsWittSubspaceEqPred98 := by
  intro fix polynomial_rings_iff_lem_290 h_step_hyp_24484 IsAbsExistsPred256 norm_exists_of_closed_lem mvpoly_poly_sum_eq_lem_64 b hb a B
  exact ⟨artin_galois_not_lem_54 fix polynomial_rings_iff_lem_290 h_step_hyp_24484 IsAbsExistsPred256 norm_exists_of_closed_lem mvpoly_poly_sum_eq_lem_64 hb,
    fun r hr => artin_galois_not_lem_38 fix polynomial_rings_iff_lem_290 h_step_hyp_24484 IsAbsExistsPred256 norm_exists_of_closed_lem hb r hr⟩

end Arithmetic2.MilnorWood.ArtinGaloisNs490

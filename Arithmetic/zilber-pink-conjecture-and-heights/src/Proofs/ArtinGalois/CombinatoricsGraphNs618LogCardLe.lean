module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs2076
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisGaloisPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {convexMeasureDef_462 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → WittSubspaceNs8 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.ConvexMeasureNs1206 sc convexMeasureDef_462 (q α) (S α).convex_measure_eq_lem_2594}
  {p : CoreArithmeticNs226 L} {s : σ → ℝ} {cS : ℕ}

theorem log_card_le_lem_282 (ST : ArtinGaloisNs2076 w sc g convexMeasureDef_462 S hi q J p s cS)
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) {π : 𝓞 L} (h_step_hyp_41560 : NumberField.house (π : L) ≤ sc.T) (hW : w.artinGaloisDef_1328 ^ 10 ≤ sc.T) :
    4 * (sc.T ^ 40)⁻¹ ≤ 1 / 4 ∧ (Fintype.card w.D : ℝ) / ST.h ≤ 4 * (sc.T ^ 40)⁻¹ ∧
      2 * (Fintype.card w.D : ℝ) / ST.h ≤ 4 * (sc.T ^ 40)⁻¹ ∧
      (∀ α, Real.log (Fintype.card (convexMeasureDef_696 w.D (ST.h * ST.D α))) ≤ ST.val_fld_3164.T) ∧
      ∀ α (x : convexMeasureDef_696 w.D (ST.h * ST.D α)),
        (Fintype.card w.D : ℝ) * coreArithmeticDef_548 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (-(π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) x)) ≤ 4 * (sc.T ^ 40)⁻¹ * q α := by
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have h_lt_hyp_1052 : 0 < sc.T ^ 40 := pow_pos val_fld_2864 40
  have h_eq_hyp_1090 : 0 ≤ (sc.T ^ 40)⁻¹ := inv_nonneg.mpr h_lt_hyp_1052.le
  have h_eq_hyp_2530 : (sc.T ^ 40)⁻¹ * sc.T ^ 41 = sc.T := by
    rw [show sc.T ^ 41 = sc.T ^ 40 * sc.T by ring, ← mul_assoc, inv_mul_cancel₀ h_lt_hyp_1052.ne', one_mul]
  have hh : sc.T ^ 41 ≤ (ST.h : ℝ) := ST.prop_fld_1688
  have infPlaceFinPlaceDiscrDef : (0 : ℝ) < ST.h := lt_of_lt_of_le (pow_pos val_fld_2864 41) hh
  have hb : MatrixLinearBoxNs (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) w.artinGaloisDef_1328 := w.val_fld_6436.artin_galois_prop_of_galois_lem_18 convexMeasureDef_462
  have hc1 : 1 ≤ w.artinGaloisDef_1328 := hb.one_le
  have hc0 : 0 ≤ w.artinGaloisDef_1328 := by linarith
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := hb.card_le
  have h_eq_hyp_1426 : w.artinGaloisDef_1328 ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ hc1 (by norm_num)) hW
  have h_card_hyp_30 : w.artinGaloisDef_1328 ≤ sc.T := le_trans (le_self_pow₀ hc1 (by norm_num)) h_eq_hyp_1426
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans hdc h_card_hyp_30
  have h_step_hyp_60666 : (Fintype.card w.D : ℝ) / ST.h ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ infPlaceFinPlaceDiscrDef]
    calc (Fintype.card w.D : ℝ) ≤ sc.T := hd
      _ = (sc.T ^ 40)⁻¹ * sc.T ^ 41 := h_eq_hyp_2530.symm
      _ ≤ (sc.T ^ 40)⁻¹ * ST.h := mul_le_mul_of_nonneg_left hh h_eq_hyp_1090
  have h3 : (1 : ℝ) ≤ sc.T ^ 3 := one_le_pow₀ val_fld_5822
  have h_le_hyp_6364 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ val_fld_5822
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h_norm_lt_hyp_22 : (16 : ℝ) ≤ sc.T ^ 40 :=
      calc (16 : ℝ) ≤ sc.T := by linarith
        _ ≤ sc.T ^ 40 := le_self_pow₀ val_fld_5822 (by norm_num)
    have : (sc.T ^ 40)⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h_norm_lt_hyp_22
    linarith
  · linarith
  · rw [mul_div_assoc]; linarith
  · intro α
    have hcard : Fintype.card (convexMeasureDef_696 w.D (ST.h * ST.D α)) = (ST.h * ST.D α) ^ Fintype.card w.D := by
      simp [convexMeasureDef_696, ZMod.card]
    rw [hcard, Nat.cast_pow, Real.log_pow, ST.val_fld_3396.2.2.2.2]
    have hpos : (0 : ℝ) < ((ST.h * ST.D α : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (ST.h * ST.D α))
    have hle : ((ST.h * ST.D α : ℕ) : ℝ) ≤ (q α : ℝ) := by
      have hX : (0 : ℝ) ≤ (ST.h : ℝ) * ST.D α := by positivity
      calc ((ST.h * ST.D α : ℕ) : ℝ) = 1 * ((ST.h : ℝ) * ST.D α) * 1 := by push_cast; ring
        _ ≤ sc.T ^ 3 * ((ST.h : ℝ) * ST.D α) * sc.T ^ 41 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h3 hX) h_le_hyp_6364 zero_le_one (by positivity)
        _ = sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by ring
        _ ≤ q α := ST.prop_fld_600 α
    have diff_on_diff_exists_lem_8 : Real.log ((ST.h * ST.D α : ℕ) : ℝ) ≤ Real.log (q α) := Real.log_le_log hpos hle
    have hmul : (Fintype.card w.D : ℝ) * Real.log ((ST.h * ST.D α : ℕ) : ℝ) ≤
        (Fintype.card w.D : ℝ) * Real.log (q α) := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (Nat.cast_nonneg _)
    linarith [hq α]
  · intro α x
    have hneg : coreArithmeticDef_548 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (-(π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) x)) = coreArithmeticDef_548 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) x) := by
      simp only [coreArithmeticDef_548, map_neg, Finsupp.neg_apply, Int.natAbs_neg]
    rw [hneg]
    have hm := hb.core_arithmetic_le_lem_2758 π (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) x)
    have hiv : (coreArithmeticDef_548 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) x) : ℝ) ≤ (ST.h : ℝ) * ST.D α := by
      have := (core_arithmetic_lt_lem_790 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) x).le
      exact_mod_cast this
    have hX : (0 : ℝ) ≤ (ST.h : ℝ) * ST.D α := by positivity
    have hc3 : 0 ≤ w.artinGaloisDef_1328 ^ 3 := pow_nonneg hc0 3
    have h_le_hyp_8700 : 0 ≤ w.artinGaloisDef_1328 ^ 3 * sc.T := mul_nonneg hc3 val_fld_2864.le
    have hA : w.artinGaloisDef_1328 ^ 3 * NumberField.house (π : L) * (coreArithmeticDef_548 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) x) : ℝ) ≤
        w.artinGaloisDef_1328 ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h_step_hyp_41560 hc3) hiv (Nat.cast_nonneg _) h_le_hyp_8700
    have val_fld_5644 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ val_fld_5822 (by norm_num)
    have h2 : sc.T * sc.T ≤ 4 * sc.T ^ 3 * sc.T := by nlinarith
    calc (Fintype.card w.D : ℝ) * (coreArithmeticDef_548 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) x) : ℝ)
        ≤ (Fintype.card w.D : ℝ) * (w.artinGaloisDef_1328 ^ 3 * NumberField.house (π : L) *
            (coreArithmeticDef_548 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) x) : ℝ)) :=
          mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
      _ ≤ (Fintype.card w.D : ℝ) * (w.artinGaloisDef_1328 ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α)) :=
          mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)
      _ ≤ w.artinGaloisDef_1328 * (w.artinGaloisDef_1328 ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α)) :=
          mul_le_mul_of_nonneg_right hdc (mul_nonneg h_le_hyp_8700 hX)
      _ = w.artinGaloisDef_1328 ^ 4 * sc.T * ((ST.h : ℝ) * ST.D α) := by ring
      _ ≤ sc.T * sc.T * ((ST.h : ℝ) * ST.D α) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_eq_hyp_1426 val_fld_2864.le) hX
      _ ≤ 4 * sc.T ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α) := mul_le_mul_of_nonneg_right h2 hX
      _ = 4 * (sc.T ^ 40)⁻¹ * (sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41) := by
          rw [show 4 * (sc.T ^ 40)⁻¹ * (sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41) =
            4 * sc.T ^ 3 * ((ST.h : ℝ) * ST.D α) * ((sc.T ^ 40)⁻¹ * sc.T ^ 41) by ring, h_eq_hyp_2530]
          ring
      _ ≤ 4 * (sc.T ^ 40)⁻¹ * q α := mul_le_mul_of_nonneg_left (ST.prop_fld_600 α) (by positivity)

end AnalyticZeroFree.Field.Quantitative

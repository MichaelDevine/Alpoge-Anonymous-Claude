module

public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisPred10
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart45

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1724
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {convexMeasureDef_462 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → WittSubspaceNs8 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.ConvexMeasureNs1206 sc convexMeasureDef_462 (q α) (S α).convex_measure_eq_lem_2594}
  {p : CoreArithmeticNs226 L} {s : σ → ℝ} {cS : ℕ}

theorem card_le_lem_276 (ST : ArtinGaloisNs2076 w sc g convexMeasureDef_462 S hi q J p s cS) {π : 𝓞 L}
    (h_step_hyp_41560 : NumberField.house (π : L) ≤ sc.T) (hW : w.artinGaloisDef_1328 ^ 10 ≤ sc.T) (α : σ) :
    ∃ B : ℕ, (∀ x : convexMeasureDef_696 w.D (ST.D α * ST.h ^ 2), coreArithmeticDef_548 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) x) ≤ B) ∧
      (Fintype.card w.D : ℝ) * (2 * (B : ℝ) / ST.val_fld_1148 α + (ST.val_fld_1148 α : ℝ) / q α) ≤ 4 * (sc.T ^ 40)⁻¹ := by
  set Q : ℝ := ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) with hQ
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  set T : ℝ := sc.T with hT
  set U : ℝ := (ST.val_fld_1148 α : ℝ) with h_step_hyp_7584
  set qq : ℝ := (q α : ℝ) with h_step_hyp_62604
  set c : ℝ := w.artinGaloisDef_1328 with hc
  set X : ℝ := c * T * c * d * Q with hX
  have h_le_hyp_13652 : 100 ≤ c := w.val_fld_6436.hundred
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hdc : d ≤ c := w.val_fld_6436.convex_measure_le_lem_1108
  have core_arithmetic_exists_lem_828 : 0 ≤ d := Nat.cast_nonneg _
  have h_le_hyp_7092 : c ≤ c ^ 10 := le_self_pow₀ hc1 (by norm_num)
  have h_eq_hyp_1426 : c ^ 4 ≤ c ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)
  have h_card_hyp_30 : c ≤ T := h_le_hyp_7092.trans hW
  have val_fld_5822 : 1 ≤ T := hc1.trans h_card_hyp_30
  have val_fld_2864 : 0 < T := by linarith
  have h_step_hyp_9322 : 1 ≤ Q := by
    rw [hQ]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have h_le_hyp_6554 : 0 ≤ U := Nat.cast_nonneg _
  have h_lt_hyp_1332 : 0 < qq := by rw [h_step_hyp_62604]; exact_mod_cast NeZero.pos (q α)
  have h_lt_hyp_1052 : 0 < T ^ 40 := pow_pos val_fld_2864 40
  have h_le_hyp_14006 : 4 * T ^ 43 * Q ≤ U := by
    have h1 : 4 * T ^ 3 * Q ≤ (T ^ 40)⁻¹ * U :=
      (ST.prop_fld_392 α).trans (mul_le_mul_of_nonneg_right ST.τ''.2.2.2 h_le_hyp_6554)
    have h2 := mul_le_mul_of_nonneg_right h1 h_lt_hyp_1052.le
    have h3 : (T ^ 40)⁻¹ * U * T ^ 40 = U := by field_simp
    calc 4 * T ^ 43 * Q = 4 * T ^ 3 * Q * T ^ 40 := by ring
      _ ≤ U := by rw [← h3]; exact h2
  have h_le_hyp_11470 : U * T ^ 41 ≤ qq := ST.prop_fld_2316 α
  have h_step_hyp_61424 : 0 ≤ X := by positivity
  refine ⟨⌈X⌉₊, fun x => ?_, ?_⟩
  ·
    have h_eq_hyp_8682 := w.card_le_lem_210 convexMeasureDef_462 x
    have h_step_hyp_7268 : NumberField.house (((π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) x : 𝓞 L)) : L) ≤ T * (c * d * Q) := by
      have hm : (((π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) x : 𝓞 L)) : L) = (π : L) * ((core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) x : 𝓞 L) : L) := rfl
      rw [hm]
      refine (NumberField.house_mul_le _ _).trans ?_
      exact mul_le_mul h_step_hyp_41560 h_eq_hyp_8682 (NumberField.house_nonneg _) val_fld_2864.le
    unfold coreArithmeticDef_548
    refine Finset.sup_le fun j _ => ?_
    have hj := (w.val_fld_6436.house convexMeasureDef_462 (π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) x)).1 j
    have hle : ((((w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462).repr (π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) x) j).natAbs : ℕ) : ℝ) ≤ X := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      calc (|(((w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462).repr (π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) x) j : ℤ) : ℝ)|)
          ≤ c * NumberField.house (((π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) x : 𝓞 L)) : L) := by exact_mod_cast hj
        _ ≤ c * (T * (c * d * Q)) := mul_le_mul_of_nonneg_left h_step_hyp_7268 hc0
        _ = X := by rw [hX]; ring
    exact_mod_cast (hle.trans (Nat.le_ceil X))
  · have hB : ((⌈X⌉₊ : ℕ) : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one h_step_hyp_61424).le
    have h_lt_hyp_678 : 0 < U := by nlinarith [pow_pos val_fld_2864 43]
    have hA : d * (2 * ((⌈X⌉₊ : ℕ) : ℝ)) * T ^ 40 ≤ U := by
      have h_log_le_hyp_1170 : X ≤ c ^ 3 * T * Q := by
        rw [hX]
        have : c * T * c * d * Q = (c * c * d) * (T * Q) := by ring
        rw [this]
        have : c ^ 3 * T * Q = (c * c * c) * (T * Q) := by ring
        rw [this]
        have h_step_hyp_5246 : 0 ≤ T * Q := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdc (by positivity)) h_step_hyp_5246
      have h_le_hyp_12622 : c ^ 4 ≤ T := h_eq_hyp_1426.trans hW
      have e1 : d * (2 * ((⌈X⌉₊ : ℕ) : ℝ)) * T ^ 40 ≤ c * (2 * (X + 1)) * T ^ 40 := by
        have := mul_le_mul hdc (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 2)) (by positivity) hc0
        exact mul_le_mul_of_nonneg_right this h_lt_hyp_1052.le
      have e2 : c * (2 * (X + 1)) * T ^ 40 ≤ 2 * c ^ 4 * T ^ 41 * Q + 2 * c * T ^ 40 := by
        have : c * (2 * (X + 1)) * T ^ 40 = 2 * c * X * T ^ 40 + 2 * c * T ^ 40 := by ring
        rw [this]
        have h' : 2 * c * X * T ^ 40 ≤ 2 * c * (c ^ 3 * T * Q) * T ^ 40 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_log_le_hyp_1170 (by positivity)) h_lt_hyp_1052.le
        have : 2 * c * (c ^ 3 * T * Q) * T ^ 40 = 2 * c ^ 4 * T ^ 41 * Q := by ring
        linarith
      have matrix_linear_eq_lem_9940 : 2 * c ^ 4 * T ^ 41 * Q ≤ 2 * T ^ 43 * Q := by
        have h_le_hyp_8040 : T ^ 42 ≤ T ^ 43 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
        have h1 : 2 * c ^ 4 * T ^ 41 * Q ≤ 2 * T * T ^ 41 * Q := by
          have := mul_le_mul_of_nonneg_right h_le_hyp_12622 (by positivity : (0:ℝ) ≤ T ^ 41 * Q)
          nlinarith
        have h2 : 2 * T * T ^ 41 * Q = 2 * T ^ 42 * Q := by ring
        nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_8040 (by positivity : (0:ℝ) ≤ Q)]
      have matrix_linear_eq_lem_662 : 2 * c * T ^ 40 ≤ 2 * T ^ 43 * Q := by
        have h_le_hyp_11800 : T ^ 41 ≤ T ^ 43 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
        have h1 : 2 * c * T ^ 40 ≤ 2 * T * T ^ 40 := by nlinarith
        have h2 : 2 * T * T ^ 40 = 2 * T ^ 41 := by ring
        have h3 : T ^ 43 ≤ T ^ 43 * Q := le_mul_of_one_le_right (by positivity) h_step_hyp_9322
        linarith
      linarith
    have hC : d * U * T ^ 40 ≤ qq := by
      have h1 : d * U * T ^ 40 ≤ T * U * T ^ 40 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hdc.trans h_card_hyp_30) h_le_hyp_6554) h_lt_hyp_1052.le
      have h2 : T * U * T ^ 40 = U * T ^ 41 := by ring
      linarith
    have hA' : d * (2 * ((⌈X⌉₊ : ℕ) : ℝ) / U) ≤ (T ^ 40)⁻¹ := by
      rw [mul_div_assoc', div_le_iff₀ h_lt_hyp_678, ← div_eq_inv_mul, le_div_iff₀ h_lt_hyp_1052]
      exact hA
    have hC' : d * (U / qq) ≤ (T ^ 40)⁻¹ := by
      rw [mul_div_assoc', div_le_iff₀ h_lt_hyp_1332, ← div_eq_inv_mul, le_div_iff₀ h_lt_hyp_1052]
      exact hC
    have hinv : 0 ≤ (T ^ 40)⁻¹ := inv_nonneg.mpr h_lt_hyp_1052.le
    rw [mul_add]
    linarith

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1724

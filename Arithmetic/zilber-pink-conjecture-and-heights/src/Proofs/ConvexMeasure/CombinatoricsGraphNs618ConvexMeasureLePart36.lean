module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1034
import Proofs.CoreArithmetic.CombinatoricsGraphNs618Abs28
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart47
import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {n : ℕ} {T MatrixLinearNs540 h_le_hyp_13120 τ h_step_hyp_28944 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {convexMeasureDef_462 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → towerBound → 𝓞 L}
  {cN : Fin k → ℤ} {D : ConvexMeasureNs2026.Data2 w.W.M k}

private theorem convex_measure_le_of_log_card_lem_10 {n : ℕ} {σ : Type} [Fintype σ] {b : σ → ℕ → ℝ → ℝ≥0} {MatrixLinearNs540 T h_le_hyp_13120 : ℝ}
    (val_fld_3706 : ∀ α m μ, (b α m μ : ℝ) ≤ MatrixLinearNs540)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_le_hyp_13120) (hcard : (Fintype.card σ : ℝ) ≤ T)
    (h_not_hyp_200 : 1 < h_le_hyp_13120 → n * Real.log h_le_hyp_13120 ≤ T) (hT : 0 ≤ T) (h_le_hyp_5542 : 0 ≤ MatrixLinearNs540) :
    0 ≤ sumDef_546 n b ∧ √(sumDef_546 n b) ≤ MatrixLinearNs540 * T := by
  classical
  have h_abs_hyp_36 : ∀ α m, 0 ≤ ∫ μ in Set.Ioi (0 : ℝ), (b α m μ : ℝ) * b α m μ / μ := by
    intro α m
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  have hnn : 0 ≤ sumDef_546 n b := by
    unfold sumDef_546 sumIntegralDef
    exact Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun m _ => h_abs_hyp_36 α m
  refine ⟨hnn, ?_⟩
  have h_le_hyp_9770 : 0 ≤ MatrixLinearNs540 * T := mul_nonneg h_le_hyp_5542 hT
  rw [← Real.sqrt_sq h_le_hyp_9770]
  apply Real.sqrt_le_sqrt
  rcases le_or_gt h_le_hyp_13120 1 with hlo | hlo
  · have hz : ∀ α m μ, b α m μ = 0 := by
      intro α m μ
      by_contra h
      have := hsupp α m μ h
      linarith [this.1, this.2]
    have h0 : sumDef_546 n b = 0 := by
      unfold sumDef_546 sumIntegralDef
      simp [hz]
    rw [h0]
    positivity
  · have hL : 0 ≤ Real.log h_le_hyp_13120 := Real.log_nonneg hlo.le
    have h_eq_hyp_1614 : MeasureTheory.IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioo 1 h_le_hyp_13120) := by
      have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc 1 h_le_hyp_13120) :=
        continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le one_pos hx.1)
      exact (hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hgi : MeasureTheory.Integrable (fun μ : ℝ => MatrixLinearNs540 ^ 2 * (Set.Ioo 1 h_le_hyp_13120).indicator (fun x => x⁻¹) μ)
        (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
      (((MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 h_eq_hyp_1614).restrict).const_mul _
    have h_step_hyp_39352 : ∫ μ in Set.Ioi (0 : ℝ), MatrixLinearNs540 ^ 2 * (Set.Ioo 1 h_le_hyp_13120).indicator (fun x => x⁻¹) μ =
        MatrixLinearNs540 ^ 2 * Real.log h_le_hyp_13120 := by
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator measurableSet_Ioo,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.2 (show Set.Ioo (1 : ℝ) h_le_hyp_13120 ⊆ Set.Ioi 0 from fun x hx => lt_trans one_pos hx.1),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlo.le,
        integral_inv_of_pos one_pos (lt_trans one_pos hlo), div_one]
    have hint : ∀ α m, ∫ μ in Set.Ioi (0 : ℝ), (b α m μ : ℝ) * b α m μ / μ ≤ MatrixLinearNs540 ^ 2 * Real.log h_le_hyp_13120 := by
      intro α m
      rw [← h_step_hyp_39352]
      refine MeasureTheory.integral_mono_of_nonneg ?_ hgi ?_
      · exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ =>
          div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
      · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => ?_
        by_cases hm : μ ∈ Set.Ioo 1 h_le_hyp_13120
        · simp only [Set.indicator, hm, ite_true]
          have h0 : (0 : ℝ) ≤ b α m μ := NNReal.coe_nonneg _
          have h1 := val_fld_3706 α m μ
          have hinv : 0 ≤ μ⁻¹ := inv_nonneg.2 (le_of_lt hμ)
          have hsq : (b α m μ : ℝ) * b α m μ ≤ MatrixLinearNs540 ^ 2 := by nlinarith
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hsq hinv
        · have polynomial_rings_eq_lem_496 : b α m μ = 0 := by
            by_contra h
            exact hm (hsupp α m μ h)
          simp [Set.indicator, hm, polynomial_rings_eq_lem_496]
    have prop_fld_1452 : 0 ≤ (n : ℝ) * Real.log h_le_hyp_13120 := mul_nonneg (Nat.cast_nonneg _) hL
    calc sumDef_546 n b ≤ ∑ _α : σ, ∑ _m ∈ Finset.range n, MatrixLinearNs540 ^ 2 * Real.log h_le_hyp_13120 := by
          unfold sumDef_546 sumIntegralDef
          exact Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun m _ => hint α m
      _ = (Fintype.card σ : ℝ) * (MatrixLinearNs540 ^ 2 * ((n : ℝ) * Real.log h_le_hyp_13120)) := by
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ T * (MatrixLinearNs540 ^ 2 * T) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left (h_not_hyp_200 hlo) (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) prop_fld_1452) hT
      _ = (MatrixLinearNs540 * T) ^ 2 := by ring


private theorem card_le_lem_1072 (hI : ArtinGaloisStruct308 w ω n T MatrixLinearNs540 h_le_hyp_13120 τ h_step_hyp_28944 ε e₁ R B j convexMeasureDef_462 b k V cN D) :
    (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
  have hG : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis w.b]
  have h := hI.hcard
  rw [Fintype.card_prod, hG]
  push_cast
  linarith only [h]

theorem convex_measure_le_lem_322 (hI : ArtinGaloisStruct308 w ω n T MatrixLinearNs540 h_le_hyp_13120 τ h_step_hyp_28944 ε e₁ R B j convexMeasureDef_462 b k V cN D) :
    0 ≤ sumDef_546 n b ∧ √(sumDef_546 n b) ≤ MatrixLinearNs540 * T ∧ ∀ v, norm_integral_eq_of_measurable_lem (D.z v) ≤ √(sumDef_546 n b) + e₁ := by
  classical
  have hT := hI.hT
  have h_step_hyp_22222 := card_le_lem_1072 hI
  obtain ⟨P₀, h_step_hyp_46222, -⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists ω
    (ConvexMeasureNs10.matrix_linear_eq_lem_1110 ω (Q := fun _ => True) fun _ _ => trivial) (by norm_num)
  have hnb := convex_measure_le_of_log_card_lem_10 hI.val_fld_3706 hI.hsupp h_step_hyp_22222 (fun h1 => le_trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith only [h1]) (hI.prop_fld_2134 P₀ h_step_hyp_46222)) (Nat.cast_nonneg n))
    (hI.hn P₀ h_step_hyp_46222)) (by linarith only [hT]) (by linarith only [hI.prop_fld_806])
  refine ⟨hnb.1, hnb.2, ?_⟩
  intro v
  have prop_fld_734 : ε + ε < 1 := by
    rcases le_or_gt ε 0 with h0 | h0
    · linarith only [h0]
    · have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hI.hk
      have h5 : 5 * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [hk']) h0.le
      linarith only [h5, hI.hε]
  obtain ⟨P, h_step_hyp_36616, h_step_hyp_29938, h_step_hyp_33054⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω (hI.val_fld_5684 v) hI.prop_fld_2334) prop_fld_734
  obtain ⟨E, hE⟩ := hI.prop_fld_166 P h_step_hyp_36616
  have hd := h_step_hyp_29938 E hE
  have h_mem_hyp_646 : P ∈ w.IsMultiplicativeSpectrumPoint := hI.hω h_step_hyp_36616
  have hr : norm_integral_eq_of_measurable_lem (w.zmodZmodDef P (D.z v)) = norm_integral_eq_of_measurable_lem (D.z v) := (w.artin_galois_eq_lem_10470 h_mem_hyp_646 (D.z v)).2
  set X := w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462) (cN v : ZMod ((P : ℕ) ^ n))) with hX
  have h_le_hyp_13642 : norm_integral_eq_of_measurable_lem X ≤ √(sumDef_546 n b) := by
    by_cases h7 : 7 ≤ (P : ℕ)
    · have h_le_hyp_9768 : Fact (P : ℕ).Prime := ⟨P.2⟩
      set N : Finset (OnePoint (ZMod (P : ℕ))) :=
        Finset.univ.image fun u : Fin k => ((cN u : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with h_step_hyp_57466
      have h_le_hyp_4490 : N.card = k := by
        rw [h_step_hyp_57466, Finset.card_image_of_injective _ (fun x y h => h_step_hyp_33054 (OnePoint.coe_injective h)),
          Finset.card_univ, Fintype.card_fin]
      have h_step_hyp_51838 : OnePoint.infty ∉ N := by
        simp [h_step_hyp_57466]
      have h_supp_exists_hyp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ) := fun α m μ h =>
        ⟨(hI.hsupp α m μ h).1, lt_of_lt_of_le (hI.hsupp α m μ h).2 (hI.prop_fld_2134 P h_step_hyp_36616)⟩
      have hij : ((none, convexMeasureDef_462) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), convexMeasureDef_462) := by simp
      have hwb := core_arithmetic_prop_of_log_card_lem_28 (w.sys P h7) b N w.matrix_linear_mem_lem_64 (by linarith only [hT]) (hI.hn P h_step_hyp_36616) hij h_step_hyp_22222
        hI.hb hI.val_fld_3706 h_supp_exists_hyp hI.hint h_step_hyp_51838 (by rw [h_le_hyp_4490]; exact hI.hk) (by rw [h_le_hyp_4490]; exact hI.val_fld_2332)
        (by linarith only [hI.prop_fld_806]) E (by convert hE.1)
      have h2 := hwb.2.1 (cN v)
      rw [(convex_measure_eq_of_prime_lem_50 w.matrix_linear_mem_lem_64 b hI.hb h_supp_exists_hyp).1] at h2
      have h_step_hyp_33446 : X = (w.core P).convexMeasureDef_4 (zmodDef_344 (w.sys P h7) n b E (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462) (cN v)) := by
        rw [hX, CombinatoricsGraphNs232.convex_measure_eq_of_zmod_lem_160 w.combinatoricsGraphDef_32 P h7]
        rfl
      rw [h_step_hyp_33446]
      refine le_of_eq (((w.core P).convex_measure_eq_lem_6734 _ 0).2.trans ?_)
      rw [← h2, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
    · have h0 : X = 0 := by
        rw [hX]
        unfold AnalyticZeroFree.CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem
        exact convex_measure_eq_zero_lem_840 fun α _ => by simp [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2, h7]
      rw [h0]
      exact (show norm_integral_eq_of_measurable_lem _ = (0 : ℝ) from dist_self _).le.trans (Real.sqrt_nonneg _)
  calc norm_integral_eq_of_measurable_lem (D.z v) = norm_integral_eq_of_measurable_lem (w.zmodZmodDef P (D.z v)) := hr.symm
    _ ≤ dist (w.zmodZmodDef P (D.z v)) X + norm_integral_eq_of_measurable_lem X := dist_triangle _ _ _
    _ ≤ e₁ + √(sumDef_546 n b) := add_le_add hd h_le_hyp_13642
    _ = √(sumDef_546 n b) + e₁ := add_comm _ _

end AnalyticZeroFree.Field.Quantitative

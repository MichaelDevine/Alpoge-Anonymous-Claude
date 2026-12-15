module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeCardExists
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Zmod344
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasure306
import Proofs.CoreArithmetic.CombinatoricsGraphNs618ZmodEqPrime
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart47
import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.CoreArithmeticNs2882
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

variable (w : CombinatoricsGraphNs232) {ω : ConvexMeasureNs10} {n : ℕ} {T MatrixLinearNs540 lo hi h_le_hyp_13120 τ h_step_hyp_28944 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → towerBound → ℤ) (c : Fin k → ℤ) (D : ConvexMeasureNs2026.Data2 w.A.M k)

private theorem convex_measure_le_of_log_card_lem {n : ℕ} {σ : Type} [Fintype σ] {b : σ → ℕ → ℝ → ℝ≥0} {MatrixLinearNs540 T h_le_hyp_13120 : ℝ}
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

theorem convex_measure_prop_of_log_card_lem_76 (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, ConvexMeasureNs1910 n (b α))
    (prop_fld_806 : 100 ≤ MatrixLinearNs540) (val_fld_3706 : ∀ α m μ, (b α m μ : ℝ) ≤ MatrixLinearNs540) (he₁ : e₁ ≤ MatrixLinearNs540)
    (prop_fld_186 : MatrixLinearNs540 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_le_hyp_13120)
    (prop_fld_2134 : ∀ P ∈ ω.S, h_le_hyp_13120 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (val_fld_2332 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ MatrixLinearNs540) (hV : ∀ α, Loc (V α))
    (prop_fld_166 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 τ E V)
    (hτ : 0 ≤ τ) (prop_fld_1744 : τ ≤ h_step_hyp_28944) (card_fld : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * h_step_hyp_28944 ≤ 1 / 2)
    (hc : Function.Injective c) (diff_on_diff_exists_lem_8 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (prop_fld_2334 : ω.ConvexMeasureNs2124 ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = convexMeasureDef_306 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.ConvexMeasureReductionNs2 (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (val_fld_5684 : ∀ v, ω.ConvexMeasureNs2124 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 τ E V →
      dist (w.A.primeDef_126 P (D.z v)) (w.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    0 ≤ sumDef_546 n b ∧ √(sumDef_546 n b) ≤ MatrixLinearNs540 * T ∧ (∀ v, norm_integral_eq_of_measurable_lem (D.z v) ≤ √(sumDef_546 n b) + e₁) := by
  obtain ⟨P₀, h_step_hyp_46222, -⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists ω
    (ConvexMeasureNs10.matrix_linear_eq_lem_1110 ω (Q := fun _ => True) fun _ _ => trivial) (by norm_num)
  have hnb := convex_measure_le_of_log_card_lem val_fld_3706 hsupp hcard (fun h1 => le_trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith only [h1]) (prop_fld_2134 P₀ h_step_hyp_46222)) (Nat.cast_nonneg n))
    (hn P₀ h_step_hyp_46222)) (by linarith only [hT]) (by linarith only [prop_fld_806])
  refine ⟨hnb.1, hnb.2, ?_⟩
  intro v
  have prop_fld_734 : ε + ε < 1 := by
    rcases le_or_gt ε 0 with h0 | h0
    · linarith only [h0]
    · have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
      have h5 : 5 * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [hk']) h0.le
      linarith only [h5, hε]
  obtain ⟨P, h_step_hyp_36616, h_step_hyp_29938, h_step_hyp_33054⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω (val_fld_5684 v) prop_fld_2334) prop_fld_734
  obtain ⟨E, hE⟩ := prop_fld_166 P h_step_hyp_36616
  have hd := h_step_hyp_29938 E hE
  have hr : norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P (D.z v)) = norm_integral_eq_of_measurable_lem (D.z v) := MatrixLinearNs110.convex_measure_eq_lem_3584 P _
  set L := w.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) with hL
  have h_le_hyp_7124 : norm_integral_eq_of_measurable_lem L ≤ √(sumDef_546 n b) := by
    by_cases h7 : 7 ≤ (P : ℕ)
    · classical
      have h_le_hyp_9768 : Fact (P : ℕ).Prime := ⟨P.2⟩
      set N : Finset (OnePoint (ZMod (P : ℕ))) :=
        Finset.univ.image fun u : Fin k => ((c u : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with h_step_hyp_57466
      have h_le_hyp_4490 : N.card = k := by
        rw [h_step_hyp_57466, Finset.card_image_of_injective _ (fun x y h => h_step_hyp_33054 (OnePoint.coe_injective h)),
          Finset.card_univ, Fintype.card_fin]
      have h_step_hyp_51838 : OnePoint.infty ∉ N := by
        simp [h_step_hyp_57466]
      have h_supp_exists_hyp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ) := fun α m μ h =>
        ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (prop_fld_2134 P h_step_hyp_36616)⟩
      have hwb := core_arithmetic_prop_of_log_card_lem_4 (w.sys P h7) j b N w.matrix_linear_mem_lem_64 (by linarith only [hT]) (hn P h_step_hyp_36616) hcard hb val_fld_3706 h_supp_exists_hyp hint h_step_hyp_51838
        (by rw [h_le_hyp_4490]; exact hk) (by rw [h_le_hyp_4490]; exact val_fld_2332) hlo hlh hhi E hE.1
      have h2 := hwb.2.1 (c v)
      rw [(convex_measure_eq_of_prime_lem_50 w.matrix_linear_mem_lem_64 b hb h_supp_exists_hyp).1] at h2
      have h_scheme_hyp_4 : L = (w.core P).convexMeasureDef_4 (zmodDef_344 (w.sys P h7) n b E none (some (.inr j)) (c v)) := by
        rw [hL, CombinatoricsGraphNs232.convex_measure_eq_of_zmod_lem_160 w P h7]
        rfl
      rw [h_scheme_hyp_4, ((w.core P).convex_measure_eq_lem_6734 _ 0).2, ← h2, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
    · have h0 : L = 0 := by
        rw [hL]
        unfold CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem
        exact convex_measure_eq_zero_lem_840 fun α _ => by simp [CombinatoricsGraphNs232.cone_2, h7]
      rw [h0]
      have : norm_integral_eq_of_measurable_lem (0 : (w.A.res P).M.F) = 0 := dist_self _
      rw [this]
      exact Real.sqrt_nonneg _
  calc norm_integral_eq_of_measurable_lem (D.z v) = norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P (D.z v)) := hr.symm
    _ ≤ dist (w.A.primeDef_126 P (D.z v)) L + norm_integral_eq_of_measurable_lem L := dist_triangle _ _ _
    _ ≤ e₁ + √(sumDef_546 n b) := add_le_add hd h_le_hyp_7124
    _ = √(sumDef_546 n b) + e₁ := add_comm _ _

end AnalyticZeroFree.CoreArithmeticNs2882

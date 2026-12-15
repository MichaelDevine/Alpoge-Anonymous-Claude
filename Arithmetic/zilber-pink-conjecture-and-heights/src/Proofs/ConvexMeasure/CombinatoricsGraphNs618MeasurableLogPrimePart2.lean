module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpSqrt
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardZmodNe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart6
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegralEq52
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogLe640
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogLe460
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogLe110
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasure1232
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MatrixEq2336
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt60
public import Proofs.CoreArithmetic.QuantitativeCoreArithmeticLog
public import Proofs.ArtinGalois.CombinatoricsGraphNs618InjEq146
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618WittSubspaceEqPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLe52
public import Proofs.ArtinGalois.CombinatoricsGraphNs618WittSubspaceEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNePart2
public import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

set_option maxHeartbeats 800000 in
theorem measurable_log_prime_ne_zero_lem_2 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) (β : L ≃ₐ[ℚ] L) (S G CoreArithmeticNs428 l B e R₀ : ℝ) (k q₀ q' Q : ℕ)
    [NeZero q₀] [NeZero q'] (f : ℝ → ℝ≥0) (X : towerBound → convexMeasureDef_696 w.D q₀) (Y : towerBound → convexMeasureDef_696 w.D q') (y : w.W.M.F)
    (f₀ : Nat.Primes → ℝ),
    w.ConvexMeasureNs2052 ω S G → w.artinGaloisDef_1328 ≤ CoreArithmeticNs428 → 2 ≤ CoreArithmeticNs428 → CoreArithmeticNs428 ^ c ≤ S → Real.log S ≤ CoreArithmeticNs428 → (∀ P ∈ ω.S, Real.log P ≤ CoreArithmeticNs428) →
    S ^ 60 ≤ l → l ^ 2 ≤ G →
    Measurable f → (∀ μ, (f μ : ℝ) ≤ l) → (∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) → (∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) →
    (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ CoreArithmeticNs428 ^ 2 → 1 ≤ Q → Real.log Q ≤ S ^ (1 / 4 : ℝ) →
    B ≤ l * S → e ≤ 2 * S ^ (-(1 / 2) : ℝ) →
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y) → w.IsRat y R₀ B → R₀ ≤ 100 * CoreArithmeticNs428 ^ 2 → (∀ P, 0 ≤ f₀ P) → ∑ P ∈ ω.S, ω.w P * f₀ P ≤ e →
    (∀ P ∈ ω.S, ∀ E : towerBound → ZMod ((P : ℕ) ^ 1), w.ConvexMeasureNs1418 P 1 (tau_2 S) E (w.artinGaloisDef_1058 β X) →
      dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P (fun μ => f μ / l.toNNReal) (zmodZmodDef_58 (P : ℕ) 0 ∘ E)) ≤ f₀ P) →
    (∀ P ∈ ω.S, ∃ E E₀ : towerBound → ZMod ((P : ℕ) ^ 1), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E₀) ∧
      ∀ v : ℕ, v < k → w.ConvexMeasureNs1418 P 1 (tau_2 S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
        (w.artinGaloisDef_1058 β (w.zmodDef_188 β X fun o => -(v : 𝓞 L) * w.artinGaloisDef_1058 β Y o))) →
    ∃ (u : w.W.M.F) (g : Nat.Primes → ℝ),
      w.IsRat u (S ^ 7)
        (B + Real.log Q * (2 * (∫ μ, (convex_measure_eq_lem_5644 k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * CoreArithmeticNs428 ^ c) ∧
      (∀ P, 0 ≤ g P) ∧ ∑ P ∈ ω.S, ω.w P * g P ≤ e + 7 / S ∧
      ω.ConvexMeasureNs2124 (S ^ 9)⁻¹ fun P => ∀ E E₀ : towerBound → ZMod ((P : ℕ) ^ 1), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E₀) →
        (∀ v : ℕ, v < k → w.ConvexMeasureNs1418 P 1 (tau_2 S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
          (w.artinGaloisDef_1058 β (w.zmodDef_188 β X fun o => -(v : 𝓞 L) * w.artinGaloisDef_1058 β Y o))) →
        dist (w.zmodZmodDef P u) (w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P (fun μ => convex_measure_eq_lem_5644 k f μ / l.toNNReal) (zmodZmodDef_58 (P : ℕ) 0 ∘ E) ⊞₂
          w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P (fun μ => (f μ - convex_measure_eq_lem_5644 k f μ) / l.toNNReal) (zmodZmodDef_58 (P : ℕ) 0 ∘ E₀)) ≤ g P + (S ^ 2)⁻¹ := by
  refine ⟨42, ?_⟩
  intro w ω β S G CoreArithmeticNs428 l B e R₀ k q₀ q' Q _ _ f X Y y f₀ hreg prop_fld_2202 hL2 hLc h_log_hyp_372 h_log_le_hyp_12 h_log_le_hyp_1126 polynomial_rings_mem_of_mvpoly_poly_lem_170 hfm hfl hfμ matrix_eq_lem_1888 hPl
    prop_fld_1940 h_lt_hyp_880 h_step_hyp_9322 h_log_hyp_64 hB he hXY hy hR₀ hf₀ h_step_hyp_36178 h_step_hyp_33938 h_step_hyp_18170
  have h_step_hyp_12894 : AnalyticZeroFree.ConvexMeasureNs2052 ω S G := hreg.1
  have hω : w.ArtinGaloisNs846 ω := hreg.2.1
  have hS : 100 ≤ S := h_step_hyp_12894.1
  have h_step_hyp_57512 : S ^ 50 ≤ G := h_step_hyp_12894.2.1
  have hΛ : G ^ 1000 ≤ ω.Λ := h_step_hyp_12894.2.2.2
  have h_le_hyp_6038 : w.artinGaloisDef_1328 ^ 10 ≤ S := hreg.2.2
  have h_le_hyp_8904 : CoreArithmeticNs428 ^ 40 ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hLc
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have coeff_ne_zero_of_val_lem : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ω.artin_galois_eq_of_sum_lem_26
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := coeff_ne_zero_of_val_lem
  have val_fld_1682 : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) h_log_le_hyp_1126
  have h_ne_zero_hyp_608 : 0 < l := by linarith
  have h_log_le_hyp_950 : Real.log l ≤ CoreArithmeticNs428 := by
    have h1 := hPl P₀ hP₀
    have h2 := h_log_le_hyp_12 P₀ hP₀
    have h3 : l ≤ (P₀ : ℝ) := by nlinarith
    have := Real.log_le_log h_ne_zero_hyp_608 h3
    linarith
  have schemes_curves_mem_lem_272 : 1 ≤ k := by omega
  have h_le_hyp_14672 : (3 : ℝ) ≤ k := by exact_mod_cast prop_fld_1940
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast h_step_hyp_9322
  obtain ⟨z, N, h_step_hyp_51068, hzint, hN, h_step_hyp_19340, h_step_hyp_12788, h_diff_hyp_86⟩ := abs_exists_lem_426 w hy val_fld_1682
  set R : ℕ := N + 1 with h_eq_hyp_7114
  have h_mem_hyp_2100 : ConvexMeasureNs2026.ConvexMeasureNs836 z R := by
    refine ⟨hzint.1, ?_, ?_⟩
    · apply top_unique
      rw [← hzint.2.1]
      exact z.anti (by simp only [h_eq_hyp_7114]; push_cast; linarith)
    · apply le_antisymm _ bot_le
      rw [← hzint.2.2]
      exact z.anti (by simp only [h_eq_hyp_7114]; push_cast; linarith)
  have hR1 : (1 : ℝ) ≤ R := by simp [h_eq_hyp_7114]
  have h_step_hyp_35234 : (R : ℝ) ≤ 100 * l * CoreArithmeticNs428 ^ 2 + 4 := by
    have : (R : ℝ) = N + 1 := by simp [h_eq_hyp_7114]
    nlinarith
  choose g h_le_hyp_11190 h_step_hyp_6388 using fun v : Fin k => convex_measure_eq_lem_2486 (w.matrix_linear_eq_of_mvpoly_poly_lem β) hXY ((v : ℕ) : 𝓞 L)
  have hfin : ∀ v, w.ConvexMeasureReductionNs2 (g v • z) := fun v => by
    rw [ConvexMeasureNs210.convex_measure_eq_lem_14]; exact w.convex_measure_eq_lem_7216 _ h_step_hyp_51068
  have hint : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (g v • z) R := fun v => by
    rw [ConvexMeasureNs210.convex_measure_eq_lem_14]; exact PlacedTensorLiouville.Heights.CoreArithmeticNs1618.convex_measure_le_lem_210 h_mem_hyp_2100 _
  obtain ⟨E, h_eq_hyp_752, h_le_hyp_1616, h_le_hyp_1800, hH⟩ : ∃ E : w.ArtinGaloisNs1830 k, (∀ v, E.z v = g v • z) ∧
      (∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) ∧ (∀ v, E.R v = R) ∧ E.H = k :=
    ⟨ArtinGaloisNs2396.artinGaloisDef_338 w schemes_curves_mem_lem_272 (fun v => g v • z) R hfin hint, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
  have h_eq_hyp_1778 : (E.PolynomialRingsNs1248 : ℝ) = k * R := by
    simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, h_le_hyp_1800]
  have hDz : ∀ v, w.height_2 (E.z v) = w.height_2 z := fun v => by
    rw [h_eq_hyp_752, ConvexMeasureNs210.convex_measure_eq_lem_14, w.convex_measure_eq_lem_6412 _ h_step_hyp_51068]
  set B' : ℝ := max B 0 with h_step_hyp_10286
  have h_le_hyp_490 : 0 ≤ B' := le_max_right _ _
  have hBB' : B ≤ B' := le_max_left _ _
  have h_le_hyp_10466 : B' ≤ l * S := max_le hB (by positivity)
  set M₀ : ℝ := 2000 * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
    (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k)) with h_step_hyp_8892
  have h_log_le_hyp_1096 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
  have h_log_le_hyp_76 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQR
  have hnb : w.logSumDef w.artinGaloisDef_1328 E (Q + k) ≤ w.artinGaloisDef_1328 / 1000 * M₀ :=
    ArtinGaloisNs2396.log_le_lem_318 w E schemes_curves_mem_lem_272 h_step_hyp_9322 h_eq_hyp_1778 hH hDz (h_step_hyp_12788.trans (mul_le_mul_of_nonneg_left hBB' h_ne_zero_hyp_608.le))
      (mul_nonneg h_ne_zero_hyp_608.le h_le_hyp_490) (by linarith)
  have h_step_hyp_58940 := artin_galois_prop_of_card_lem_62 w ω hω E Q hnb
  have h_step_hyp_34028 : ((k : ℝ) + 1) * ((Fintype.card w.D : ℝ) * (4 * ((E.PolynomialRingsNs1248 : ℝ) + 1) * (w.artinGaloisDef_1328 / 1000 * M₀)) / ω.Λ) ≤
      (S ^ 9)⁻¹ := by
    rw [h_eq_hyp_1778]
    exact CoreArithmeticNs1926.core_arithmetic_prop_of_log_lem_34 hS h_step_hyp_57512 hΛ h_le_hyp_8904 hL2 (by linarith) h_lt_hyp_880 hR1 h_step_hyp_35234 val_fld_1682 polynomial_rings_mem_of_mvpoly_poly_lem_170 h_le_hyp_10466 hQR h_log_hyp_64
      (by linarith) hdc h_le_hyp_6038
  have h_lt_hyp_38 : (S ^ 9)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (100 : ℝ) ≤ S ^ 9 := le_trans hS (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  have he0 : 0 ≤ e := le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hf₀ P)) h_step_hyp_36178
  obtain ⟨P₁, hP₁, h_eq_hyp_470, h_step_hyp_7558⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.sum_exists_lem_116 ω h_step_hyp_58940 (by linarith) f₀ hf₀ h_step_hyp_36178
  have h_le_hyp_2574 : f₀ P₁ ≤ 2 * e := by
    refine le_trans h_step_hyp_7558 ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hX : Loc X := (convex_measure_iff_lem_102.1 hXY).1.1
  have hY : Loc Y := (convex_measure_iff_lem_102.1 hXY).2.1.1
  have h_step_hyp_29076 : ∀ P ∈ ω.S, (k : ℝ) ≤ (P : ℕ) ∧ 2 * l < (P : ℕ) ∧
      4 * k * l * √(Real.log (P : ℕ)) / (P : ℕ) ≤ 1 ∧ 4 / l ≤ (S ^ 2)⁻¹ ∧ 100 * CoreArithmeticNs428 ^ 2 + 6 ≤ S ^ 7 :=
    fun P hP => log_le_lem_110 hS hL2 h_le_hyp_8904 h_log_le_hyp_1126 (hPl P hP) (h_log_le_hyp_12 P hP) h_le_hyp_14672 h_lt_hyp_880
  obtain ⟨h_step_hyp_35148, h_mem_hyp_2390, h_step_hyp_12258⟩ := ArtinGaloisNs2396.sum_eq_lem_362 w E h_le_hyp_1616 h_step_hyp_9322
  have h_step_hyp_46990 : ConvexMeasureExactNs (E.convex_measure_eq_lem_120 ((Q : L), 1)) E.PolynomialRingsNs1248 := AnalyticZeroFree.matrix_linear_le_lem_470 h_mem_hyp_2390
  have h_norm_sum_le_hyp_2 : ∀ v, (E.z v).integrable_integral_eq_of_tendsto_lem = z.integrable_integral_eq_of_tendsto_lem := fun v => by
    rw [h_eq_hyp_752, ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_6816]
  have h_eq_hyp_1120 : |(E.convex_measure_eq_lem_120 ((Q : L), 1)).integrable_integral_eq_of_tendsto_lem| ≤ 2 * k := by
    rw [h_step_hyp_12258, Finset.sum_congr rfl (fun v _ => h_norm_sum_le_hyp_2 v),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, abs_mul, Nat.abs_cast]
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left h_step_hyp_19340 (Nat.cast_nonneg _)
  have log_height_finrank_le_lem_62 := Ext.IsRat.smul (Ext.IsRat.matrix_linear_eq_lem_3254 h_step_hyp_35148 h_step_hyp_46990) (((k : ℝ≥0) * l.toNNReal)⁻¹)
  rw [← FilteredRingGrading.abs_eq_lem_792] at log_height_finrank_le_lem_62
  have hc : ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) = 1 / ((k : ℝ) * l) := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ h_ne_zero_hyp_608.le, one_div]
  rw [hc] at log_height_finrank_le_lem_62
  have artin_galois_exists_lem_838 : (0 : ℝ) < k * l := by positivity
  obtain ⟨E₁, E₂, h_step_hyp_44968, h_step_hyp_28978⟩ := h_step_hyp_18170 P₁ hP₁
  have h_mem_hyp_2234 : P₁ ∈ w.IsMultiplicativeSpectrumPoint := hω hP₁
  have hsz₁ := h_step_hyp_29076 P₁ hP₁
  have h_step_hyp_13988 : ∀ v : Fin k, convex_measure_eq_lem_1760 (g v) X = w.zmodDef_188 β X fun o => -((v : ℕ) : 𝓞 L) * w.artinGaloisDef_1058 β Y o := h_le_hyp_11190
  have h_step_hyp_36484 : ∀ E' : ConvexMeasureNs2026.Data2 (w.A.res P₁).M k, E.ArtinGaloisNs1788 (w.convexMeasureDef_482 P₁ h_mem_hyp_2234) E' →
      dist (w.zmodZmodDef P₁ ((E.h w.W.mass).convex_measure_eq_lem_120 (((Q : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P₁).mass).convex_measure_eq_lem_120 (((Q : ℤ) : PrimeZmodPrimeStruct P₁), ((1 : ℤ) : PrimeZmodPrimeStruct P₁))) ≤ 1 ∧
      ∀ v : Fin k, dist (w.zmodZmodDef P₁ ((E.h w.W.mass).convex_measure_eq_lem_120 (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P₁).mass).convex_measure_eq_lem_120 (((-((v : ℕ) : ℤ) : ℤ) : PrimeZmodPrimeStruct P₁), ((1 : ℤ) : PrimeZmodPrimeStruct P₁))) ≤ 1 :=
    by
      intro E' h_exp_le_hyp_114
      obtain ⟨h1, h2⟩ := h_eq_hyp_470 h_mem_hyp_2234 E' h_exp_le_hyp_114
      exact ⟨h1, fun v => by simpa only [Int.cast_neg] using h2 v⟩
  have hy₁ : ∀ E : towerBound → ZMod ((P₁ : ℕ) ^ 1), w.ConvexMeasureNs1418 P₁ 1 (tau_2 S) E (w.artinGaloisDef_1058 β X) →
      dist (w.zmodZmodDef P₁ y) (w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P₁ (fun μ => f μ / l.toNNReal) (zmodZmodDef_58 (P₁ : ℕ) 0 ∘ E)) ≤ f₀ P₁ := h_step_hyp_33938 P₁ hP₁
  have h_le_hyp_3020 : k ≤ (P₁ : ℕ) := by exact_mod_cast hsz₁.1
  have hp₁ := (convex_measure_prop_of_measurable_log_lem_4 w h_mem_hyp_2234 prop_fld_1940 h_le_hyp_3020 hfm val_fld_1682 hfl hfμ matrix_eq_lem_1888 hsz₁.2.1 hsz₁.2.2.1 hX hY
    (hf₀ P₁) hy₁ h_diff_hyp_86 g h_step_hyp_13988 E h_eq_hyp_752 h_le_hyp_1616 h_le_hyp_1800 h_step_hyp_9322 h_step_hyp_36484 h_step_hyp_44968 h_step_hyp_28978).2
  simp only [Int.cast_natCast, Int.cast_neg, Int.cast_one] at hp₁
  have h_step_hyp_49114 := w.val_fld_6436.val_fld_1778 E schemes_curves_mem_lem_272 (by omega : 1 ≤ R) h_step_hyp_9322 h_le_hyp_1800 hH h_le_hyp_1616
  have h_sum_hyp_326 : ∑ v, w.height_2 (E.z v) ≤ k * (l * B) := by
    rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left h_step_hyp_12788 (by positivity)
  have ha : f₀ P₁ ≤ 4 * S ^ (-(1 / 2) : ℝ) := by linarith
  have h_sum_hyp_8 := CoreArithmeticNs1926.log_le_lem_522 hS hL2 hLc h_log_le_hyp_1126 h_log_le_hyp_950 (hf₀ P₁) ha h_log_le_hyp_76 h_log_hyp_64 h_le_hyp_14672 h_lt_hyp_880 hR1 h_step_hyp_35234 core_arithmetic_eq_lem_3242 hdc prop_fld_2202
  rw [div_le_iff₀ artin_galois_exists_lem_838] at h_sum_hyp_8
  refine ⟨_, f₀, log_height_finrank_le_lem_62.mono ?_ ?_, hf₀, ?_, ConvexMeasureNs10.ConvexMeasureNs2124.mono ω h_step_hyp_58940 h_step_hyp_34028 fun P hP h_tot_deg_le_hyp_60 E₁ E₂ hE h_eq_hyp_4374 => ?_⟩
  · rw [h_eq_hyp_1778, div_mul_eq_mul_div, one_mul, div_le_iff₀ artin_galois_exists_lem_838]
    have h1 : (k : ℝ) * R + |(E.convex_measure_eq_lem_120 ((Q : L), 1)).integrable_integral_eq_of_tendsto_lem| ≤ k * (100 * l * CoreArithmeticNs428 ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left h_step_hyp_35234 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      linarith
    have h2 : (k : ℝ) * (100 * l * CoreArithmeticNs428 ^ 2 + 6) ≤ k * l * (100 * CoreArithmeticNs428 ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left val_fld_1682 (by positivity : (0 : ℝ) ≤ 6 * k)
      linarith
    have h3 : (k : ℝ) * l * (100 * CoreArithmeticNs428 ^ 2 + 6) ≤ k * l * S ^ 7 :=
      mul_le_mul_of_nonneg_left hsz₁.2.2.2.2 artin_galois_exists_lem_838.le
    linarith
  · generalize hI1 : (∫ μ, (convex_measure_eq_lem_5644 k f μ : ℝ)) = IsCoreArithmeticLePred400 at hp₁ ⊢
    generalize hI2 : (∫ μ, (f μ : ℝ)) = polynomialRingsDef_1182 at hp₁ ⊢
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ artin_galois_exists_lem_838]
    have hm := mul_le_mul_of_nonneg_left hp₁ h_log_le_hyp_76
    have hmid : Real.log Q * (2 * IsCoreArithmeticLePred400 / l - polynomialRingsDef_1182 / l) * (k * l) = Real.log Q * (k * (2 * IsCoreArithmeticLePred400 - polynomialRingsDef_1182)) := by
      field_simp
    have matrix_linear_eq_lem_5150 : (B + Real.log Q * (2 * IsCoreArithmeticLePred400 / l - polynomialRingsDef_1182 / l) + l * CoreArithmeticNs428 ^ 42) * (k * l) =
        B * (k * l) + Real.log Q * (2 * IsCoreArithmeticLePred400 / l - polynomialRingsDef_1182 / l) * (k * l) + l * CoreArithmeticNs428 ^ 42 * (k * l) := by ring
    rw [matrix_linear_eq_lem_5150, hmid]
    linarith
  · have : 0 ≤ 7 / S := by positivity
    linarith
  · have h_step_hyp_36616 : P ∈ w.IsMultiplicativeSpectrumPoint := hω hP
    have log_height_finrank_log_le_lem_8 := h_step_hyp_29076 P hP
    have h_step_hyp_35414 : ∀ E' : ConvexMeasureNs2026.Data2 (w.A.res P).M k, E.ArtinGaloisNs1788 (w.convexMeasureDef_482 P h_step_hyp_36616) E' →
        dist (w.zmodZmodDef P ((E.h w.W.mass).convex_measure_eq_lem_120 (((Q : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).convex_measure_eq_lem_120 (((Q : ℤ) : PrimeZmodPrimeStruct P), ((1 : ℤ) : PrimeZmodPrimeStruct P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.zmodZmodDef P ((E.h w.W.mass).convex_measure_eq_lem_120 (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).convex_measure_eq_lem_120 (((-((v : ℕ) : ℤ) : ℤ) : PrimeZmodPrimeStruct P), ((1 : ℤ) : PrimeZmodPrimeStruct P))) ≤ 1 := by
      intro E' h_exp_le_hyp_114
      obtain ⟨h1, h2⟩ := h_tot_deg_le_hyp_60 h_step_hyp_36616 E' h_exp_le_hyp_114
      exact ⟨h1, fun v => by simpa only [Int.cast_neg] using h2 v⟩
    have h_step_hyp_56252 : ∀ E : towerBound → ZMod ((P : ℕ) ^ 1), w.ConvexMeasureNs1418 P 1 (tau_2 S) E (w.artinGaloisDef_1058 β X) →
        dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P (fun μ => f μ / l.toNNReal) (zmodZmodDef_58 (P : ℕ) 0 ∘ E)) ≤ f₀ P := h_step_hyp_33938 P hP
    have primeZmodDef_58 : k ≤ (P : ℕ) := by exact_mod_cast log_height_finrank_log_le_lem_8.1
    have := (convex_measure_prop_of_measurable_log_lem_4 w h_step_hyp_36616 prop_fld_1940 primeZmodDef_58 hfm val_fld_1682 hfl hfμ matrix_eq_lem_1888 log_height_finrank_log_le_lem_8.2.1 log_height_finrank_log_le_lem_8.2.2.1 hX hY
      (hf₀ P) h_step_hyp_56252 h_diff_hyp_86 g h_step_hyp_13988 E h_eq_hyp_752 h_le_hyp_1616 h_le_hyp_1800 h_step_hyp_9322 h_step_hyp_35414 hE h_eq_hyp_4374).1
    simp only [Int.cast_natCast, Int.cast_one] at this
    linarith [log_height_finrank_log_le_lem_8.2.2.2.1]

end AnalyticZeroFree.Field.Quantitative

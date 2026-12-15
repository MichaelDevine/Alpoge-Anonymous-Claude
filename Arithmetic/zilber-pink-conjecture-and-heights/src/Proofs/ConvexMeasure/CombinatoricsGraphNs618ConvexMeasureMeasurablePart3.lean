module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpSqrt
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart49
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureMemPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618PrimeLe10
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ZmodExists30
public import Proofs.ConvexMeasure.AnalyticZeroFreeExpLe482
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExistsPred6
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableLogLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart50
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureShapes
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeZmodLt
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogLe236
public import Proofs.ConvexMeasure.ConvexMeasureNs1640LogExpLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisPrimePart5
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

private theorem convex_measure_prop_of_measurable_lem_54 {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) :
    ConvexMeasureNs1910 1 (convexMeasureDef_644 γ) := by
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold convexMeasureDef_644
    split_ifs
    · exact hγ
    · exact measurable_const
  · unfold convexMeasureDef_644
    split_ifs
    · exact hB μ
    · simp
  · unfold convexMeasureDef_644
    split_ifs <;> simp_all
  · unfold convexMeasureDef_644
    simp [show m ≠ 0 by omega]

private theorem convex_measure_eq_of_measurable_log_lem (ω : ConvexMeasureNs10) {S : ℝ} (hS : 1 ≤ S) {γ : ℝ → ℝ≥0} (hγ : Measurable γ)
    {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) (hBS : (B : ℝ) ≤ S) (diff_on_diff_exists_lem_8 : ∀ P ∈ ω.S, Real.log P ≤ S) :
    ConvexMeasureShapesNs ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 γ) := by
  refine ⟨fun P _ => ⟨fun _ => convex_measure_prop_of_measurable_lem_54 hγ hB, fun _ m μ => ?_⟩, by simpa using hS,
    fun P hP => by simpa using diff_on_diff_exists_lem_8 P hP⟩
  dsimp only [convexMeasureDef_644]
  split_ifs
  · exact (NNReal.coe_le_coe.2 (hB μ)).trans hBS
  · simp only [Pi.zero_apply, NNReal.coe_zero]
    linarith

private theorem prime_sum_mem_lem_2 (s : Finset ℤ) (c : ℝ≥0) (γ : ℤ → ℝ → ℝ≥0) :
    (∑ j ∈ s, c • fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 (γ j)) =
      fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ => ∑ j ∈ s, c * γ j μ := by
  funext P α m μ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, convexMeasureDef_644]
  split_ifs <;> simp

private theorem integral_le_lem_78 {e : ℝ → ℝ} {η : ℝ} (he : ConvexMeasureNs466 η e) (hη : 0 < η)
    (val_fld_128 : η ≤ 1 / 5) : ∫ x, e x ≤ 1 := by
  have hle : ∀ x, e x ≤ (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 / 2 : ℝ)) x := by
    intro x
    by_cases hx : e x = 0
    · rw [hx]
      exact Set.indicator_nonneg (fun _ _ => by norm_num) x
    · have hm := he.supp x hx
      rw [Set.indicator_of_mem (show x ∈ Set.Icc (0 : ℝ) 2 from ⟨by linarith [hm.1], by linarith [hm.2]⟩)]
      exact he.prop_fld_982 x
  calc ∫ x, e x ≤ ∫ x, (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 / 2 : ℝ)) x :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall he.nonneg)
          ((continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc)
          (Filter.Eventually.of_forall hle)
    _ = 1 := by
      rw [integral_indicator_const _ measurableSet_Icc]
      simp

private theorem convex_measure_le_lem_3432 {e : ℝ → ℝ} {η h β : ℝ} (he : ConvexMeasureNs466 η e) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (j₁ j₂ : ℤ) (μ : ℝ) : 0 ≤ IsLogLtPred2 e η h β j₁ j₂ μ := by
  unfold IsLogLtPred2
  split_ifs
  · exact (convex_measure_mem_lem_334 he hη val_fld_128 hh hh' _ _ _).1
  · exact le_rfl

private theorem convex_measure_le_lem_3682 {e : ℝ → ℝ} {η h β : ℝ} (he : ConvexMeasureNs466 η e) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (j₁ j₂ : ℤ) (μ : ℝ) : IsLogLtPred2 e η h β j₁ j₂ μ ≤ 1 := by
  unfold IsLogLtPred2
  split_ifs
  · exact (convex_measure_mem_lem_334 he hη val_fld_128 hh hh' _ _ _).2
  · norm_num

private theorem measurable_prop_lem_50 (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) :
    Measurable (IsLogLtPred2 e η h β j₁ j₂) := by
  unfold IsLogLtPred2
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
  exact (measurable_from_top (f := fun t : ℤ => sumDef_582 e η h j₁ j₂ t)).comp
    (Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_id.div_const β)).div_const h))

private theorem convex_measure_le_lem_884 (c₁ : ℕ) {lq z Φ PolynomialRingsNs1846 PolynomialRingsNs1210 A h η L S : ℝ} (hL : 100 ≤ L) (h_ne_zero_hyp_1368 : 0 < A)
    (hqz : lq ≤ z) (h_step_hyp_21172 : 0 ≤ z) (hX1 : 0 ≤ PolynomialRingsNs1846) (h1 : PolynomialRingsNs1846 ≤ Φ + 500 * A * h / η ^ 2) (h2 : PolynomialRingsNs1210 ≤ 100 * A / η)
    (h_step_hyp_50598 : 1 / η ≤ L) (h_le_hyp_14602 : S ^ 30 ≤ A) :
    lq * PolynomialRingsNs1846 + L ^ c₁ * PolynomialRingsNs1210 + S ^ 30 ≤ z * Φ + A * (500 * z * h / η ^ 2 + L ^ (c₁ + 70)) := by
  have h_le_hyp_4022 : 0 < L := by linarith
  have core_arithmetic_prop_lem_2390 := mul_le_mul hqz h1 hX1 h_step_hyp_21172
  have core_arithmetic_prop_lem_2588 := mul_le_mul_of_nonneg_left h2 (pow_nonneg h_le_hyp_4022.le c₁)
  have step3 : 100 * A / η ≤ 100 * A * L := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h_step_hyp_50598 (by linarith)
  have step4 := mul_le_mul_of_nonneg_left step3 (pow_nonneg h_le_hyp_4022.le c₁)
  have e1 : 100 * L ^ (c₁ + 1) ≤ L ^ (c₁ + 2) := by
    rw [pow_succ L (c₁ + 1)]
    exact mul_le_mul_of_nonneg_left hL (pow_nonneg h_le_hyp_4022.le _) |>.trans_eq' (by ring)
  have e2 : 1 ≤ L ^ (c₁ + 2) := one_le_pow₀ (by linarith)
  have matrix_linear_eq_lem_9940 : 2 * L ^ (c₁ + 2) ≤ L ^ (c₁ + 3) := by
    rw [pow_succ L (c₁ + 2)]
    have h_ne_zero_hyp_1294 : (2 : ℝ) ≤ L := by linarith
    exact mul_le_mul_of_nonneg_left h_ne_zero_hyp_1294 (pow_nonneg h_le_hyp_4022.le _) |>.trans_eq' (by ring)
  have matrix_linear_eq_lem_662 : L ^ (c₁ + 3) ≤ L ^ (c₁ + 70) := pow_le_pow_right₀ (by linarith) (by omega)
  have h_step_hyp_54010 : 100 * L ^ (c₁ + 1) + 1 ≤ L ^ (c₁ + 70) := by linarith
  have step5 := mul_le_mul_of_nonneg_left h_step_hyp_54010 h_ne_zero_hyp_1368.le
  have deriv_coeff_nat_deg_le_lem_6 : L ^ c₁ * (100 * A * L) = A * (100 * L ^ (c₁ + 1)) := by ring
  have h_step_hyp_5322 : z * (Φ + 500 * A * h / η ^ 2) = z * Φ + A * (500 * z * h / η ^ 2) := by ring
  have hfin : A * (500 * z * h / η ^ 2 + L ^ (c₁ + 70)) = A * (500 * z * h / η ^ 2) + A * L ^ (c₁ + 70) := by
    ring
  have h_sum_hyp_234 : A * (100 * L ^ (c₁ + 1) + 1) = A * (100 * L ^ (c₁ + 1)) + A := by ring
  rw [hfin]
  linarith only [core_arithmetic_prop_lem_2390, core_arithmetic_prop_lem_2588, step4, deriv_coeff_nat_deg_le_lem_6, h_step_hyp_5322, step5, h_le_hyp_14602, h_sum_hyp_234]

private theorem convex_measure_le_lem_818 (c₁ : ℕ) {K c S L h η s : ℝ} (hL : 100 ≤ L) (hS0 : 0 < S) (hK1 : 1 ≤ K)
    (hc1 : c ≤ 1) (hh : 0 ≤ h) (hη : 0 < η) (hs : 0 ≤ s) :
    K * (c * (L ^ c₁ / S)) + 1 / S + 550 * h / η * s ≤ L ^ (c₁ + 70) * (K / S + h / η * s) := by
  have h_le_hyp_4022 : 0 < L := by linarith
  have val_fld_5668 : 1 ≤ L := by linarith
  have h_le_hyp_6792 : 0 ≤ L ^ c₁ / S := div_nonneg (pow_nonneg h_le_hyp_4022.le _) hS0.le
  have f1 : K * (c * (L ^ c₁ / S)) ≤ K * (L ^ c₁ / S) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have f2 : 1 / S ≤ K * (L ^ c₁ / S) := by
    have : 1 / S ≤ L ^ c₁ / S := div_le_div_of_nonneg_right (one_le_pow₀ val_fld_5668) hS0.le
    have := mul_le_mul_of_nonneg_right hK1 h_le_hyp_6792
    linarith
  have h_ne_zero_hyp_1294 : 2 * L ^ c₁ ≤ L ^ (c₁ + 70) := by
    have h1 := pow_le_pow_right₀ val_fld_5668 (by omega : c₁ + 1 ≤ c₁ + 70)
    rw [pow_succ] at h1
    have h_le_hyp_10540 : (2 : ℝ) ≤ L := by linarith
    have := mul_le_mul_of_nonneg_left h_le_hyp_10540 (pow_nonneg h_le_hyp_4022.le c₁)
    linarith
  have h_le_hyp_9720 : 550 ≤ L ^ (c₁ + 70) := by
    have h1 := pow_le_pow_right₀ val_fld_5668 (by omega : 2 ≤ c₁ + 70)
    nlinarith
  have linear_recurrence_eq_lem_228 : 2 * (K * (L ^ c₁ / S)) ≤ L ^ (c₁ + 70) * (K / S) := by
    calc 2 * (K * (L ^ c₁ / S)) = K / S * (2 * L ^ c₁) := by ring
      _ ≤ K / S * L ^ (c₁ + 70) := mul_le_mul_of_nonneg_left h_ne_zero_hyp_1294 (div_nonneg (by linarith) hS0.le)
      _ = L ^ (c₁ + 70) * (K / S) := by ring
  have linear_recurrence_eq_lem_836 : 550 * h / η * s ≤ L ^ (c₁ + 70) * (h / η * s) := by
    calc 550 * h / η * s = 550 * (h / η * s) := by ring
      _ ≤ L ^ (c₁ + 70) * (h / η * s) := mul_le_mul_of_nonneg_right h_le_hyp_9720 (mul_nonneg (div_nonneg hh hη.le) hs)
  have : L ^ (c₁ + 70) * (K / S + h / η * s) = L ^ (c₁ + 70) * (K / S) + L ^ (c₁ + 70) * (h / η * s) := by ring
  rw [this]
  linarith

theorem log_exp_le_of_galois_lem (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : IsLogExpSqrtExistsPred L) :
    ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) (β : L ≃ₐ[ℚ] L) (S G CoreArithmeticNs428 η h l z : ℝ)
    (Y b q : ℕ) [NeZero b] [NeZero q] (j₁ j₂ : ℤ),
    w.ConvexMeasureNs2052 ω S G → w.artinGaloisDef_1328 ≤ CoreArithmeticNs428 → 100 ≤ CoreArithmeticNs428 → Real.log S ≤ CoreArithmeticNs428 → Real.log G ≤ CoreArithmeticNs428 → CoreArithmeticNs428 ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ CoreArithmeticNs428 → 0 < h → h ≤ η ^ 2 / 100 →
    j₁ < j₂ → (((j₂ - j₁ : ℤ) : ℝ)) ≤ √S → 0 < l → S ^ c ≤ l * Real.exp (j₁ * h) →
    (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) ^ c ≤ Y → (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) ^ 4 ≤ G →
    ω.ConvexMeasureNs78 ((l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) ^ c) (Real.exp CoreArithmeticNs428) → w.ArtinGaloisNs718 ω Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * CoreArithmeticNs428 →
    w.ArtinGaloisNs1154 ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ z → z ≤ S ^ (1 / 4 : ℝ) →
    w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ => (IsLogLtPred2 (fun x => (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) η h l j₁ j₂ μ).toNNReal) β (fun _ => q)
      (z * (∫ μ, IsLogLtPred2 (fun x => (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) η h l j₁ j₂ μ) + (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) * (500 * z * h / η ^ 2 + CoreArithmeticNs428 ^ c))
      (CoreArithmeticNs428 ^ c * ((((j₂ - j₁ : ℤ) : ℝ)) / S + h / η * √((((j₂ - j₁ : ℤ) : ℝ)) * h + 1))) := by
  obtain ⟨c₁, hc₁⟩ := ConvexMeasureNs1640.log_exp_le_of_galois_lem_2 L hP
  refine ⟨c₁ + 70, ?_⟩
  intro w ω β S G CoreArithmeticNs428 η h l z Y b q polynomial_rings_eq_lem_496 polynomial_rings_eq_lem_1442 j₁ j₂ hreg prop_fld_2202 hL h_mem_hyp_2646 h_eq_hyp_7112 hLc hη val_fld_128 h_step_hyp_16868 hh hh' hj hK h_lt_hyp_852 h_step_hyp_18126 hY hG hW hT hb
    hlb h_eq_hyp_5914 hbq hqz hz
  have he : ConvexMeasureNs466 η (fun x => (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) := convex_measure_eq_lem_1098 hη val_fld_128 (by linarith)
  have hS : 100 ≤ S := hreg.1.1
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have val_fld_5668 : 1 ≤ CoreArithmeticNs428 := by linarith
  have h_le_hyp_4022 : 0 < CoreArithmeticNs428 := by linarith
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have h_log_lt_hyp_62 : 0 ≤ Real.log q := Real.log_nonneg polynomial_rings_eq_lem_774
  have h_step_hyp_21172 : 0 ≤ z := h_log_lt_hyp_62.trans hqz
  have h_ne_zero_hyp_1368 : 0 < (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) := mul_pos h_lt_hyp_852 (Real.exp_pos _)
  have hK1 : (1 : ℝ) ≤ (((j₂ - j₁ : ℤ) : ℝ)) := by exact_mod_cast (by omega : (1 : ℤ) ≤ j₂ - j₁)
  have hcard : ((Finset.Ico j₁ j₂).card : ℝ) = (((j₂ - j₁ : ℤ) : ℝ)) := by
    have : ((Finset.Ico j₁ j₂).card : ℤ) = j₂ - j₁ := by
      rw [Int.card_Ico]; exact Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have h_le_hyp_11402 : √S ≤ S := Real.sqrt_le_iff.mpr ⟨hS0.le, by nlinarith⟩
  have h_step_hyp_52528 : (((j₂ - j₁ : ℤ) : ℝ)) ≤ S := hK.trans h_le_hyp_11402
  have val_fld_1558 : S ^ (1 / 4 : ℝ) ≤ S := by
    calc S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
      _ = S := Real.rpow_one S
  have h_finrank_le_hyp_28 : CoreArithmeticNs428 ≤ S := ((le_self_pow₀ val_fld_5668 (by omega : c₁ + 70 ≠ 0)).trans hLc).trans val_fld_1558
  have h_le_hyp_3678 : CoreArithmeticNs428 ^ c₁ ≤ S := ((pow_le_pow_right₀ val_fld_5668 (by omega : c₁ ≤ c₁ + 70)).trans hLc).trans val_fld_1558
  have h_log_le_hyp_714 : Real.log q ≤ S := (CombinatoricsGraphNs232.ArtinGaloisNs1154.combinatoricsGraphDef_32 w h_eq_hyp_5914 ()).1
  have h_log_le_hyp_12 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP =>
    ((Real.log_le_log (by exact_mod_cast P.2.pos) (hW P hP).2).trans (Real.log_exp CoreArithmeticNs428).le).trans h_finrank_le_hyp_28
  have h_sum_hyp_320 : S ^ (c₁ + 70) ≤ (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) := h_step_hyp_18126.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (by
      have : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj.le
      linarith [(Nat.cast_nonneg (coreArithmeticDef_400 η h) : (0 : ℝ) ≤ coreArithmeticDef_400 η h)]) hh.le)) h_lt_hyp_852.le)
  have polynomial_rings_lt_lem_106 : 1 ≤ (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) := (one_le_pow₀ hS1).trans h_sum_hyp_320
  have h_le_hyp_14602 : S ^ 30 ≤ (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) := (pow_le_pow_right₀ hS1 (by omega)).trans h_sum_hyp_320
  have h_le_hyp_7906 : 2 * S ^ 2 ≤ (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) := by
    have h3 : 2 * S ^ 2 ≤ S ^ 3 := by
      have : S ^ 3 = S * S ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg S]
    exact h3.trans ((pow_le_pow_right₀ hS1 (by omega)).trans h_sum_hyp_320)
  have haG : (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) ^ 2 ≤ G := (pow_le_pow_right₀ polynomial_rings_lt_lem_106 (by norm_num)).trans hG
  have hl : ∀ j ∈ Finset.Ico j₁ j₂, S ^ (c₁ + 70) ≤ l * Real.exp ((j : ℝ) * h) ∧
      l * Real.exp ((j : ℝ) * h) ≤ (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) := by
    intro j hjm
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hjm
    have h_eq_hyp_8490 : (j₁ : ℝ) ≤ j := by exact_mod_cast h1
    have h2' : (j : ℝ) ≤ j₂ := by exact_mod_cast h2.le
    exact ⟨h_step_hyp_18126.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right h_eq_hyp_8490 hh.le)) h_lt_hyp_852.le),
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by linarith [(Nat.cast_nonneg (coreArithmeticDef_400 η h) : (0 : ℝ) ≤ coreArithmeticDef_400 η h)]) hh.le)) h_lt_hyp_852.le⟩
  have h_mem_hyp_4102 := convex_measure_le_lem_3464 he hη val_fld_128 hh hh'
  have h_le_hyp_7904 : 50 * h ≤ η := by nlinarith
  have h_le_hyp_3292 : 1 ≤ (sumDef_574 (fun x => (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) η h) := le_trans (by rw [le_div_iff₀ (by linarith)]; linarith) h_mem_hyp_4102
  have h_le_hyp_14468 : 0 < (sumDef_574 (fun x => (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) η h) := by linarith
  obtain ⟨c0, h_step_hyp_26430⟩ : ∃ c0 : ℝ≥0, c0 = (1 / (sumDef_574 (fun x => (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) η h)).toNNReal := ⟨_, rfl⟩
  have hc0 : (c0 : ℝ) = 1 / (sumDef_574 (fun x => (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) η h) := by rw [h_step_hyp_26430]; exact Real.coe_toNNReal _ (by positivity)
  have h_norm_le_hyp_122 : c0 ≤ 1 := by
    rw [← NNReal.coe_le_coe, hc0, NNReal.coe_one]; exact (div_le_one h_le_hyp_14468).2 h_le_hyp_3292
  have h_le_hyp_8998 : (c0 : ℝ) ≤ 1 := by exact_mod_cast h_norm_le_hyp_122
  obtain ⟨γ, hγ⟩ : ∃ γ : ℤ → ℝ → ℝ≥0,
      γ = fun (j : ℤ) (μ : ℝ) => IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) (μ / (l * Real.exp ((j : ℝ) * h))) := ⟨_, rfl⟩
  have h_step_hyp_26646 : ∀ j, Measurable (γ j) := fun j => by
    rw [hγ]; exact (measurable_le_lem_52 η CoreArithmeticNs428).comp (measurable_id.div_const _)
  have h_coeff_hyp_50 : ∀ j μ, γ j μ ≤ 1 := fun j μ => by
    rw [hγ, ← NNReal.coe_le_coe]
    have := he.prop_fld_982 (μ / (l * Real.exp ((j : ℝ) * h)))
    show (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) (μ / (l * Real.exp ((j : ℝ) * h))) : ℝ) ≤ ((1 : ℝ≥0) : ℝ)
    rw [NNReal.coe_one]
    linarith
  have hI0 : 0 ≤ (∫ x, (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) := integral_nonneg fun x => he.nonneg x
  have hI1 : (∫ x, (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) ≤ 1 := integral_le_lem_78 he hη val_fld_128
  have h_step_hyp_24042 : ∀ j ∈ Finset.Ico j₁ j₂, w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 (γ j)) β
      (fun _ => q) (l * Real.exp ((j : ℝ) * h) * (∫ x, (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * CoreArithmeticNs428 ^ c₁) (CoreArithmeticNs428 ^ c₁ / S) := by
    intro j hjm
    rw [hγ]
    exact hc₁ (c₁ + 70) (by omega) w ω β S G CoreArithmeticNs428 η _ (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) Y b q hreg prop_fld_2202 hL h_mem_hyp_2646 h_eq_hyp_7112 hLc hη val_fld_128 h_step_hyp_16868 (hl j hjm).1
      (hl j hjm).2 hY hG hW hT hb hlb h_eq_hyp_5914 hbq (hqz.trans hz)
  have h_coeff_hyp_82 : ∀ j ∈ Finset.Ico j₁ j₂, 0 ≤ (l * Real.exp ((j : ℝ) * h) * (∫ x, (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * CoreArithmeticNs428 ^ c₁) ∧ (l * Real.exp ((j : ℝ) * h) * (∫ x, (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * CoreArithmeticNs428 ^ c₁) ≤ 2 * (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) * S := by
    intro j hjm
    have h_ne_zero_hyp_608 : 0 ≤ l * Real.exp ((j : ℝ) * h) := mul_nonneg h_lt_hyp_852.le (Real.exp_pos _).le
    have hla := (hl j hjm).2
    refine ⟨add_nonneg (mul_nonneg (mul_nonneg h_ne_zero_hyp_608 hI0) h_log_lt_hyp_62) (mul_nonneg h_ne_zero_hyp_608 (pow_nonneg h_le_hyp_4022.le _)), ?_⟩
    have e1 : l * Real.exp ((j : ℝ) * h) * (∫ x, (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) ≤ (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) * 1 := mul_le_mul hla hI1 hI0 (by linarith)
    have e2 := mul_le_mul e1 h_log_le_hyp_714 h_log_lt_hyp_62 (by linarith)
    have matrix_linear_eq_lem_9940 := mul_le_mul hla h_le_hyp_3678 (pow_nonneg h_le_hyp_4022.le _) (by linarith)
    linarith
  intro X hX
  have hA : ∀ j ∈ Finset.Ico j₁ j₂, w.ConvexMeasureNs1088 ω S 1 (c0 • fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 (γ j))
      (fun α o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X α o)) ((c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * CoreArithmeticNs428 ^ c₁)) ((c0 : ℝ) * (CoreArithmeticNs428 ^ c₁ / S)) := fun j hjm =>
    (h_step_hyp_24042 j hjm X hX).artin_galois_prop_of_prime_lem_68 hS0.le hreg.2.1 (fun P _ _ => convex_measure_prop_of_measurable_lem_54 (h_step_hyp_26646 j) (h_coeff_hyp_50 j)) h_norm_le_hyp_122
  have h_eq_hyp_1204 : ∀ j ∈ Finset.Ico j₁ j₂, w.ArtinGaloisNs2378 ω S 1 (c0 • fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 (γ j))
      (fun α o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X α o)) := by
    intro j _
    have : (c0 • fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 (γ j)) =
        fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ => c0 * γ j μ := by
      simpa using prime_sum_mem_lem_2 {j} c0 γ
    rw [this]
    exact artin_galois_prop_lem_3100 w hS1 hreg.2.1 (convex_measure_eq_of_measurable_log_lem ω hS1 ((h_step_hyp_26646 j).const_mul c0)
      (fun μ => mul_le_one' h_norm_le_hyp_122 (h_coeff_hyp_50 j μ)) (by simpa using hS1) h_log_le_hyp_12) h_eq_hyp_5914 hX
  have hgm : Measurable fun μ => ∑ j ∈ Finset.Ico j₁ j₂, c0 * γ j μ :=
    Finset.measurable_sum _ fun j _ => (h_step_hyp_26646 j).const_mul c0
  have h_step_hyp_3412 : ∀ μ, ∑ j ∈ Finset.Ico j₁ j₂, c0 * γ j μ ≤ ((Finset.Ico j₁ j₂).card : ℝ≥0) := fun μ => by
    simpa using Finset.sum_le_card_nsmul (Finset.Ico j₁ j₂) (fun j => c0 * γ j μ) 1
      (fun j _ => mul_le_one' h_norm_le_hyp_122 (h_coeff_hyp_50 j μ))
  have h_step_hyp_2866 : (((Finset.Ico j₁ j₂).card : ℝ≥0) : ℝ) ≤ S := by
    rw [NNReal.coe_natCast, hcard]; exact h_step_hyp_52528
  have h_step_hyp_61692 := convex_measure_eq_of_measurable_log_lem ω hS1 hgm h_step_hyp_3412 h_step_hyp_2866 h_log_le_hyp_12
  have h_step_hyp_53418 : w.ArtinGaloisNs2378 ω S 1 (∑ j ∈ Finset.Ico j₁ j₂, c0 • fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 (γ j))
      (fun α o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X α o)) := by
    rw [prime_sum_mem_lem_2]
    exact artin_galois_prop_lem_3100 w hS1 hreg.2.1 h_step_hyp_61692 h_eq_hyp_5914 hX
  have h_le_hyp_2008 : 2 * S ≤ 2 * S ^ 2 := by
    have := mul_le_mul_of_nonneg_left hS1 hS0.le
    rw [mul_one] at this
    rw [sq]
    linarith
  have h_step_hyp_6958 : 2 * S ≤ (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) := h_le_hyp_2008.trans h_le_hyp_7906
  have h_step_hyp_44220 : 2 * (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) * S ≤ (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) ^ 2 := by
    calc 2 * (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) * S = (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) * (2 * S) := by ring
      _ ≤ (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) * (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) := mul_le_mul_of_nonneg_left h_step_hyp_6958 h_ne_zero_hyp_1368.le
      _ = (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) ^ 2 := by ring
  have h_le_hyp_7698 : ∀ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * CoreArithmeticNs428 ^ c₁) ≤ G := fun j hjm =>
    ((mul_le_of_le_one_left (h_coeff_hyp_82 j hjm).1 h_le_hyp_8998).trans (h_coeff_hyp_82 j hjm).2).trans (h_step_hyp_44220.trans haG)
  have h_sum_mem_hyp_32 : ∑ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * CoreArithmeticNs428 ^ c₁) ≤ G := by
    calc ∑ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * CoreArithmeticNs428 ^ c₁) ≤ ∑ j ∈ Finset.Ico j₁ j₂, 2 * (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) * S :=
          Finset.sum_le_sum fun j hjm => (mul_le_of_le_one_left (h_coeff_hyp_82 j hjm).1 h_le_hyp_8998).trans (h_coeff_hyp_82 j hjm).2
      _ = ((Finset.Ico j₁ j₂).card : ℝ) * (2 * (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) * S) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S * (2 * (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) * S) := mul_le_mul_of_nonneg_right (hcard ▸ h_step_hyp_52528)
          (mul_nonneg (mul_nonneg (by norm_num) h_ne_zero_hyp_1368.le) hS0.le)
      _ = (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) * (2 * S ^ 2) := by ring
      _ ≤ (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) * (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) := mul_le_mul_of_nonneg_left h_le_hyp_7906 h_ne_zero_hyp_1368.le
      _ ≤ G := by rw [← sq]; exact haG
  have val_fld_2826 : ∀ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (CoreArithmeticNs428 ^ c₁ / S) ≤ 1 := fun j _ =>
    (mul_le_of_le_one_left (div_nonneg (pow_nonneg h_le_hyp_4022.le _) hS0.le) h_le_hyp_8998).trans ((div_le_one hS0).2 h_le_hyp_3678)
  have hsum := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs1088.core_arithmetic_prop_lem_8 hreg (Finset.Ico j₁ j₂) (hcard ▸ h_step_hyp_52528) h_eq_hyp_1204 h_step_hyp_53418 h_le_hyp_7698 h_sum_mem_hyp_32 val_fld_2826 hA
  rw [prime_sum_mem_lem_2] at hsum
  have zmodDef_48 : ∀ μ, ((∑ j ∈ Finset.Ico j₁ j₂, c0 * γ j μ : ℝ≥0) : ℝ) =
      ∑ j ∈ Finset.Ico j₁ j₂, (fun x => (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) (μ / (l * Real.exp ((j : ℝ) * h))) / (sumDef_574 (fun x => (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) η h) := by
    intro μ
    rw [NNReal.coe_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [NNReal.coe_mul, hc0, hγ]
    ring
  have h_step_hyp_25648 : ∀ μ, ((IsLogLtPred2 (fun x => (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) η h l j₁ j₂ μ).toNNReal : ℝ) = IsLogLtPred2 (fun x => (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) η h l j₁ j₂ μ :=
    fun μ => Real.coe_toNNReal _ (convex_measure_le_lem_3432 he hη val_fld_128 hh hh' j₁ j₂ μ)
  have h_le_hyp_8098 : 0 ≤ (((j₂ - j₁ : ℤ) : ℝ)) * h + 1 := add_nonneg (mul_nonneg (by linarith) hh.le) zero_le_one
  have h_step_hyp_33804 : η ^ 2 ≤ 1 / 25 := by
    have := mul_le_mul val_fld_128 val_fld_128 hη.le (by norm_num)
    rw [sq]; linarith
  have h_step_hyp_11380 : (coreArithmeticDef_400 η h : ℝ) * h ≤ η + h := by
    have h1 : (coreArithmeticDef_400 η h : ℝ) < η / h + 1 := Nat.ceil_lt_add_one (div_nonneg hη.le hh.le)
    have h2 : (η / h + 1) * h = η + h := by field_simp
    have h3 := mul_lt_mul_of_pos_right h1 hh
    rw [h2] at h3
    exact h3.le
  have h_log_hyp_140 : Real.log ((l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) / (l * Real.exp (((j₁ : ℝ) - coreArithmeticDef_400 η h) * h))) ≤ (((j₂ - j₁ : ℤ) : ℝ)) * h + 1 := by
    rw [mul_div_mul_left _ _ h_lt_hyp_852.ne', ← Real.exp_sub, Real.log_exp]
    push_cast
    linarith
  have hAB : (l * Real.exp (((j₁ : ℝ) - coreArithmeticDef_400 η h) * h)) ≤ (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by
      have : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj.le
      linarith [(Nat.cast_nonneg (coreArithmeticDef_400 η h) : (0 : ℝ) ≤ coreArithmeticDef_400 η h)]) hh.le)) h_lt_hyp_852.le
  have hδ : 0 ≤ 550 * h / η := div_nonneg (by linarith) hη.le
  have hr : 0 ≤ (550 * h / η * √((((j₂ - j₁ : ℤ) : ℝ)) * h + 1)) := mul_nonneg hδ (Real.sqrt_nonneg _)
  have h_eq_hyp_5886 := convex_measure_eq_of_measurable_log_lem ω hS1 (measurable_prop_lem_50 (fun x => (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) η h l j₁ j₂).real_toNNReal (B := 1)
    (fun μ => Real.toNNReal_le_one.2 (convex_measure_le_lem_3682 he hη val_fld_128 hh hh' j₁ j₂ μ)) (by simpa using hS1) h_log_le_hyp_12
  have h_step_hyp_38038 := hsum.convex_measure_prop_of_prime_sum_lem h_step_hyp_61692 h_eq_hyp_5886 hr (by
    intro P _
    simp only [Finset.univ_unique, Finset.sum_singleton, Cone.finrankSubmoduleLogDef, Finset.range_one, convexMeasureDef_644, ↓reduceIte]
    calc _ ≤ (550 * h / η) ^ 2 * Real.log ((l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) / (l * Real.exp (((j₁ : ℝ) - coreArithmeticDef_400 η h) * h))) :=
          ConvexMeasureNs1640.integral_le_of_measurable_prime_lem (mul_pos h_lt_hyp_852 (Real.exp_pos _)) hAB hδ (fun μ => by
            rw [zmodDef_48, h_step_hyp_25648]
            exact ConvexMeasureNs1640.exp_abs_sum_le_lem_4 he hη val_fld_128 hh hh' h_lt_hyp_852 j₁ j₂ μ) (fun μ coeff_ne_zero_of_val_lem => by
            refine ConvexMeasureNs1640.exp_mem_of_sum_lem he hη val_fld_128 hh hh' h_lt_hyp_852 j₁ j₂ μ fun heq => coeff_ne_zero_of_val_lem ?_
            apply NNReal.coe_injective
            rw [zmodDef_48, h_step_hyp_25648]
            exact heq)
      _ ≤ (550 * h / η) ^ 2 * ((((j₂ - j₁ : ℤ) : ℝ)) * h + 1) := mul_le_mul_of_nonneg_left h_log_hyp_140 (sq_nonneg _)
      _ = (550 * h / η * √((((j₂ - j₁ : ℤ) : ℝ)) * h + 1)) ^ 2 := by rw [mul_pow, Real.sq_sqrt h_le_hyp_8098])
  have hsplit : ∑ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * CoreArithmeticNs428 ^ c₁) =
      Real.log q * ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) * (∫ x, (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) / (sumDef_574 (fun x => (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) η h) +
        CoreArithmeticNs428 ^ c₁ * ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) / (sumDef_574 (fun x => (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) η h) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc0]
    ring
  have h1 : ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) * (∫ x, (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) / (sumDef_574 (fun x => (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) η h) ≤
      (∫ μ, IsLogLtPred2 (fun x => (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) η h l j₁ j₂ μ) + 500 * (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) * h / η ^ 2 := exp_sum_integral_le_lem_8 he hη val_fld_128 hh hh' h_lt_hyp_852 j₁ j₂
  have h2 : ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) / (sumDef_574 (fun x => (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) η h) ≤ 100 * (l * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 η h) * h)) / η :=
    exp_sum_le_lem he hη val_fld_128 hh hh' h_lt_hyp_852 j₁ j₂
  have hX1 : 0 ≤ ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) * (∫ x, (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) / (sumDef_574 (fun x => (IsConvexMeasureLePred140 CoreArithmeticNs428 (IsConvexMeasureLePred6 η) x : ℝ)) η h) :=
    Finset.sum_nonneg fun j _ => div_nonneg (mul_nonneg (mul_nonneg h_lt_hyp_852.le (Real.exp_pos _).le) hI0) h_le_hyp_14468.le
  refine h_step_hyp_38038.mono ?_ ?_
  · rw [hsplit]
    exact convex_measure_le_lem_884 c₁ hL h_ne_zero_hyp_1368 hqz h_step_hyp_21172 hX1 h1 h2 h_step_hyp_16868 h_le_hyp_14602
  · rw [Finset.sum_const, nsmul_eq_mul, hcard]
    exact convex_measure_le_lem_818 c₁ hL hS0 hK1 h_le_hyp_8998 hh.le hη (Real.sqrt_nonneg _)

end AnalyticZeroFree.Field.Quantitative

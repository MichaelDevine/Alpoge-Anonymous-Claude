module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart12
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure154
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ExpPrimeLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart38
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGalois82
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart29
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardLe910
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasurePrimePart4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
namespace ConvexMeasureNs1278
open AnalyticZeroFree.WittSubspaceNs8

section IsMatrixLinearExistsPred78
variable {w : CombinatoricsGraphNs232} {κ : ℕ} {ω : ConvexMeasureNs10} {g : CoreArithmeticNs2422} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA artinGaloisDef_970 : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]



theorem convex_measure_prop_of_measurable_lem_106 {n : ℕ} (hn : 1 ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ)
    (h_coeff_hyp_50 : ∀ μ, γ μ ≤ 1) : ConvexMeasureNs1910 n (convexMeasureDef_644 γ) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => ?_⟩, fun d μ => ?_, fun d hd => ?_⟩
  · unfold convexMeasureDef_644
    split_ifs
    · exact hγ
    · exact measurable_const
  · unfold convexMeasureDef_644
    split_ifs
    · exact h_coeff_hyp_50 μ
    · exact zero_le_one
  · simp [convexMeasureDef_644]
  · unfold convexMeasureDef_644
    split_ifs with h0
    · omega
    · rfl

theorem prime_eq_of_measurable_log_lem {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} (hn : 1 ≤ n) {ι : Type} [Fintype ι]
    {f : ι → ℝ → ℝ≥0} (hf : ∀ i, Measurable (f i)) (hf1 : ∀ i μ, f i μ ≤ 1) (hS : 1 ≤ S)
    (hc : (Fintype.card ι : ℝ) ≤ S) (hP : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    ConvexMeasureShapesNs ω S n (fun (_ : Nat.Primes) i => convexMeasureDef_644 (f i)) := by
  refine ⟨fun P _ => ⟨fun i => convex_measure_prop_of_measurable_lem_106 hn (hf i) (hf1 i), fun i d μ => ?_⟩, hc, hP⟩
  have : convexMeasureDef_644 (f i) d μ ≤ 1 := by
    unfold convexMeasureDef_644
    split_ifs
    · exact hf1 i μ
    · exact zero_le_one
  exact le_trans (by exact_mod_cast this) hS

theorem measurable_eq_lem_122 (g : CoreArithmeticNs2422) (L m A α : ℕ) (ℓ wd : ℝ) :
    Measurable fun ν => (absDef_2 A α (convexMeasureDef_718 g L m ℓ wd ν)).toNNReal := by
  have hc : Continuous (absDef_2 A α) := by
    unfold absDef_2
    fun_prop
  exact (hc.measurable.comp (measurable_le_lem_6 g L m ℓ wd)).real_toNNReal

theorem convex_measure_le_lem_944 (A α : ℕ) (x : ℝ) : (absDef_2 A α x).toNNReal ≤ 1 := by
  have : absDef_2 A α x ≤ 1 := min_le_left _ _
  exact Real.toNNReal_le_one.mpr this

theorem convex_measure_le_lem_2898 {γ : ℝ → ℝ≥0} (h_coeff_hyp_50 : ∀ μ, γ μ ≤ 1) (d : ℕ) (μ : ℝ) :
    (convexMeasureDef_644 γ d μ : ℝ) ≤ 1 := by
  have : convexMeasureDef_644 γ d μ ≤ 1 := by
    unfold convexMeasureDef_644
    split_ifs
    · exact h_coeff_hyp_50 μ
    · exact zero_le_one
  exact_mod_cast this

theorem exp_le_lem_102 {g : CoreArithmeticNs2422} {L m : ℕ} {wd : ℝ} (matrix_linear_eq_zero_lem_508 : 2 ≤ (m : ℝ)) (hj : 0 < g.convexMeasureDef_266 L)
    (h_step_hyp_31540 : g.convexMeasureDef_266 L ≤ (m : ℝ) * wd) :
    0 ≤ logDef_74 g L m ((m : ℝ) * wd) ∧
    g.convexMeasureDef_266 L / 2 * Real.exp (((logDef_74 g L m ((m : ℝ) * wd) : ℝ) + coreArithmeticDef_400 (1 / 20) ((m : ℝ) ^ 40)⁻¹) *
      ((m : ℝ) ^ 40)⁻¹) ≤ 3 * ((m : ℝ) * wd) := by
  have hm : 1 ≤ (m : ℝ) := by linarith
  have h_lt_hyp_782 : 0 < ((m : ℝ) ^ 40)⁻¹ := by positivity
  have h_le_hyp_14662 : ((m : ℝ) ^ 40)⁻¹ ≤ 2⁻¹ :=
    inv_anti₀ (by norm_num) (matrix_linear_eq_zero_lem_508.trans (le_self_pow₀ hm (by norm_num)))
  have hj2 : 0 < g.convexMeasureDef_266 L / 2 := by positivity
  have hx1 : 1 ≤ (m : ℝ) * wd / (g.convexMeasureDef_266 L / 2) := by
    rw [le_div_iff₀ hj2]
    linarith
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log ((m : ℝ) * wd / (g.convexMeasureDef_266 L / 2)) := Real.log_nonneg hx1
  have h_step_hyp_6826 : logDef_74 g L m ((m : ℝ) * wd) =
      ⌊Real.log ((m : ℝ) * wd / (g.convexMeasureDef_266 L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋ := rfl
  refine ⟨?_, ?_⟩
  · rw [h_step_hyp_6826]
    exact Int.floor_nonneg.mpr (div_nonneg diff_on_diff_exists_lem_8 h_lt_hyp_782.le)
  · have hfl : ((logDef_74 g L m ((m : ℝ) * wd) : ℤ) : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤
        Real.log ((m : ℝ) * wd / (g.convexMeasureDef_266 L / 2)) := by
      rw [h_step_hyp_6826]
      have := Int.floor_le (Real.log ((m : ℝ) * wd / (g.convexMeasureDef_266 L / 2)) / ((m : ℝ) ^ 40)⁻¹)
      rwa [le_div_iff₀ h_lt_hyp_782] at this
    have h_step_hyp_47926 : (coreArithmeticDef_400 (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤ 1 := by
      unfold coreArithmeticDef_400
      have hc := Nat.ceil_lt_add_one (show 0 ≤ (1 / 20 : ℝ) / ((m : ℝ) ^ 40)⁻¹ by positivity)
      have h2 : ((⌈(1 / 20 : ℝ) / ((m : ℝ) ^ 40)⁻¹⌉₊ : ℕ) : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤
          ((1 / 20 : ℝ) / ((m : ℝ) ^ 40)⁻¹ + 1) * ((m : ℝ) ^ 40)⁻¹ :=
        mul_le_mul_of_nonneg_right hc.le h_lt_hyp_782.le
      rw [add_mul, div_mul_cancel₀ _ h_lt_hyp_782.ne'] at h2
      linarith
    have hsum : (((logDef_74 g L m ((m : ℝ) * wd) : ℤ) : ℝ) + coreArithmeticDef_400 (1 / 20) ((m : ℝ) ^ 40)⁻¹) *
        ((m : ℝ) ^ 40)⁻¹ ≤ Real.log ((m : ℝ) * wd / (g.convexMeasureDef_266 L / 2)) + 1 := by
      rw [add_mul]
      linarith
    have hM : 0 ≤ (m : ℝ) * wd := by linarith
    calc g.convexMeasureDef_266 L / 2 * Real.exp ((((logDef_74 g L m ((m : ℝ) * wd) : ℤ) : ℝ) +
          coreArithmeticDef_400 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹)
        ≤ g.convexMeasureDef_266 L / 2 * Real.exp (Real.log ((m : ℝ) * wd / (g.convexMeasureDef_266 L / 2)) + 1) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hj2.le
      _ = (m : ℝ) * wd * Real.exp 1 := by
          rw [Real.exp_add, Real.exp_log (by linarith)]
          field_simp
      _ ≤ 3 * ((m : ℝ) * wd) := by
          have := Real.exp_one_lt_d9
          nlinarith

theorem integral_le_lem_98 {g : CoreArithmeticNs2422} {L m h : ℕ} {ℓ wd : ℝ} {iA artinGaloisDef_970 : ℕ → ℕ} (hm : 2 ≤ m)
    (hℓ : 1 ≤ ℓ) (h_deriv_hyp_20 : 0 < wd) (hj : 0 < g.convexMeasureDef_266 L) (hE : IsExpSumIntegralLePred g L m h ℓ wd iA artinGaloisDef_970) :
    ∫ μ, convexMeasureDef_718 g L m ℓ wd μ ≤ 2 * ((m : ℝ) * wd) := by
  have hle : ∀ μ, convexMeasureDef_718 g L m ℓ wd μ ≤ (Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd))).indicator 1 μ := by
    intro μ
    by_cases h1 : μ ≤ g.convexMeasureDef_266 L / 3
    · rw [hE.2.2.2.2 μ h1]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) μ
    by_cases h2 : 2 * ((m : ℝ) * wd) < μ
    · rw [convex_measure_eq_zero_lem_592 hm hℓ h_deriv_hyp_20 h2]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) μ
    have h_eq_hyp_8490 : g.convexMeasureDef_266 L / 3 < μ := lt_of_not_ge h1
    have h2' : μ ≤ 2 * ((m : ℝ) * wd) := le_of_not_gt h2
    rw [Set.indicator_of_mem (show μ ∈ Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd)) from ⟨by linarith, h2'⟩)]
    exact (convex_measure_le_lem_2094 hm hℓ μ).2
  have hint : Integrable ((Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd))).indicator (1 : ℝ → ℝ)) :=
    (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  calc ∫ μ, convexMeasureDef_718 g L m ℓ wd μ ≤ ∫ μ, (Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd))).indicator 1 μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => (convex_measure_le_lem_2094 hm hℓ μ).1) hint
          (Filter.Eventually.of_forall hle)
    _ = 2 * ((m : ℝ) * wd) := by
        rw [integral_indicator_one measurableSet_Icc, Measure.real, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal (by positivity)]

theorem convex_measure_prop_of_exp_lem_2 (h_le_hyp_14146 : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) (hE : IsExpSumIntegralLePred g L m h ℓ wd iA artinGaloisDef_970)
    (h_step_hyp_6698 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q] (hq : ConvexMeasureNs1712 κ ω m ℓ S wd (2 * m) q)
    {κ₃ : ℕ} (h_le_hyp_7688 : 10 ≤ κ₃) (h_le_hyp_14204 : κ₃ ≤ κ)
    (H : ∀ j₁ j₂ : ℤ, ConvexMeasureNs680 κ₃ ω g L m h k Y ℓ S G wd → ConvexMeasureNs1712 κ₃ ω m ℓ S wd 1 q → 0 ≤ j₁ → j₁ ≤ j₂ →
      g.convexMeasureDef_266 L / 2 * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤
        4 * ((m : ℝ) ^ 2 * wd) →
      w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => convexMeasureDef_644 fun μ =>
          (absDef_2 (2 ^ h) α (IsLogLtPred2 ((fun x => (IsConvexMeasureLePred140 (200 * ℓ) (IsConvexMeasureLePred6 (1 / 20)) x : ℝ))) (1 / 20) ((m : ℝ) ^ 40)⁻¹
            (g.convexMeasureDef_266 L / 2) j₁ j₂ μ)).toNNReal) (fun _ => q)
        ((2 : ℝ) ^ h * (Real.log q * (∫ μ, IsLogLtPred2 ((fun x => (IsConvexMeasureLePred140 (200 * ℓ) (IsConvexMeasureLePred6 (1 / 20)) x : ℝ))) (1 / 20) ((m : ℝ) ^ 40)⁻¹
            (g.convexMeasureDef_266 L / 2) j₁ j₂ μ) +
          g.convexMeasureDef_266 L / 2 * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) *
            (200 * ℓ) ^ κ₃))
        ((m : ℝ) ^ 30)⁻¹) :
    w.ConvexMeasureNs74 ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) => convexMeasureDef_644 fun ν =>
              (absDef_2 (2 ^ h) (2 ^ h - 1 - ((h_step_hyp_6698 x).1 : ℕ)) (convexMeasureDef_718 g L m ℓ wd ν)).toNNReal) (fun _ => q)
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31)
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) := by
  classical
  have hreg := h_le_hyp_14146.artin_galois_eq_lem_2404
  have h_eq_hyp_4568 := h_le_hyp_14146.prop_fld_1102
  have h_le_hyp_12986 : (10 : ℝ) ^ 6 ≤ m := h_le_hyp_14146.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_le_hyp_12986
  have h_le_hyp_14716 : (2 : ℝ) ≤ m := le_trans (by norm_num) h_le_hyp_12986
  have matrix_linear_eq_zero_lem_508 : 2 ≤ m := by exact_mod_cast h_le_hyp_14716
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have h_le_hyp_13276 : (1 : ℝ) ≤ ℓ := by linarith [h_le_hyp_14146.prop_fld_920]
  have h_le_hyp_5018 : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have h_mem_hyp_1648 : 200 * ℓ ≤ m := le_trans (le_self_pow₀ h_le_hyp_5018 (by omega)) h_le_hyp_14146.prop_fld_428
  have h_step_hyp_57186 : (m : ℝ) ^ 13 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) h_le_hyp_14146.prop_fld_1016
  have h_le_hyp_15324 : S ^ 10 ≤ wd := core_arithmetic_le_lem_6372 h_le_hyp_14146
  have h_eq_hyp_7906 : 0 < wd := lt_of_lt_of_le (by positivity) h_le_hyp_15324
  have hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := h_le_hyp_14146.core_arithmetic_le_lem_2526
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have h_step_hyp_46682 : (2 : ℝ) ^ h * (2 : ℝ) ^ h ≤ 4 * (m : ℝ) ^ 12 := by
    have := mul_le_mul hA hA (by positivity) (by positivity)
    nlinarith
  have h_le_hyp_7274 : 4 * (m : ℝ) ^ 12 ≤ S := by
    have : 4 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 13 := by
      rw [pow_succ]
      nlinarith [pow_pos (show (0 : ℝ) < m by linarith) 12]
    linarith
  have h_card_lt_hyp_8 : (Fintype.card (Fin (2 ^ h)) : ℝ) ≤ S := by
    rw [Fintype.card_fin]
    push_cast
    nlinarith
  have h_card_le_hyp_390 : (Fintype.card (Fin (2 ^ h) × Fin (2 ^ h)) : ℝ) ≤ S := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    linarith
  have hA2 : (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S := by
    push_cast
    nlinarith
  have h_mem_hyp_3346 : ∀ n : ℕ, n ≤ 2 * m → ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
    intro n hn P hP
    have hl := h_le_hyp_14146.log_le_fld_20 P hP
    have h_ne_zero_hyp_608 : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have hn' : (n : ℝ) ≤ 2 * m := by exact_mod_cast hn
    have h_le_hyp_3214 : ℓ ≤ m := by linarith
    calc (n : ℝ) * Real.log P ≤ (2 * m) * m := mul_le_mul hn' (hl.trans h_le_hyp_3214) h_ne_zero_hyp_608 (by positivity)
      _ ≤ (m : ℝ) ^ 3 := by nlinarith [sq_nonneg (m : ℝ)]
      _ ≤ (m : ℝ) ^ 13 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := h_step_hyp_57186
  have hj : 0 < g.convexMeasureDef_266 L := by
    unfold CoreArithmeticNs2422.convexMeasureDef_266 CoreArithmeticNs2422.expDef_32
    exact mul_pos g.val_fld_5168 (Real.exp_pos _)
  have h_step_hyp_31540 : g.convexMeasureDef_266 L ≤ (m : ℝ) * wd := by
    calc g.convexMeasureDef_266 L ≤ g.convexMeasureDef_266 L * (m : ℝ) ^ (40 * κ + 2) :=
          le_mul_of_one_le_right hj.le (one_le_pow₀ hm1)
      _ ≤ wd := h_le_hyp_14146.prop_fld_1486
      _ ≤ (m : ℝ) * wd := le_mul_of_one_le_left h_eq_hyp_7906.le hm1
  obtain ⟨hj₂, matrix_linear_eq_lem_5150⟩ := exp_le_lem_102 h_le_hyp_14716 hj h_step_hyp_31540
  have h_lt_hyp_1186 : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by
    rw [sq, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hm1
  have h_le_hyp_2162 := matrix_linear_eq_lem_5150.trans (show 3 * ((m : ℝ) * wd) ≤ 4 * ((m : ℝ) ^ 2 * wd) by linarith)
  have H1 := H 0 (logDef_74 g L m ((m : ℝ) * wd)) (h_le_hyp_14146.mono h_le_hyp_7688 h_le_hyp_14204)
    (core_arithmetic_prop_lem_1334 h_le_hyp_14146 h_le_hyp_14204 (core_arithmetic_prop_lem_3564 h_le_hyp_14146 hq)) le_rfl hj₂ h_le_hyp_2162
  have hint := integral_le_lem_98 matrix_linear_eq_zero_lem_508 h_le_hyp_13276 h_eq_hyp_7906 hj hE
  have h_integrable_hyp_140 : 0 ≤ ∫ μ, convexMeasureDef_718 g L m ℓ wd μ :=
    integral_nonneg fun μ => (convex_measure_le_lem_2094 matrix_linear_eq_zero_lem_508 h_le_hyp_13276 μ).1
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_log_lt_hyp_62 : 0 ≤ Real.log q := Real.log_nonneg polynomial_rings_eq_lem_774
  have hlq : Real.log q ≤ m * ℓ ^ 2 := hq.2
  have deriv_coeff_nat_deg_le_lem_6 : (200 * ℓ) ^ κ₃ ≤ (200 * ℓ) ^ κ := pow_le_pow_right₀ h_le_hyp_5018 h_le_hyp_14204
  have hP0 : 0 ≤ (200 * ℓ) ^ κ := by positivity
  have hpow2 : 2 * ℓ ^ 2 ≤ (200 * ℓ) ^ κ := by
    calc 2 * ℓ ^ 2 ≤ (200 * ℓ) ^ 2 := by nlinarith
      _ ≤ (200 * ℓ) ^ κ := pow_le_pow_right₀ h_le_hyp_5018 (by omega)
  have prop_fld_1538 : 0 ≤ (m : ℝ) * wd := by positivity
  have h_step_hyp_4904 : 0 ≤ g.convexMeasureDef_266 L / 2 * Real.exp (((logDef_74 g L m ((m : ℝ) * wd) : ℝ) +
      coreArithmeticDef_400 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) := by positivity
  have h_eq_hyp_1326 : Real.log q * (∫ μ, convexMeasureDef_718 g L m ℓ wd μ) +
      g.convexMeasureDef_266 L / 2 * Real.exp (((logDef_74 g L m ((m : ℝ) * wd) : ℝ) +
        coreArithmeticDef_400 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) * (200 * ℓ) ^ κ₃ ≤
      5 * (m * (m * wd)) * (200 * ℓ) ^ κ := by
    have h1 : Real.log q * (∫ μ, convexMeasureDef_718 g L m ℓ wd μ) ≤ (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) :=
      mul_le_mul hlq hint h_integrable_hyp_140 (by positivity)
    have h2 := mul_le_mul matrix_linear_eq_lem_5150 deriv_coeff_nat_deg_le_lem_6 (by positivity) (by positivity)
    have h3 : (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by
      calc (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) = (m * ((m : ℝ) * wd)) * (2 * ℓ ^ 2) := by ring
        _ ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := mul_le_mul_of_nonneg_left hpow2 (by positivity)
    have h4 : 3 * ((m : ℝ) * wd) * (200 * ℓ) ^ κ ≤ 4 * (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by
      have : 3 * ((m : ℝ) * wd) ≤ 4 * (m * ((m : ℝ) * wd)) := by nlinarith
      exact mul_le_mul_of_nonneg_right this hP0
    have h5 : 0 ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by positivity
    linarith
  have val_fld_5392 := mul_le_mul_of_nonneg_left h_eq_hyp_1326 (show (0 : ℝ) ≤ 2 ^ h by positivity)
  have h_le_hyp_716 : (m : ℝ) ^ 7 ≤ wd :=
    le_trans (le_trans (pow_le_pow_right₀ hm1 (by norm_num : 7 ≤ 13)) h_step_hyp_57186)
      (le_trans (le_self_pow₀ hS1 (by norm_num)) h_le_hyp_15324)
  have h_step_hyp_41892 : 1 ≤ wd := le_trans (one_le_pow₀ hm1) h_le_hyp_716
  have h_step_hyp_1450 : (200 * ℓ) ^ κ ≤ m := h_le_hyp_14146.prop_fld_428
  have h_le_hyp_14112 : (2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ≤ G := by
    have h7 : (m : ℝ) ^ 7 ≤ wd ^ 3 := h_le_hyp_716.trans (le_self_pow₀ h_step_hyp_41892 (by norm_num))
    have h_dvd_hyp_98 : 0 ≤ (m : ℝ) ^ 8 * wd ^ 4 := by positivity
    calc (2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ))
        = ((2 : ℝ) ^ h * (2 : ℝ) ^ h) * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ) := by ring
      _ ≤ (4 * (m : ℝ) ^ 12) * (5 * (m * (m * wd)) * m) :=
          mul_le_mul h_step_hyp_46682 (mul_le_mul_of_nonneg_left h_step_hyp_1450 (by positivity)) (by positivity) (by positivity)
      _ = 20 * ((m : ℝ) ^ 8 * wd) * (m : ℝ) ^ 7 := by ring
      _ ≤ 20 * ((m : ℝ) ^ 8 * wd) * wd ^ 3 := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = 20 * ((m : ℝ) ^ 8 * wd ^ 4) := by ring
      _ ≤ 256 * ((m : ℝ) ^ 8 * wd ^ 4) := by nlinarith
      _ = (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by ring
      _ ≤ G := h_le_hyp_14146.prop_fld_36
  have h_step_hyp_15660 : (2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ) ≤ G :=
    le_trans (le_mul_of_one_le_left (by positivity) hA1) h_le_hyp_14112
  have hmeas : ∀ α : ℕ, Measurable fun ν => (absDef_2 (2 ^ h) α (convexMeasureDef_718 g L m ℓ wd ν)).toNNReal :=
    fun α => measurable_eq_lem_122 g L m (2 ^ h) α ℓ wd
  have h_val_hyp_138 : ∀ (α : ℕ) μ, (absDef_2 (2 ^ h) α (convexMeasureDef_718 g L m ℓ wd μ)).toNNReal ≤ 1 :=
    fun α μ => convex_measure_le_lem_944 _ _ _
  have H2 : w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => convexMeasureDef_644 fun ν =>
      (absDef_2 (2 ^ h) α (convexMeasureDef_718 g L m ℓ wd ν)).toNNReal) (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ :=
    CombinatoricsGraphNs232.ConvexMeasureNs74.mono' H1 val_fld_5392 le_rfl
  have h_step_hyp_32506 : ConvexMeasureShapesNs ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => convexMeasureDef_644 fun ν =>
      (absDef_2 (2 ^ h) α (convexMeasureDef_718 g L m ℓ wd ν)).toNNReal) :=
    prime_eq_of_measurable_log_lem le_rfl (fun α => hmeas α) (fun α => h_val_hyp_138 α) hS1 h_card_lt_hyp_8 (h_mem_hyp_3346 1 (by omega))
  have MatrixLinearNs1458 : w.ConvexMeasureNs74 ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => convexMeasureDef_644 fun ν =>
      (absDef_2 (2 ^ h) α (convexMeasureDef_718 g L m ℓ wd ν)).toNNReal) (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ :=
    fun X hX => CombinatoricsGraphNs232.ConvexMeasureNs1088.core_arithmetic_prop_lem_18 (by omega) h_step_hyp_32506 (H2 X hX)
  have h_step_hyp_13738 : ConvexMeasureShapesNs ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => convexMeasureDef_644 fun ν =>
      (absDef_2 (2 ^ h) α (convexMeasureDef_718 g L m ℓ wd ν)).toNNReal) :=
    prime_eq_of_measurable_log_lem (by omega) (fun α => hmeas α) (fun α => h_val_hyp_138 α) hS1 h_card_lt_hyp_8 (h_mem_hyp_3346 (2 * m) le_rfl)
  have ArtinGaloisNs2688 : w.ConvexMeasureNs74 ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => convexMeasureDef_644 fun ν =>
      (absDef_2 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (convexMeasureDef_718 g L m ℓ wd ν)).toNNReal) (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ := by
    refine ConvexMeasureNs618.convex_measure_prop_of_prime_lem_52 Fin.revPerm (fun _ => rfl) h_step_hyp_13738 (fun P _ α => ?_) MatrixLinearNs1458
    have hα := α.isLt
    have h_step_hyp_32032 : 2 ^ h - 1 - ((Fin.revPerm α : Fin (2 ^ h)) : ℕ) = (α : ℕ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    simp only [h_step_hyp_32032]
  have PolynomialRingsNs1640 := CombinatoricsGraphNs232.ConvexMeasureNs74.sum_prod_mem_of_mvpoly_poly_lem (w := w) hreg (A := 2 ^ h) hA2
    (s := fun (_ : Fin (2 ^ h)) (_ : Nat.Primes) (α : Fin (2 ^ h)) => convexMeasureDef_644 fun ν =>
      (absDef_2 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (convexMeasureDef_718 g L m ℓ wd ν)).toNNReal)
    (q := fun _ _ => q) (B := fun _ => (2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ))
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) (fun _ => h_step_hyp_15660)
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact h_le_hyp_14112)
    (fun _ => inv_le_one_of_one_le₀ (one_le_pow₀ hm1))
    (fun _ P _ α => convex_measure_prop_of_measurable_lem_106 (by omega) (hmeas _) (h_val_hyp_138 _))
    (fun _ P α d μ => convex_measure_le_lem_2898 (h_val_hyp_138 _) d μ)
    (artin_galois_le_of_card_lem_28 h_le_hyp_14146 hq (Fin (2 ^ h) × Fin (2 ^ h))).1 (fun _ => ArtinGaloisNs2688)
  have h_step_hyp_53200 : ConvexMeasureShapesNs ω S (2 * m) (fun (_ : Nat.Primes) (y : Fin (2 ^ h) × Fin (2 ^ h)) => convexMeasureDef_644 fun ν =>
      (absDef_2 (2 ^ h) (2 ^ h - 1 - (y.1 : ℕ)) (convexMeasureDef_718 g L m ℓ wd ν)).toNNReal) :=
    prime_eq_of_measurable_log_lem (by omega) (fun y => hmeas _) (fun y => h_val_hyp_138 _) hS1 h_card_le_hyp_390 (h_mem_hyp_3346 (2 * m) le_rfl)
  have ArtinGaloisNs122 := ConvexMeasureNs618.convex_measure_prop_of_prime_lem_52 h_step_hyp_6698.symm (q := fun _ => q) (fun _ => rfl) h_step_hyp_53200
    (a' := fun (_ : Nat.Primes) (x : σ) => convexMeasureDef_644 fun ν =>
      (absDef_2 (2 ^ h) (2 ^ h - 1 - ((h_step_hyp_6698 x).1 : ℕ)) (convexMeasureDef_718 g L m ℓ wd ν)).toNNReal)
    (fun P _ y => by simp only [Equiv.apply_symm_apply]) PolynomialRingsNs1640
  refine CombinatoricsGraphNs232.ConvexMeasureNs74.mono' ArtinGaloisNs122 (le_of_eq ?_) (le_of_eq ?_)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

end IsMatrixLinearExistsPred78

end ConvexMeasureNs1278
end AnalyticZeroFree

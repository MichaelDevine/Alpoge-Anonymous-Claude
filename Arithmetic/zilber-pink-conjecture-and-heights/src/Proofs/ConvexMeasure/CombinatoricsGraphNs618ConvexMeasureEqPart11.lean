module
public import Proofs.ConvexMeasure.AnalyticZeroFreeExpLe482
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart50
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbs2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MonoPart4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs2242
open AnalyticZeroFree

theorem convex_measure_eq_of_measurable_lem_130 {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀) (hh' : h₀ ≤ (1 / 20) ^ 2 / 100)
    (j₁ j₂ : ℤ) (μ : ℝ) :
    IsLogLtPred2 (fun x => (IsConvexMeasureLePred140 (200 * ℓ) (IsConvexMeasureLePred6 (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ∈
      Set.Icc 0 1 := by
  unfold IsLogLtPred2
  split_ifs
  · exact convex_measure_mem_lem_334 (convex_measure_eq_lem_1098 (by norm_num) (by norm_num) hℓ) (by norm_num)
      (by norm_num) hh hh' j₁ j₂ _
  · exact ⟨le_rfl, zero_le_one⟩

theorem core_arithmetic_eq_zero_lem_734 {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀) (hβ : 0 < β)
    {j₁ j₂ : ℤ} {μ : ℝ} (hμ : β * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 (1 / 20) h₀) * h₀) ≤ μ) :
    IsLogLtPred2 (fun x => (IsConvexMeasureLePred140 (200 * ℓ) (IsConvexMeasureLePred6 (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ = 0 := by
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  unfold IsLogLtPred2
  simp only [hμ0, ↓reduceIte]
  apply convex_measure_eq_zero_lem_828 (convex_measure_eq_lem_1098 (by norm_num) (by norm_num) hℓ) (by norm_num) (by norm_num) hh
  intro hmem
  have h1 : ((j₂ : ℝ) + coreArithmeticDef_400 (1 / 20) h₀) * h₀ ≤ Real.log (μ / β) := by
    rw [Real.le_log_iff_exp_le (div_pos hμ0 hβ), le_div_iff₀ hβ, mul_comm]
    exact hμ
  have h2 : (j₂ : ℝ) + coreArithmeticDef_400 (1 / 20) h₀ ≤ Real.log (μ / β) / h₀ := by
    rw [le_div_iff₀ hh]; exact h1
  have h3 : j₂ + (coreArithmeticDef_400 (1 / 20) h₀ : ℤ) ≤ ⌊Real.log (μ / β) / h₀⌋ := by
    apply Int.le_floor.mpr
    push_cast
    exact h2
  exact absurd hmem.2 (not_lt.mpr h3)

theorem exp_integral_le_lem_4 {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀)
    (hh' : h₀ ≤ (1 / 20) ^ 2 / 100) (hβ : 0 < β) (j₁ j₂ : ℤ) :
    0 ≤ ∫ μ, IsLogLtPred2 (fun x => (IsConvexMeasureLePred140 (200 * ℓ) (IsConvexMeasureLePred6 (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ∧
      ∫ μ, IsLogLtPred2 (fun x => (IsConvexMeasureLePred140 (200 * ℓ) (IsConvexMeasureLePred6 (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ≤
        β * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 (1 / 20) h₀) * h₀) := by
  set t := β * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 (1 / 20) h₀) * h₀) with ht
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by positivity
  set φ := IsLogLtPred2 (fun x => (IsConvexMeasureLePred140 (200 * ℓ) (IsConvexMeasureLePred6 (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂
    with hφ
  have hmem := convex_measure_eq_of_measurable_lem_130 (β := β) hℓ hh hh' j₁ j₂
  refine ⟨integral_nonneg fun μ => (hmem μ).1, ?_⟩
  have hle : ∀ μ, φ μ ≤ (Set.Ioc 0 t).indicator (fun _ => (1 : ℝ)) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioc 0 t
    · rw [Set.indicator_of_mem hμ]; exact (hmem μ).2
    · rw [Set.indicator_of_notMem hμ]
      rcases le_or_gt μ 0 with h0 | h0
      · simp only [φ, IsLogLtPred2, not_lt.mpr h0, ↓reduceIte, le_refl]
      · have : t ≤ μ := by
          by_contra hc
          exact hμ ⟨h0, (not_le.mp hc).le⟩
        exact (core_arithmetic_eq_zero_lem_734 hℓ hh hβ this).le
  have hint : Integrable ((Set.Ioc 0 t).indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  calc ∫ μ, φ μ ≤ ∫ μ, (Set.Ioc 0 t).indicator (fun _ => (1 : ℝ)) μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => (hmem μ).1) hint
          (Filter.Eventually.of_forall hle)
    _ = t := by
        rw [integral_indicator_const _ measurableSet_Ioc]
        simp [matrix_linear_exists_lem_1318]

theorem measurable_eq_lem_236 (ℓ h₀ β : ℝ) (j₁ j₂ : ℤ) :
    Measurable (IsLogLtPred2 (fun x => (IsConvexMeasureLePred140 (200 * ℓ) (IsConvexMeasureLePred6 (1 / 20)) x : ℝ)) (1 / 20) h₀ β
      j₁ j₂) := by
  unfold IsLogLtPred2
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (measurable_of_countable
    (sumDef_582 (fun x => (IsConvexMeasureLePred140 (200 * ℓ) (IsConvexMeasureLePred6 (1 / 20)) x : ℝ)) (1 / 20) h₀ j₁ j₂)).comp
    (Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_id.div_const _)).div_const _))

theorem convex_measure_le_lem_532 {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀) (hh' : h₀ ≤ (1 / 20) ^ 2 / 100)
    (j₁ j₂ : ℤ) :
    ConvexMeasureNs1910 1 (convexMeasureDef_644 fun μ => (IsLogLtPred2 (fun x => (IsConvexMeasureLePred140 (200 * ℓ) (IsConvexMeasureLePred6 (1 / 20)) x : ℝ))
        (1 / 20) h₀ β j₁ j₂ μ).toNNReal) ∧
      ∀ n μ, ((convexMeasureDef_644 (fun μ => (IsLogLtPred2 (fun x => (IsConvexMeasureLePred140 (200 * ℓ) (IsConvexMeasureLePred6 (1 / 20)) x : ℝ))
        (1 / 20) h₀ β j₁ j₂ μ).toNNReal) n μ : ℝ≥0) : ℝ) ≤ 1 := by
  have hmem := convex_measure_eq_of_measurable_lem_130 (β := β) hℓ hh hh' j₁ j₂
  refine ⟨⟨?_, ⟨1, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro n
    simp only [convexMeasureDef_644]
    split_ifs
    · exact (measurable_eq_lem_236 ℓ h₀ β j₁ j₂).real_toNNReal
    · exact measurable_const
  · intro n μ
    simp only [convexMeasureDef_644]
    split_ifs
    · exact Real.toNNReal_le_one.mpr (hmem μ).2
    · simp
  · intro n μ
    cases n <;> simp [convexMeasureDef_644]
  · intro n hn
    simp [convexMeasureDef_644, show n ≠ 0 by omega]
  · intro n μ
    cases n
    · simp only [convexMeasureDef_644, ↓reduceIte, Real.coe_toNNReal', max_le_iff]
      exact ⟨(hmem μ).2, zero_le_one⟩
    · simp [convexMeasureDef_644]

theorem convex_measure_eq_zero_lem_956 (ℓ h₀ β : ℝ) (j : ℤ) (μ : ℝ) :
    IsLogLtPred2 (fun x => (IsConvexMeasureLePred140 (200 * ℓ) (IsConvexMeasureLePred6 (1 / 20)) x : ℝ)) (1 / 20) h₀ β j j μ = 0 := by
  unfold IsLogLtPred2 sumDef_582
  simp

theorem prime_eq_lem_238 (w : CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) {S : ℝ} (hS : 0 ≤ S) (h : ℕ) {q : ℕ} [NeZero q]
    (ℓ h₀ β : ℝ) (j : ℤ) {B e : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => convexMeasureDef_644 fun μ =>
      (absDef_2 (2 ^ h) α (IsLogLtPred2 (fun x => (IsConvexMeasureLePred140 (200 * ℓ) (IsConvexMeasureLePred6 (1 / 20)) x : ℝ)) (1 / 20)
        h₀ β j j μ)).toNNReal) (fun _ => q) B e := by
  have h_eq_hyp_9734 : (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => convexMeasureDef_644 fun μ =>
      (absDef_2 (2 ^ h) α (IsLogLtPred2 (fun x => (IsConvexMeasureLePred140 (200 * ℓ) (IsConvexMeasureLePred6 (1 / 20)) x : ℝ)) (1 / 20)
        h₀ β j j μ)).toNNReal) = 0 := by
    funext P α n μ
    simp only [convex_measure_eq_zero_lem_956, absDef_2, convexMeasureDef_644, mul_zero, zero_sub]
    split_ifs <;> simp
  rw [h_eq_hyp_9734]
  intro X _
  exact (w.artin_galois_prop_lem_682 ω hS 1 _).mono hB he

theorem prime_eq_lem_108 {h : ℕ} {φ : ℝ → ℝ} (h0 : ∀ μ, 0 ≤ φ μ) :
    (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) (n : ℕ) (μ : ℝ) =>
      min 1 (Real.toNNReal ((2 : ℝ) ^ h * ((convexMeasureDef_644 (fun μ => (φ μ).toNNReal) n μ : ℝ≥0) : ℝ) / 1 - α))) =
      fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => convexMeasureDef_644 fun μ => (absDef_2 (2 ^ h) α (φ μ)).toNNReal := by
  funext P α n μ
  have hα : (0 : ℝ) ≤ ((α : ℕ) : ℝ) := Nat.cast_nonneg _
  rcases n with _ | n
  · simp only [convexMeasureDef_644, ↓reduceIte]
    apply NNReal.coe_injective
    simp only [NNReal.coe_min, NNReal.coe_one, Real.coe_toNNReal', absDef_2, div_one, max_eq_left (h0 μ)]
    push_cast
    rw [max_eq_left (le_min zero_le_one (le_max_right _ _))]
  · simp only [convexMeasureDef_644, Nat.succ_ne_zero, ↓reduceIte, Pi.zero_apply, NNReal.coe_zero, mul_zero, zero_div,
      zero_sub]
    rw [Real.toNNReal_of_nonpos (by linarith)]
    simp

end AnalyticZeroFree.ConvexMeasureNs2242

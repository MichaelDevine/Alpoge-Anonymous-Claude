module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureIffPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMem

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

namespace ConvexMeasureNs1194
variable {L : Type} [CoreArithmeticExtendNs4 L] {y : FilteredRingGrading L} {δ R R' : ℝ}

theorem computable_exists_lem_38 (hy : ConvexMeasureNs1194 y δ R) : y.ConvexMeasureNs78 R :=
  ⟨fun _ ha => top_le_iff.1 (hy.2.1 ▸ y.anti ha), hy.2.2⟩

theorem convex_measure_le_lem_4340 (h : ∀ a, y.step a = y.step (δ * ⌈a / δ⌉)) (hR : y.ConvexMeasureNs78 R) : ConvexMeasureNs1194 y δ R :=
  ⟨h, hR.low _ le_rfl, hR.high⟩

theorem convex_measure_lt_lem_136 (hy : ConvexMeasureNs1194 y δ R) (h : R ≤ R') : ConvexMeasureNs1194 y δ R' :=
  ⟨hy.1, hy.computable_exists_lem_38.low _ (neg_le_neg h), fun a ha => hy.2.2 a (h.trans_lt ha)⟩

theorem abs_lt_lem_430 (hδ : 0 < δ) (hy : ConvexMeasureNs1194 y δ R) : ConvexMeasureNs1194 y δ (⌊R / δ⌋₊ * δ) := by
  rcases le_or_gt 0 R with hR | hR
  · refine ⟨hy.1, ?_, fun a ha => ?_⟩
    · rw [← hy.2.1, hy.1 (-R), neg_div, Int.ceil_neg, ← Int.natCast_floor_eq_floor (div_nonneg hR hδ.le)]
      simp [mul_comm]
    · rw [hy.1 a]
      refine hy.2.2 _ ?_
      have h₁ : ((⌊R / δ⌋₊ : ℤ) : ℝ) < a / δ := by rwa [lt_div_iff₀ hδ]
      have h₂ : ((⌊R / δ⌋₊ : ℤ) : ℝ) + 1 ≤ ⌈a / δ⌉ := by exact_mod_cast Int.lt_ceil.2 h₁
      have h₃ := Nat.lt_floor_add_one (R / δ)
      rw [gt_iff_lt, ← div_lt_iff₀' hδ]
      exact h₃.trans_le h₂
  · exact hy.convex_measure_lt_lem_136 (hR.le.trans (by positivity))

theorem convex_measure_eq_lem_52 (hδ : 0 < δ) (hy : ConvexMeasureNs1194 y δ R) : (range y.step).Finite := by
  refine (((finite_Icc ⌈-R / δ⌉ ⌈R / δ⌉).image fun k : ℤ => y.step (δ * k)).insert ⊥ |>.insert ⊤).subset ?_
  rintro _ ⟨a, rfl⟩
  rcases le_or_gt a (-R) with h₁ | h₁
  · simp [hy.computable_exists_lem_38.low a h₁]
  rcases le_or_gt a R with h₂ | h₂
  · refine .inr (.inr ⟨⌈a / δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, (hy.1 a).symm⟩) <;> gcongr
  · simp [hy.2.2 a h₂]

theorem convex_measure_prop_lem_10 {L' : Type} [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176) (ht) (hy : ConvexMeasureNs1194 y δ R) :
    ConvexMeasureNs1194 (FilteredRingGrading.convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) δ R := by
  refine ⟨fun a => congrArg f (hy.1 a), (congrArg f hy.2.1).trans ht, fun a ha => ?_⟩
  rw [FilteredRingGrading.convex_measure_eq_lem_466, hy.2.2 a ha]
  exact CoreArithmeticExtendNs4.core_arithmetic_le_lem_3648 (by rw [core_arithmetic_eq_lem_15176, CoreArithmeticExtendNs4.val_bot])
end ConvexMeasureNs1194

namespace FilteredRingGrading
variable {L : Type} [CoreArithmeticExtendNs4 L] {y : FilteredRingGrading L} {δ R : ℝ}

theorem convex_measure_prop_lem_984 (hδ : 0 < δ) (hR : y.ConvexMeasureNs78 R) {θ : ℝ} (hθ : θ ∈ Ico 0 δ) :
    ConvexMeasureNs1194 ((y.convex_measure_prop_lem δ θ hδ).convex_measure_eq_lem_126 (-θ)) δ (R + 2 * δ) := by
  have step : ∀ a, ((y.convex_measure_prop_lem δ θ hδ).convex_measure_eq_lem_126 (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := fun a => by simp
  refine .convex_measure_le_lem_4340 (fun a => ?_) ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [step, step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · have := Int.ceil_lt_add_one (a / δ)
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
    exact (step a).trans (hR.low _ (by linarith [hθ.2]))
  · have := Int.le_ceil (a / δ)
    rw [div_le_iff₀ hδ] at this
    exact (step a).trans (hR.high _ (by linarith [hθ.1]))

theorem integral_exists_lem_4 (hy : (range y.step).Finite) (hδ : 0 < δ) (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0)
    (hχ : ∀ a, 0 ≤ χ (y.step a)) :
    ∃ θ ∈ Ico 0 δ, ∫ a, χ ((y.convex_measure_prop_lem δ θ hδ).step a) ≤ ∫ a, χ (y.step a) := by
  obtain ⟨R, hR⟩ := convex_measure_eq_lem_3892 hy
  obtain ⟨r, hr⟩ := exists_nat_ge ((R + 2 * δ) / δ)
  rw [div_le_iff₀ hδ] at hr
  set g : ℝ → ℝ := fun u => χ (y.step (δ * u)) with hg
  have int : Integrable g := (integrable_eq_lem_136 hy χ h₀ h₁).comp_mul_left' hδ.ne'
  set G : ℝ → ℝ := fun u => ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, g (u + i) with hG
  have h_step_hyp_16532 : ∀ i : ℤ, IntegrableOn (fun u => g (u + i)) (Ico 0 1) := fun i => (int.comp_add_right i).integrableOn
  have mean : ∫ u in Ico 0 1, G u ≤ ∫ u, g u := by
    rw [hG, integral_finsetSum _ fun i _ => h_step_hyp_16532 i]
    simp only [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact sum_le_hasSum _ (fun i _ => intervalIntegral.integral_nonneg zero_le_one fun u _ => hχ _)
      int.hasSum_intervalIntegral_comp_add_int
  obtain ⟨u, hu, le⟩ := exists_le_setAverage (μ := volume) (s := Ico (0 : ℝ) 1) (f := G) (by simp) (by simp)
    (integrable_finsetSum _ fun i _ => h_step_hyp_16532 i)
  have hθ : δ * u ∈ Ico 0 δ := ⟨mul_nonneg hδ.le hu.1, mul_lt_of_lt_one_right hδ hu.2⟩
  refine ⟨δ * u, hθ, ?_⟩
  have sum := (convex_measure_prop_lem_984 hδ hR hθ).sum_integral_mem_lem_10 hδ χ h₀ h₁ hr
  have matrix_linear_mem_lem_64 : δ * ∫ u, g u = ∫ a, χ (y.step a) := by
    rw [hg, Measure.integral_comp_mul_left (fun a => χ (y.step a)), abs_of_pos (inv_pos.2 hδ), smul_eq_mul,
      mul_inv_cancel_left₀ hδ.ne']
  simp only [convex_measure_eq_zero_lem_412] at sum
  rw [integral_sub_right_eq_self (fun a => χ ((y.convex_measure_prop_lem δ (δ * u) hδ).step a))] at sum
  rw [setAverage_eq] at le
  rw [sum, ← matrix_linear_mem_lem_64]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (le.trans (by simpa using mean))) hδ.le
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [hg, hδ.ne', mul_add]
end FilteredRingGrading

namespace ConvexMeasureNs62
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {y z : A.M.F} {δ R : ℝ}
include d

theorem log_sum_le_of_prime_lem_36 (hδ : 0 < δ) (hR : δ ≤ R) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (hy : ConvexMeasureNs1194 y δ R)
    (hz : ConvexMeasureNs1194 z δ R) (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) (w : Nat.Primes → ℝ) (c : ℝ)
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) (e : ℝ) (he : 0 ≤ e) (hχ : ∀ S S', A.ConvexMeasureNs104 S → A.ConvexMeasureNs104 S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.matrixPrimeDef_8 ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    (∫ a, χ (y.step a)) + (∫ a, χ (z.step a)) + ∑' ℓ, w ℓ * A.suppSumDef ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      ∫ a, χ ((y ⊞₂ z).step a) := by
  have h := d.IsInjProdExistsPred hδ hR polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz χ h₀ w c hw e he hχ
  have hy' := hy.abs_lt_lem_430 hδ
  have hz' := hz.abs_lt_lem_430 hδ
  rw [hy'.sum_integral_mem_lem_10 hδ χ h₀ h₁ le_rfl, hz'.sum_integral_mem_lem_10 hδ χ h₀ h₁ le_rfl,
    (hy'.box hδ hz').sum_integral_mem_lem_10 hδ χ h₀ h₁ (r := 2 * ⌊R / δ⌋₊) (by push_cast; linarith), ← mul_add,
    ← Finset.sum_add_distrib]
  exact_mod_cast h

end ConvexMeasureNs62
end PlacedTensorLiouville

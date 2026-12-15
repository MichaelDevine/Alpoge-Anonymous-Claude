module

public import Proofs.ConvexMeasure.MatrixLinearNs370ZmodMem34

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs450
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {η l : ℝ}

theorem convex_measure_eq_zero_lem_594 {μ : ℝ} (hμ : μ ∈ coreArithmeticDef_804 η l) : convexMeasureDef_566 η l μ = 1 := by simp [convexMeasureDef_566, hμ]

theorem prime_eq_zero_lem_66 {μ : ℝ} (hμ : μ ∉ coreArithmeticDef_804 η l) : convexMeasureDef_566 η l μ = 0 := by simp [convexMeasureDef_566, hμ]

omit [Fact p.Prime] in
theorem convex_measure_le_lem_4258 (h : ConvexMeasureNs1122 p η l) : 0 < lo η l := mul_pos (by linarith [h.sum_le_lem_8]) (by linarith [h.val_fld_1200])

omit [Fact p.Prime] in
theorem exp_lt_lem_32 (h : ConvexMeasureNs1122 p η l) : polynomial_rings_prop_lem_12 η l = lo η l * Real.exp (absDef_16 η) := by
  have h1 : 0 < 1 - η / 4 := by linarith [h.val_fld_1200]
  rw [absDef_16, Real.exp_log (div_pos (by linarith [h.val_fld_3528]) h1), lo, polynomial_rings_prop_lem_12, mul_assoc,
    mul_div_cancel₀ _ h1.ne']

section Dist
variable (B : ConvexMeasureNs198 p M) (hm : B.m = zmodDef_38 p) (h : ConvexMeasureNs1122 p η l) {d : ArtinGaloisStruct14 p} (hd : d ≠ 0)
  {a a' : ℝ → ℝ≥0} (ha : ConvexMeasureNs1140 p a) (ha' : ConvexMeasureNs1140 p a')
private theorem integrable_prime_eq_zero_lem_2 : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := B.convex_measure_eq_zero_lem_168

private theorem integrable_lt_lem_2 (μ : ℝ) : (convexMeasureDef_566 η l μ : ℝ) ^ 2 = convexMeasureDef_566 η l μ := by
  by_cases w : μ ∈ coreArithmeticDef_804 η l <;> simp [convexMeasureDef_566, w]

private theorem integrable_abs_eq_lem_10 (n : ℕ) (c : ℝ) :
    Integrable (fun μ => c * (μ ^ n * (convexMeasureDef_566 η l μ : ℝ))) B.m := by
  refine Integrable.const_mul ?_ c
  convert ((continuous_pow n).integrableOn_Icc.mono_set (Set.Ioo_subset_Icc_self : coreArithmeticDef_804 η l ⊆ _)
    |>.integrable_indicator (measurableSet_Ioo : MeasurableSet (coreArithmeticDef_804 η l))) using 1
  · funext μ; by_cases w : μ ∈ coreArithmeticDef_804 η l <;> simp_all [convexMeasureDef_566, coreArithmeticDef_804]
  · infer_instance

include hm h in
private theorem integrable_eq_lem_88 (f : ℝ → ℝ) (A b : ℝ)
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ = (A + b * μ) * convexMeasureDef_566 η l μ) :
    ∫ μ, f μ ^ 2 ∂B.m =
      A ^ 2 * absDef_16 η + 2 * A * b * (polynomial_rings_prop_lem_12 η l - lo η l) + b ^ 2 * ((polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) / 2) := by
  obtain ⟨h0, h1, h2⟩ := hm ▸ h.integral_eq_lem_82
  have : ∫ μ, f μ ^ 2 ∂B.m = ∫ μ, A ^ 2 * (μ ^ 0 * (convexMeasureDef_566 η l μ : ℝ))
      + 2 * A * b * (μ ^ 1 * convexMeasureDef_566 η l μ) + b ^ 2 * (μ ^ 2 * convexMeasureDef_566 η l μ) ∂B.m :=
    integral_congr_ae ((integrable_prime_eq_zero_lem_2 B).mono fun μ hμ => by
      dsimp only; rw [e μ hμ, mul_pow, integrable_lt_lem_2]; ring)
  rw [this, integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul]
  · simp only [pow_zero, one_mul, pow_one, h0, h1, h2]
  all_goals first
    | exact integrable_abs_eq_lem_10 B _ _ | exact (integrable_abs_eq_lem_10 B _ _).add (integrable_abs_eq_lem_10 B _ _)

include hm h hd ha ha'
theorem convex_measure_eq_lem_4620 (A b : ℝ)
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) - a' μ = (A + b * μ) * convexMeasureDef_566 η l μ) :
    dist (B.F a d) (B.F a' d) ^ 2 =
      A ^ 2 * absDef_16 η + 2 * A * b * (polynomial_rings_prop_lem_12 η l - lo η l) + b ^ 2 * ((polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) / 2) :=
  (integral_eq_lem_438 B ha ha' hd).trans (integrable_eq_lem_88 B hm h _ A b e)

omit ha' in
theorem convex_measure_eq_lem_1562 (A b : ℝ) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) = (A + b * μ) * convexMeasureDef_566 η l μ) :
    norm_integral_eq_of_measurable_lem (B.F a d) ^ 2 =
      A ^ 2 * absDef_16 η + 2 * A * b * (polynomial_rings_prop_lem_12 η l - lo η l) + b ^ 2 * ((polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) / 2) := by
  rw [← convex_measure_eq_zero_lem_266, B.lin_indep_integral_zmod_eq_zero_lem_2 ha ha hd, ← integrable_eq_lem_88 B hm h _ A b e]
  simp only [sq]

theorem convex_measure_le_of_abs_lem {c : ℝ} (hc : 0 ≤ c)
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, |(a μ : ℝ) - a' μ| ≤ c * convexMeasureDef_566 η l μ) :
    dist (B.F a d) (B.F a' d) ≤ c * √(absDef_16 η) := by
  have key : dist (B.F a d) (B.F a' d) ^ 2 ≤ c ^ 2 * absDef_16 η := by
    rw [integral_eq_lem_438 B ha ha' hd, ← h.integral_eq_lem_82.1, ← hm, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (by simpa using integrable_abs_eq_lem_10 (η := η) (l := l) B 0 (c ^ 2))
      ((integrable_prime_eq_zero_lem_2 B).mono fun μ hμ => ?_)
    dsimp only
    rw [← integrable_lt_lem_2, ← mul_pow, ← sq_abs ((a μ : ℝ) - a' μ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (e μ hμ) 2
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt key)

end Dist

def convexMeasureDef_908 (k : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => k * γ μ - μ.toNNReal
def absDef_546 (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | γ μ ≠ 0}.indicator Real.toNNReal
variable {γ : ℝ → ℝ≥0} {k : ℕ} {μ : ℝ}
theorem convex_measure_eq_lem_1260 (hγ : ConvexMeasureNs1140 p γ) (k : ℕ) : ConvexMeasureNs1140 p (convexMeasureDef_908 k γ) :=
  ((ConvexMeasureNs1140.const (k : ℝ≥0)).mul hγ).core_arithmetic_prop_lem_12 measurable_real_toNNReal

theorem convex_measure_eq_zero_lem_422 (hγ : ConvexMeasureNs1140 p γ) : ConvexMeasureNs1140 p (absDef_546 γ) :=
  ConvexMeasureNs1140.polynomial_rings_eq_lem_6.convex_measure_prop_of_measurable_lem_4 (hγ.1 (measurableSet_singleton 0).compl)

theorem convex_measure_eq_zero_lem_104 (h : γ μ = 0) : convexMeasureDef_908 k γ μ = 0 ∧ absDef_546 γ μ = 0 := by
  simp [convexMeasureDef_908, absDef_546, h]

theorem convex_measure_eq_lem_6576 (h0 : 0 < μ) (h : 2 * μ ≤ k * (γ μ : ℝ)) :
    (convexMeasureDef_908 k γ μ : ℝ) = k * γ μ - μ ∧ (absDef_546 γ μ : ℝ) = μ := by
  have hγ : γ μ ≠ 0 := fun e => by simp [e] at h; linarith
  have le : μ.toNNReal ≤ k * γ μ := by rw [Real.toNNReal_le_iff_le_coe]; push_cast; linarith
  exact ⟨by simp [convexMeasureDef_908, NNReal.coe_sub le, h0.le], by simp [absDef_546, hγ, h0.le]⟩

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs450

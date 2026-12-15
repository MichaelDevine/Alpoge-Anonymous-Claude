module

public import Proofs.ConvexMeasure.ConvexMeasureNs450ConvexMeasureMem

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs450
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {η l : ℝ}

theorem convex_measure_eq_zero_lem_594 {μ : ℝ} (hμ : μ ∈ coreArithmeticDef_804 η l) : convexMeasureDef_566 η l μ = 1 := Set.indicator_of_mem hμ _
theorem prime_eq_zero_lem_66 {μ : ℝ} (hμ : μ ∉ coreArithmeticDef_804 η l) : convexMeasureDef_566 η l μ = 0 := Set.indicator_of_notMem hμ _
omit [Fact p.Prime] in
theorem convex_measure_le_lem_4258 (h : ConvexMeasureNs1122 p η l) : 0 < lo η l := mul_pos (by linarith [h.sqrtNormIntegralDef]) (by linarith [h.val_fld_1200])
omit [Fact p.Prime] in
theorem exp_lt_lem_32 (h : ConvexMeasureNs1122 p η l) : polynomial_rings_prop_lem_12 η l = lo η l * Real.exp (absDef_16 η) := by
  have : 0 < 1 - η / 4 := by linarith [h.val_fld_1200]
  rw [absDef_16, Real.exp_log (div_pos (by linarith [h.val_fld_3528]) this), polynomial_rings_prop_lem_12, lo, mul_assoc, mul_div_cancel₀ _ this.ne']

section Dist
variable (B : ConvexMeasureNs198 p M) (hm : B.m = zmodDef_38 p) (h : ConvexMeasureNs1122 p η l) {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) {a a' : ℝ → ℝ≥0}
  (ha : ConvexMeasureNs1140 p a) (ha' : ConvexMeasureNs1140 p a')
private theorem integrable_prime_eq_zero_lem_2 : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := B.convex_measure_eq_zero_lem_168
private theorem integrable_abs_eq_lem_10 (n : ℕ) : Integrable (fun μ => μ ^ n * (convexMeasureDef_566 η l μ : ℝ)) B.m := by
  refine Integrable.of_bound (C := p ^ n) (Measurable.aestronglyMeasurable
    ((measurable_id.pow_const n).mul (measurable_coe_nnreal_real.comp (convex_measure_eq_lem_6614 (p := p) η l).1))) ?_
  filter_upwards [integrable_prime_eq_zero_lem_2 B] with μ hμ
  have h0 : 0 ≤ μ := zero_le_one.trans hμ.1
  by_cases hw : μ ∈ coreArithmeticDef_804 η l
  · simpa [convex_measure_eq_zero_lem_594 hw, abs_of_nonneg h0] using pow_le_pow_left₀ h0 hμ.2.le n
  · simp [prime_eq_zero_lem_66 hw]
include hm h hd ha ha'
theorem convex_measure_eq_lem_4620 (A b : ℝ) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) - a' μ = (A + b * μ) * convexMeasureDef_566 η l μ) :
    dist (B.F a d) (B.F a' d) ^ 2 =
      A ^ 2 * absDef_16 η + 2 * A * b * (polynomial_rings_prop_lem_12 η l - lo η l) + b ^ 2 * ((polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) / 2) := by
  obtain ⟨i₀, i₁, i₂⟩ := h.integral_eq_lem_82
  have n₀ : Integrable (fun μ => (convexMeasureDef_566 η l μ : ℝ)) B.m := by simpa using integrable_abs_eq_lem_10 (η := η) (l := l) B 0
  have n₁ : Integrable (fun μ => μ * (convexMeasureDef_566 η l μ : ℝ)) B.m := by simpa using integrable_abs_eq_lem_10 (η := η) (l := l) B 1
  rw [integral_eq_lem_438 B ha ha' hd, ← i₀, ← i₁, ← i₂, ← hm, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (n₀.const_mul _) (n₁.const_mul _)]
  refine Eq.trans (integral_congr_ae ?_)
    (integral_add ((n₀.const_mul _).add (n₁.const_mul _)) ((integrable_abs_eq_lem_10 B 2).const_mul _))
  filter_upwards [integrable_prime_eq_zero_lem_2 B] with μ hμ
  rw [e μ hμ]
  by_cases hw : μ ∈ coreArithmeticDef_804 η l
  · rw [convex_measure_eq_zero_lem_594 hw, NNReal.coe_one]
    ring
  · simp [prime_eq_zero_lem_66 hw]
omit ha' in
theorem convex_measure_eq_lem_1562 (A b : ℝ) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) = (A + b * μ) * convexMeasureDef_566 η l μ) :
    norm_integral_eq_of_measurable_lem (B.F a d) ^ 2 = A ^ 2 * absDef_16 η + 2 * A * b * (polynomial_rings_prop_lem_12 η l - lo η l) + b ^ 2 * ((polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) / 2) := by
  rw [norm_integral_eq_of_measurable_lem, ← integral_ne_zero_lem_4 B hd]
  exact convex_measure_eq_lem_4620 B hm h hd ha integrable_eq_zero_lem A b fun μ hμ => by simpa using e μ hμ
theorem convex_measure_le_of_abs_lem {c : ℝ} (hc : 0 ≤ c) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, |(a μ : ℝ) - a' μ| ≤ c * convexMeasureDef_566 η l μ) :
    dist (B.F a d) (B.F a' d) ≤ c * √(absDef_16 η) := by
  have n₀ : Integrable (fun μ => (convexMeasureDef_566 η l μ : ℝ)) B.m := by simpa using integrable_abs_eq_lem_10 (η := η) (l := l) B 0
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [integral_eq_lem_438 B ha ha' hd, ← h.integral_eq_lem_82.1, ← hm, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun μ => sq_nonneg _) (n₀.const_mul _) ?_
  filter_upwards [integrable_prime_eq_zero_lem_2 B] with μ hμ
  refine (sq_le_sq.2 ((e μ hμ).trans (le_abs_self _))).trans_eq ?_
  by_cases hw : μ ∈ coreArithmeticDef_804 η l
  · simp [convex_measure_eq_zero_lem_594 hw]
  · simp [prime_eq_zero_lem_66 hw]
end Dist

def convexMeasureDef_908 (k : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => k * γ μ - μ.toNNReal
def absDef_546 (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | γ μ ≠ 0}.indicator Real.toNNReal
variable {γ : ℝ → ℝ≥0} {k : ℕ} {μ : ℝ}
theorem convex_measure_eq_lem_1260 (hγ : ConvexMeasureNs1140 p γ) (k : ℕ) : ConvexMeasureNs1140 p (convexMeasureDef_908 k γ) := (hγ.smul k).core_arithmetic_prop_lem_12 measurable_real_toNNReal
theorem convex_measure_eq_zero_lem_422 (hγ : ConvexMeasureNs1140 p γ) : ConvexMeasureNs1140 p (absDef_546 γ) :=
  ConvexMeasureNs1140.polynomial_rings_eq_lem_6.convex_measure_prop_of_measurable_lem_4 (hγ.1 (measurableSet_singleton 0).compl)
theorem convex_measure_eq_zero_lem_104 (h : γ μ = 0) : convexMeasureDef_908 k γ μ = 0 ∧ absDef_546 γ μ = 0 := by simp [convexMeasureDef_908, absDef_546, h]
theorem convex_measure_eq_lem_6576 (h0 : 0 < μ) (h : 2 * μ ≤ k * (γ μ : ℝ)) :
    (convexMeasureDef_908 k γ μ : ℝ) = k * γ μ - μ ∧ (absDef_546 γ μ : ℝ) = μ := by
  have ne : γ μ ≠ 0 := fun e => by rw [e] at h; simp at h; linarith
  have le : μ.toNNReal ≤ k * γ μ := Real.toNNReal_le_iff_le_coe.2 (by push_cast; linarith)
  rw [convexMeasureDef_908, NNReal.coe_sub le, absDef_546, Set.indicator_of_mem (show μ ∈ {μ | γ μ ≠ 0} from ne),
    Real.coe_toNNReal _ h0.le]
  exact ⟨by push_cast; rfl, rfl⟩

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs450

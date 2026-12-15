module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs884Part2
import Proofs.CoreArithmetic.CoreArithmeticNs264ConvexMeasureMemPart2

@[expose] public section

open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs884
variable {p : ℕ}

theorem measurable_prop_lem_78 (γ : ConvexMeasureNs884 (p := p)) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (A.indicator γ.1) ∧ BddAbove (A.indicator γ.1 '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨γ.2.1.indicator hA, C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self A γ.1 μ).trans (hC ⟨μ, hμ, rfl⟩)

def on (γ : ConvexMeasureNs884 (p := p)) {A : Set ℝ} (hA : MeasurableSet A) : ConvexMeasureNs884 (p := p) := ⟨_, measurable_prop_lem_78 γ hA⟩
theorem measurable_eq_lem_160 : Measurable Real.toNNReal ∧ BddAbove (Real.toNNReal '' Set.Ico 1 (p : ℝ)) := by
  refine ⟨measurable_id.real_toNNReal, (p : ℝ).toNNReal, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_le_toNNReal hμ.2.le

protected def polynomial_rings_eq_lem_6 : ConvexMeasureNs884 (p := p) := ⟨_, measurable_eq_lem_160⟩
def IsSubmoduleIffPred (γ : ConvexMeasureNs884 (p := p)) (n : ℤ) : Set ℝ := {μ | γ.1 μ = μ * (p : ℝ) ^ n}
theorem measurable_prime_lt_lem_2 (γ : ConvexMeasureNs884 (p := p)) (n : ℤ) : MeasurableSet (γ.IsSubmoduleIffPred n) :=
  measurableSet_eq_fun γ.2.1.coe_nnreal_real (measurable_id.mul_const _)

variable [Fact p.Prime] {t μ : ℝ}
theorem measurable_lt_lem_8 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt

theorem convex_measure_le_lem_748 (ht : 0 < t) (hμ : 0 < μ) : t ≤ logPrimeDef_8 p t μ ∧ logPrimeDef_8 p t μ < p * t := by
  rw [logPrimeDef_8, ite_eq_right ht.ne']
  exact CoreArithmeticNs264.convex_measure_mem_lem_12 measurable_lt_lem_8 ht hμ

theorem abs_le_lem_544 (ht : 0 ≤ t) (hμ : 0 < μ) : t ≤ logPrimeDef_8 p t μ ∧ logPrimeDef_8 p t μ ≤ p * t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [logPrimeDef_8]
  · exact (convex_measure_le_lem_748 ht hμ).imp_right le_of_lt

theorem convex_measure_eq_lem_1166 (ht : 0 < t) (hμ : 0 < μ) {n : ℤ}
    (h : t ≤ μ * (p : ℝ) ^ n ∧ μ * (p : ℝ) ^ n < p * t) :
    logPrimeDef_8 p t μ = μ * (p : ℝ) ^ n := by
  rw [logPrimeDef_8, ite_eq_right ht.ne', CoreArithmeticNs264.convex_measure_mem_lem_14 measurable_lt_lem_8 hμ (CoreArithmeticNs264.convex_measure_mem_lem_12 measurable_lt_lem_8 ht hμ) h]

theorem convex_measure_eq_lem_618 (ht : 0 < t) (hμ : 0 < μ) : logPrimeDef_8 p (logPrimeDef_8 p t μ) μ = logPrimeDef_8 p t μ := by
  have hc := ht.trans_le (convex_measure_le_lem_748 (p := p) ht hμ).1
  obtain ⟨N, e⟩ : ∃ N : ℤ, logPrimeDef_8 p t μ = μ * (p : ℝ) ^ N := ⟨_, ite_eq_right ht.ne'⟩
  rw [e] at hc ⊢
  exact convex_measure_eq_lem_1166 hc hμ ⟨le_rfl, lt_mul_of_one_lt_left hc measurable_lt_lem_8⟩

theorem convex_measure_eq_lem_1750 {t' : ℝ} (ht : 0 < t) (hμ : 0 < μ) (h : t < t') (h' : t' < p * t) :
    logPrimeDef_8 p t' μ = logPrimeDef_8 p t μ ∨ logPrimeDef_8 p t' μ = p * logPrimeDef_8 p t μ := by
  have hw := convex_measure_le_lem_748 (p := p) ht hμ
  have hp : (0 : ℝ) < p := one_pos.trans (measurable_lt_lem_8 (p := p))
  obtain ⟨N, e⟩ : ∃ N : ℤ, logPrimeDef_8 p t μ = μ * (p : ℝ) ^ N := ⟨_, ite_eq_right ht.ne'⟩
  rw [e] at hw ⊢
  by_cases hc : t' ≤ μ * (p : ℝ) ^ N
  · exact .inl (convex_measure_eq_lem_1166 (ht.trans h) hμ ⟨hc, by nlinarith⟩)
  have e' : μ * (p : ℝ) ^ (N + 1) = p * (μ * (p : ℝ) ^ N) := by rw [zpow_add_one₀ hp.ne']; ring
  exact .inr ((convex_measure_eq_lem_1166 (ht.trans h) hμ (by rw [e']; constructor <;> nlinarith)).trans e')

variable (γ : ConvexMeasureNs884 (p := p)) (hμ : μ ∈ Set.Ico (1 : ℝ) p)
include hμ
private theorem polynomial_rings_prop_of_finrank_lem : (γ.1 μ : ℝ) ≤ logPrimeDef_8 p (γ.1 μ) μ ∧ logPrimeDef_8 p (γ.1 μ) μ ≤ p * γ.1 μ :=
  abs_le_lem_544 (γ.1 μ).coe_nonneg (one_pos.trans_le hμ.1)

theorem convex_measure_le_lem_24 : (γ.primePrimeDef_2.1 μ : ℝ) = logPrimeDef_8 p (γ.1 μ) μ :=
  Real.coe_toNNReal _ ((γ.1 μ).coe_nonneg.trans (polynomial_rings_prop_of_finrank_lem γ hμ).1)

theorem convex_measure_le_lem_28 : γ.1 μ ≤ γ.primePrimeDef_2.1 μ :=
  NNReal.coe_le_coe.1 ((polynomial_rings_prop_of_finrank_lem γ hμ).1.trans_eq (convex_measure_le_lem_24 γ hμ).symm)

theorem core_arithmetic_eventually_lem : γ.primePrimeDef_2.1 μ ≤ p * γ.1 μ :=
  NNReal.coe_le_coe.1 <| by simpa [convex_measure_le_lem_24 γ hμ] using (polynomial_rings_prop_of_finrank_lem γ hμ).2

theorem convex_measure_eq_lem_3692 : γ.primePrimeDef_2.1 μ = 0 ∨ ∃ n : ℤ, γ.primePrimeDef_2.1 μ = μ * (p : ℝ) ^ n := by
  have e := convex_measure_le_lem_24 γ hμ
  unfold logPrimeDef_8 at e
  split_ifs at e
  exacts [.inl (by exact_mod_cast e), .inr ⟨_, e⟩]

theorem convex_measure_eq_lem_7642 : (γ.primePrimeDef_36.1 μ : ℝ) = max (logPrimeDef_8 p (γ.1 μ) μ - (p + 1) * γ.1 μ / 2) 0 := by
  change ((γ.primePrimeDef_2.1 μ - (p + 1) / 2 * γ.1 μ : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_sub_def, convex_measure_le_lem_24 γ hμ]
  congr 1; push_cast; ring

theorem convex_measure_eq_lem_1806 : (γ.primeDef_106.1 μ : ℝ) = max ((p + 1) * γ.1 μ / 2 - logPrimeDef_8 p (γ.1 μ) μ) 0 := by
  change (((p + 1) / 2 * γ.1 μ - γ.primePrimeDef_2.1 μ : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_sub_def, convex_measure_le_lem_24 γ hμ]
  congr 1; push_cast; ring

theorem convex_measure_eq_zero_lem_1118 : (γ.primeDef_106.1 μ - γ.primePrimeDef_36.1 μ : ℝ) = (p + 1) * γ.1 μ / 2 - logPrimeDef_8 p (γ.1 μ) μ := by
  rw [convex_measure_eq_lem_1806 γ hμ, convex_measure_eq_lem_7642 γ hμ, max_def, max_def]
  split_ifs <;> linarith

omit hμ in
theorem abs_eq_zero_lem_60 (μ : ℝ) : γ.primeDef_106.1 μ * γ.primePrimeDef_36.1 μ = 0 := by
  rcases le_total ((p + 1) / 2 * γ.1 μ) (γ.primePrimeDef_2.1 μ) with h | h
  · exact mul_eq_zero_of_left (tsub_eq_zero_of_le h) _
  · exact mul_eq_zero_of_right _ (tsub_eq_zero_of_le h)

theorem convex_measure_eq_zero_lem_308 :
    (γ.primePrimeDef_36.1 μ + γ.primeDef_106.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - logPrimeDef_8 p (γ.1 μ) μ) ^ 2 := by
  have h : (γ.primeDef_106.1 μ * γ.primePrimeDef_36.1 μ : ℝ) = 0 := by exact_mod_cast abs_eq_zero_lem_60 γ μ
  rw [← convex_measure_eq_zero_lem_1118 γ hμ]
  linear_combination 4 * h

theorem core_arithmetic_eq_lem_304 : ((p : ℝ≥0) + 1) * γ.1 μ + 2 * γ.primePrimeDef_36.1 μ = 2 * γ.primePrimeDef_2.1 μ + 2 * γ.primeDef_106.1 μ := by
  apply NNReal.coe_injective
  push_cast
  linarith [convex_measure_eq_zero_lem_1118 γ hμ, convex_measure_le_lem_24 γ hμ]

omit hμ in
theorem convex_measure_le_lem_3672 (μ : ℝ) : 2 * γ.primePrimeDef_36.1 μ ≤ ((p : ℝ≥0) + 2) * γ.primePrimeDef_2.1 μ :=
  mul_le_mul' le_add_self tsub_le_self

theorem convex_measure_le_lem_454 : 2 * γ.primeDef_106.1 μ ≤ ((p : ℝ≥0) + 2) * γ.primePrimeDef_2.1 μ := by
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [convex_measure_eq_lem_1806 γ hμ, convex_measure_le_lem_24 γ hμ, max_def]
  have h := (γ.1 μ).coe_nonneg.trans (polynomial_rings_prop_of_finrank_lem γ hμ).1
  split_ifs <;> nlinarith [(polynomial_rings_prop_of_finrank_lem γ hμ).1, mul_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) h]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs884

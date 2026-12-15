module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs794SumExistsPred70Part2

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Measure
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs794

def CoreArithmeticNs48 (ν : Measure ℝ) (g : ℝ) (m : ℝ≥0∞) : Prop := ∀ a, ν (Ico a (a + g)) ≤ m

theorem CoreArithmeticNs48.mono {ν : Measure ℝ} {g g' : ℝ} {m : ℝ≥0∞} (h : CoreArithmeticNs48 ν g m) (le : g' ≤ g) : CoreArithmeticNs48 ν g' m :=
  fun a => (measure_mono (Ico_subset_Ico_right (by linarith : a + g' ≤ a + g))).trans (h a)

theorem integral_eq_lem_84 (μ ν : Measure ℝ) [SFinite ν] (a g : ℝ) :
    (μ ∗ ν) (Ico a (a + g)) = ∫⁻ x, ν (Ico (a - x) (a - x + g)) ∂μ := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Ico,
    Measure.prod_apply (measurable_add measurableSet_Ico)]
  refine lintegral_congr fun x => congrArg ν ?_
  ext y
  simp only [mem_preimage, mem_Ico]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem CoreArithmeticNs48.convex_measure_prop_lem_1540 {ν : Measure ℝ} [SFinite ν] {g : ℝ} {m : ℝ≥0∞} (h : CoreArithmeticNs48 ν g m) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : CoreArithmeticNs48 (μ ∗ ν) g m := fun a => by
  rw [integral_eq_lem_84]
  exact (lintegral_mono fun x => h _).trans (by simp)

theorem CoreArithmeticNs48.convex_measure_prop_lem_1566 {ν : Measure ℝ} [SFinite ν] {c : ℝ} (hc : 0 ≤ c) {m : ℝ≥0∞} (h : CoreArithmeticNs48 ν (2 * c) m) :
    CoreArithmeticNs48 (ν ∗ IsSumExistsPred70 (c * (1 / 2))) c (m / 2) := fun a => by
  rw [Measure.conv_comm, integral_eq_lem_84, IsSumExistsPred70, lintegral_smul_measure, lintegral_add_measure,
    lintegral_dirac, lintegral_dirac]
  have e1 : a - -(c * (1 / 2)) = a - c * (1 / 2) + c := by ring
  have e2 : a - c * (1 / 2) + c + c = a - c * (1 / 2) + 2 * c := by ring
  have hb := h (a - c * (1 / 2))
  rw [← e2, ← Ico_union_Ico_eq_Ico (show a - c * (1 / 2) ≤ a - c * (1 / 2) + c by linarith)
      (show a - c * (1 / 2) + c ≤ a - c * (1 / 2) + c + c by linarith),
    measure_union Ico_disjoint_Ico_same measurableSet_Ico] at hb
  rw [e1]
  refine le_trans (le_of_eq ?_) (ENNReal.div_le_div_right hb 2)
  simp only [smul_eq_mul, one_div, ENNReal.div_eq_inv_mul]

def IsAbsAbsEqPred6 (c : ℕ → ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => IsAbsAbsEqPred6 c n ∗ IsSumExistsPred70 (c n * (1 / 2))

instance h_step_hyp_39004 (c : ℕ → ℝ) : ∀ n, IsProbabilityMeasure (IsAbsAbsEqPred6 c n)
  | 0 => by rw [IsAbsAbsEqPred6]; infer_instance
  | n + 1 => by have := h_step_hyp_39004 c n; rw [IsAbsAbsEqPred6]; infer_instance

variable {c : ℕ → ℝ} (pos : ∀ n, 0 ≤ c n) (h_eq_hyp_5032 : ∀ n, 2 * c (n + 1) ≤ c n)
include pos h_eq_hyp_5032

theorem abs_le_lem_2190 (n : ℕ) : CoreArithmeticNs48 (IsAbsAbsEqPred6 c n) (2 * c n) (2⁻¹ ^ n) := by
  induction n with
  | zero => intro a; rw [pow_zero]; exact prob_le_one
  | succ n ih =>
    rw [pow_succ, ← div_eq_mul_inv]
    exact (ih.convex_measure_prop_lem_1566 (pos n)).mono (h_eq_hyp_5032 n)

theorem abs_eq_lem_116 {n m : ℕ} (h : n ≤ m) : CoreArithmeticNs48 (IsAbsAbsEqPred6 c m) (2 * c n) (2⁻¹ ^ n) := by
  induction m, h using Nat.le_induction with
  | base => exact abs_le_lem_2190 pos h_eq_hyp_5032 n
  | succ m _ ih =>
    show CoreArithmeticNs48 (IsAbsAbsEqPred6 c m ∗ IsSumExistsPred70 (c m * (1 / 2))) _ _
    rw [Measure.conv_comm]
    exact ih.convex_measure_prop_lem_1540 _
end PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs794

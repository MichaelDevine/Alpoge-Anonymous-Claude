module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs794SumExistsPred70

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Measure
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs794

def CoreArithmeticNs48 (ν : Measure ℝ) (g : ℝ) (m : ℝ≥0∞) : Prop := ∀ a, ν (Ico a (a + g)) ≤ m

theorem CoreArithmeticNs48.mono {ν : Measure ℝ} {g g' : ℝ} {m : ℝ≥0∞} (h : CoreArithmeticNs48 ν g m) (le : g' ≤ g) : CoreArithmeticNs48 ν g' m :=
  fun a => (measure_mono (Ico_subset_Ico_right (by linarith))).trans (h a)

theorem integral_eq_lem_84 (μ ν : Measure ℝ) [SFinite ν] (a g : ℝ) :
    (μ ∗ ν) (Ico a (a + g)) = ∫⁻ x, ν (Ico (a - x) (a - x + g)) ∂μ := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Ico,
    Measure.prod_apply (measurable_add measurableSet_Ico)]
  refine lintegral_congr fun x => congrArg ν (Set.ext fun y => ?_)
  simp only [mem_preimage, mem_Ico]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem CoreArithmeticNs48.convex_measure_prop_lem_1540 {ν : Measure ℝ} [SFinite ν] {g : ℝ} {m : ℝ≥0∞} (h : CoreArithmeticNs48 ν g m) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : CoreArithmeticNs48 (μ ∗ ν) g m := fun a => by
  rw [integral_eq_lem_84]
  simpa using lintegral_mono (μ := μ) fun x => h (a - x)

theorem CoreArithmeticNs48.convex_measure_prop_lem_1566 {ν : Measure ℝ} [SFinite ν] {c : ℝ} (hc : 0 ≤ c) {m : ℝ≥0∞} (h : CoreArithmeticNs48 ν (2 * c) m) :
    CoreArithmeticNs48 (ν ∗ IsSumExistsPred70 (c * (1 / 2))) c (m / 2) := fun a => by
  have split : ν (Ico (a - c * (1 / 2)) (a - c * (1 / 2) + c)) + ν (Ico (a + c * (1 / 2)) (a + c * (1 / 2) + c)) =
      ν (Ico (a - c * (1 / 2)) (a - c * (1 / 2) + 2 * c)) := by
    rw [show a + c * (1 / 2) = a - c * (1 / 2) + c by ring, ← measure_union Ico_disjoint_Ico_same measurableSet_Ico,
      Ico_union_Ico_eq_Ico (by linarith) (by linarith), add_assoc, two_mul]
  rw [Measure.conv_comm, integral_eq_lem_84, IsSumExistsPred70, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac,
    lintegral_dirac, sub_neg_eq_add, split, one_div, smul_eq_mul, ← ENNReal.div_eq_inv_mul]
  exact ENNReal.div_le_div_right (h _) 2

def IsAbsAbsEqPred6 (c : ℕ → ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => IsAbsAbsEqPred6 c n ∗ IsSumExistsPred70 (c n * (1 / 2))

instance h_step_hyp_39004 (c : ℕ → ℝ) : ∀ n, IsProbabilityMeasure (IsAbsAbsEqPred6 c n)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac 0))
  | n + 1 => have := h_step_hyp_39004 c n; inferInstanceAs (IsProbabilityMeasure (IsAbsAbsEqPred6 c n ∗ _))

variable {c : ℕ → ℝ} (pos : ∀ n, 0 ≤ c n) (h_eq_hyp_5032 : ∀ n, 2 * c (n + 1) ≤ c n)
include pos h_eq_hyp_5032

theorem abs_le_lem_2190 (n : ℕ) : CoreArithmeticNs48 (IsAbsAbsEqPred6 c n) (2 * c n) (2⁻¹ ^ n) := by
  induction n with
  | zero => exact fun _ => by simpa using prob_le_one
  | succ n ih => exact pow_succ (2⁻¹ : ℝ≥0∞) n ▸ (ih.convex_measure_prop_lem_1566 (pos n)).mono (h_eq_hyp_5032 n)

theorem abs_eq_lem_116 {n m : ℕ} (h : n ≤ m) : CoreArithmeticNs48 (IsAbsAbsEqPred6 c m) (2 * c n) (2⁻¹ ^ n) := by
  induction m, h using Nat.le_induction with
  | base => exact abs_le_lem_2190 pos h_eq_hyp_5032 n
  | succ m _ ih => rw [IsAbsAbsEqPred6, Measure.conv_comm]; exact ih.convex_measure_prop_lem_1540 _
end PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs794

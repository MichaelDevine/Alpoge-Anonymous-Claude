module

public import Proofs.Measure.MeasureEnnrealNnreal

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Measure
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5076

def AuxNs96 (ν : Measure ℝ) (g : ℝ) (m : ℝ≥0∞) : Prop := ∀ a, ν (Ico a (a + g)) ≤ m

theorem AuxNs96.mono {ν : Measure ℝ} {g g' : ℝ} {m : ℝ≥0∞} (h : AuxNs96 ν g m) (le : g' ≤ g) : AuxNs96 ν g' m :=
  fun a => (measure_mono (Ico_subset_Ico_right (by linarith))).trans (h a)

theorem integral_eq_of_measure_lem (μ ν : Measure ℝ) [SFinite ν] (a g : ℝ) :
    (μ ∗ ν) (Ico a (a + g)) = ∫⁻ x, ν (Ico (a - x) (a - x + g)) ∂μ := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Ico,
    Measure.prod_apply (measurable_add measurableSet_Ico)]
  refine lintegral_congr fun x => congrArg ν (Set.ext fun y => ?_)
  simp only [mem_preimage, mem_Ico]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem AuxNs96.of_measure_ennreal_lem {ν : Measure ℝ} [SFinite ν] {g : ℝ} {m : ℝ≥0∞} (h : AuxNs96 ν g m) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : AuxNs96 (μ ∗ ν) g m := fun a => by
  rw [integral_eq_of_measure_lem]
  simpa using lintegral_mono (μ := μ) fun x => h (a - x)

theorem AuxNs96.of_measure_ennreal_lem_2 {ν : Measure ℝ} [SFinite ν] {c : ℝ} (hc : 0 ≤ c) {m : ℝ≥0∞} (h : AuxNs96 ν (2 * c) m) :
    AuxNs96 (ν ∗ aux_sym_5831 (c * (1 / 2))) c (m / 2) := fun a => by
  have split : ν (Ico (a - c * (1 / 2)) (a - c * (1 / 2) + c)) + ν (Ico (a + c * (1 / 2)) (a + c * (1 / 2) + c)) =
      ν (Ico (a - c * (1 / 2)) (a - c * (1 / 2) + 2 * c)) := by
    rw [show a + c * (1 / 2) = a - c * (1 / 2) + c by ring, ← measure_union Ico_disjoint_Ico_same measurableSet_Ico,
      Ico_union_Ico_eq_Ico (by linarith) (by linarith), add_assoc, two_mul]
  rw [Measure.conv_comm, integral_eq_of_measure_lem, aux_sym_5831, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac,
    lintegral_dirac, sub_neg_eq_add, split, one_div, smul_eq_mul, ← ENNReal.div_eq_inv_mul]
  exact ENNReal.div_le_div_right (h _) 2

def measureDef_11 (c : ℕ → ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => measureDef_11 c n ∗ aux_sym_5831 (c n * (1 / 2))

instance h_step_34468 (c : ℕ → ℝ) : ∀ n, IsProbabilityMeasure (measureDef_11 c n)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac 0))
  | n + 1 => have := h_step_34468 c n; inferInstanceAs (IsProbabilityMeasure (measureDef_11 c n ∗ _))

variable {c : ℕ → ℝ} (pos : ∀ n, 0 ≤ c n) (h_step_29159 : ∀ n, 2 * c (n + 1) ≤ c n)
include pos h_step_29159

theorem aux_lem_29440 (n : ℕ) : AuxNs96 (measureDef_11 c n) (2 * c n) (2⁻¹ ^ n) := by
  induction n with
  | zero => exact fun _ => by simpa using prob_le_one
  | succ n ih => exact pow_succ (2⁻¹ : ℝ≥0∞) n ▸ (ih.of_measure_ennreal_lem_2 (pos n)).mono (h_step_29159 n)

theorem aux_lem_2197 {n m : ℕ} (h : n ≤ m) : AuxNs96 (measureDef_11 c m) (2 * c n) (2⁻¹ ^ n) := by
  induction m, h using Nat.le_induction with
  | base => exact aux_lem_29440 pos h_step_29159 n
  | succ m _ ih => rw [measureDef_11, Measure.conv_comm]; exact ih.of_measure_ennreal_lem _
end aux_sym_4249.aux_sym_1256.AuxNs5076

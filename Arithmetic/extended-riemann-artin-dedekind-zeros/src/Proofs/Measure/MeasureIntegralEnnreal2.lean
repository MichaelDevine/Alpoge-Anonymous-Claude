module
public import Proofs.Measure.MeasureEnnrealNnreal2

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Measure
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5076

def AuxNs96 (ν : Measure ℝ) (g : ℝ) (m : ℝ≥0∞) : Prop := ∀ a, ν (Ico a (a + g)) ≤ m

theorem AuxNs96.mono {ν : Measure ℝ} {g g' : ℝ} {m : ℝ≥0∞} (h : AuxNs96 ν g m) (le : g' ≤ g) : AuxNs96 ν g' m :=
  fun a => (measure_mono (Ico_subset_Ico_right (by linarith : a + g' ≤ a + g))).trans (h a)

theorem integral_eq_of_measure_lem (μ ν : Measure ℝ) [SFinite ν] (a g : ℝ) :
    (μ ∗ ν) (Ico a (a + g)) = ∫⁻ x, ν (Ico (a - x) (a - x + g)) ∂μ := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Ico,
    Measure.prod_apply (measurable_add measurableSet_Ico)]
  refine lintegral_congr fun x => congrArg ν ?_
  ext y
  simp only [mem_preimage, mem_Ico]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem AuxNs96.of_measure_ennreal_lem {ν : Measure ℝ} [SFinite ν] {g : ℝ} {m : ℝ≥0∞} (h : AuxNs96 ν g m) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : AuxNs96 (μ ∗ ν) g m := fun a => by
  rw [integral_eq_of_measure_lem]
  exact (lintegral_mono fun x => h _).trans (by simp)

theorem AuxNs96.of_measure_ennreal_lem_2 {ν : Measure ℝ} [SFinite ν] {c : ℝ} (hc : 0 ≤ c) {m : ℝ≥0∞} (h : AuxNs96 ν (2 * c) m) :
    AuxNs96 (ν ∗ aux_sym_5831 (c * (1 / 2))) c (m / 2) := fun a => by
  rw [Measure.conv_comm, integral_eq_of_measure_lem, aux_sym_5831, lintegral_smul_measure, lintegral_add_measure,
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

def measureDef_11 (c : ℕ → ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => measureDef_11 c n ∗ aux_sym_5831 (c n * (1 / 2))

instance h_step_34468 (c : ℕ → ℝ) : ∀ n, IsProbabilityMeasure (measureDef_11 c n)
  | 0 => by rw [measureDef_11]; infer_instance
  | n + 1 => by have := h_step_34468 c n; rw [measureDef_11]; infer_instance

variable {c : ℕ → ℝ} (pos : ∀ n, 0 ≤ c n) (h_step_29159 : ∀ n, 2 * c (n + 1) ≤ c n)
include pos h_step_29159

theorem aux_lem_29440 (n : ℕ) : AuxNs96 (measureDef_11 c n) (2 * c n) (2⁻¹ ^ n) := by
  induction n with
  | zero => intro a; rw [pow_zero]; exact prob_le_one
  | succ n ih =>
    rw [pow_succ, ← div_eq_mul_inv]
    exact (ih.of_measure_ennreal_lem_2 (pos n)).mono (h_step_29159 n)

theorem aux_lem_2197 {n m : ℕ} (h : n ≤ m) : AuxNs96 (measureDef_11 c m) (2 * c n) (2⁻¹ ^ n) := by
  induction m, h using Nat.le_induction with
  | base => exact aux_lem_29440 pos h_step_29159 n
  | succ m _ ih =>
    show AuxNs96 (measureDef_11 c m ∗ aux_sym_5831 (c m * (1 / 2))) _ _
    rw [Measure.conv_comm]
    exact ih.of_measure_ennreal_lem _
end aux_sym_4249.aux_sym_1256.AuxNs5076

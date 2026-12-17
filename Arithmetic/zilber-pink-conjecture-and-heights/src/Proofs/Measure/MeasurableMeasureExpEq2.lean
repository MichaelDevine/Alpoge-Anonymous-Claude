module
public import Proofs.Measure.MeasureExpLogLe22
public import Proofs.Measure.MeasurableMeasureExp16
public import Proofs.Measure.MeasurableContinuousLogLt2
public import Proofs.Measure.MeasureIntegralFinsetLe3
public import Proofs.Measure.MeasurableLe2
public import Proofs.Measure.MeasureZmodNnreal37
public import Proofs.Measure.MeasureDistLog11
public import Proofs.Measure.MeasurableMeasureNnrealLe3
public import Proofs.Measure.MeasurableMeasureZmod62
import Proofs.Measure.MeasureFinsetCard2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.AuxNs38 aux_sym_9833.AuxNs4418

theorem aux_sym_6503.aux_eq_lem_2317 (g : aux_sym_6503) {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.aux_sym_2084 i) (hj : μ ∈ g.aux_sym_2084 j) :
    i = j := by
  have key : ∀ {i j : ℕ}, i < j → μ ∈ g.aux_sym_2084 i → μ ∈ g.aux_sym_2084 j → False := by
    intro i j hij hi hj
    have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      exact mul_le_mul_of_nonneg_right this g.fld_2681.le
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.fld_2271.le
    simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hi hj
    linarith [hi.2, hj.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key h hi hj).elim
  · exact h
  · exact (key h hj hi).elim

theorem aux_sym_6503.aux_lt_lem_283 (g : aux_sym_6503) {i : ℕ} {μ : ℝ} (hi : μ ∈ g.aux_sym_2084 i) : g.β < μ := by
  have h0 : (0 : ℝ) ≤ i * g.η := mul_nonneg (Nat.cast_nonneg i) g.fld_2681.le
  have h1 : g.β ≤ g.β * Real.exp (i * g.η) := le_mul_of_one_le_right g.fld_2271.le (Real.one_le_exp h0)
  simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hi
  linarith [hi.1]

theorem aux_sym_6503.exp_le_lem_280 (g : aux_sym_6503) {i j : ℕ} (hij : i < j) {μ : ℝ} (hi : μ ∈ g.aux_sym_2084 i) :
    μ ≤ g.β * Real.exp (j * g.η) := by
  have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    exact mul_le_mul_of_nonneg_right this g.fld_2681.le
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.fld_2271.le
  simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hi
  linarith [hi.2]

namespace AuxStruct14
variable {g : aux_sym_6503} {L : ℕ} (t : AuxStruct14 g L)

theorem aux_le_lem_8353 (j d : ℕ) (μ : ℝ) : t.nnrealFinsetIndicatorDef j d μ ≤ 1 := by
  unfold AuxStruct14.nnrealFinsetIndicatorDef
  by_cases hμ : ∃ i ∈ Finset.range j, μ ∈ g.aux_sym_2084 i
  · obtain ⟨i₀, hi₀, h_step_27829⟩ := hμ
    rw [Finset.sum_eq_single i₀]
    · split_ifs
      · simp [Set.indicator_apply, h_step_27829]
      · exact zero_le_one
    · intro b _ aux_sym_8036
      have hb : μ ∉ g.aux_sym_2084 b := fun h => aux_sym_8036 (g.aux_eq_lem_2317 h h_step_27829)
      simp [Set.indicator_apply, hb]
    · intro h
      exact absurd hi₀ h
  · push_neg at hμ
    rw [Finset.sum_eq_zero]
    · exact zero_le_one
    · intro i hi
      simp [Set.indicator_apply, hμ i hi]

theorem aux_le_lem_8284 (i : ℕ) : t.aux_sym_8131 i ≤ t.n := by
  unfold AuxStruct14.aux_sym_8131 AuxStruct14.n
  exact le_trans (Nat.sub_le _ _) (t.anti (Nat.zero_le i))

theorem aux_lem_13820 (j : ℕ) {n : ℕ} (hn : t.n ≤ n) : AuxNs5949 n (t.nnrealFinsetIndicatorDef j) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => t.aux_le_lem_8353 j d μ⟩, fun d μ => ?_, fun d hd => ?_⟩
  · unfold AuxStruct14.nnrealFinsetIndicatorDef
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases h : d < t.aux_sym_8131 i
    · simp only [h, if_true]
      exact measurable_const.indicator (by unfold aux_sym_6503.aux_sym_2084; exact measurableSet_Ioc)
    · simp only [h, if_false]
      exact measurable_const
  · unfold AuxStruct14.nnrealFinsetIndicatorDef
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : d + 1 < t.aux_sym_8131 i
    · have h2 : d < t.aux_sym_8131 i := by omega
      simp only [h1, h2, if_true, le_refl]
    · simp only [h1, if_false]
      exact bot_le
  · funext μ
    simp only [AuxStruct14.nnrealFinsetIndicatorDef, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ d < t.aux_sym_8131 i := by have := t.aux_le_lem_8284 i; omega
    simp [this]

end AuxStruct14

theorem aux_le_lem_9953 {m : ℕ} (hm : 4 ≤ m) : aux_sym_10891 (aux_sym_6783 m) ≤ m := by
  unfold aux_sym_10891 aux_sym_6783
  omega

theorem aux_eq_zero_lem_1802 {m k : ℕ} {wd r μ : ℝ} (hm : 4 ≤ m) (h_step_40688 : 0 < wd) (hr : 0 < r)
    (hk : 1 ≤ k) {i : ℕ} (hi : 2 * m ≤ i) : logFinsetSumDef_17 m k wd r μ i = 0 := by
  by_cases hμ : μ ≤ r * wd / (2 * k)
  · exact aux_eq_zero_lem_216 h_step_40688 hr hk hμ i
  · push_neg at hμ
    have hpos : 0 < r * wd / (2 * k) := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    have hμ0 : 0 < μ / (r * wd) := div_pos (by linarith) (mul_pos hr h_step_40688)
    have hw : (aux_sym_10891 (aux_sym_6783 m) : ℝ) ≤ m := by exact_mod_cast aux_le_lem_9953 hm
    have hmi : (2 * m : ℝ) ≤ i := by exact_mod_cast hi
    have h_step_12318 : (4 : ℝ) ≤ m := by exact_mod_cast hm
    have h_step_24235 : (aux_sym_10891 (aux_sym_6783 m) : ℝ) / 8 + 2 ≤ i := by linarith
    have h0 := aux_eq_zero_lem_151 hμ0 h_step_24235
    have h1 := aux_le_lem_903 m k h_step_40688 hr μ i
    rw [h0] at h1
    exact le_antisymm h1 (aux_le_lem_7427 m k wd r μ i)

theorem aux_lem_32353 {m k : ℕ} {wd r : ℝ} (hm : 12 ≤ m) (h_step_40688 : 0 < wd) (hr : 0 < r) (hk : 1 ≤ k)
    (A a : ℕ) :
    AuxNs5949 (2 * m) fun i μ => (aux_decl_55 A a (logFinsetSumDef_17 m k wd r μ i / logDef_8 (aux_sym_6783 m))).toNNReal := by
  have h_step_54887 : 0 < logDef_8 (aux_sym_6783 m) := MeasureIntegralNs14.aux_lt_lem_914 (by unfold aux_sym_6783; omega)
  apply of_measurable_lem_32 (g := fun μ i => aux_decl_55 A a (logFinsetSumDef_17 m k wd r μ i / logDef_8 (aux_sym_6783 m))) (C := 1)
  · intro i
    exact measurable_lem_123 A a ((measurable_lem_77 m k wd r i).div_const _)
  · intro i μ
    exact aux_le_lem_4792 A a _
  · intro μ i
    have h := aux_lem_9194 m k wd r μ (Nat.le_succ i)
    have h' : logFinsetSumDef_17 m k wd r μ (i + 1) / logDef_8 (aux_sym_6783 m) ≤
        logFinsetSumDef_17 m k wd r μ i / logDef_8 (aux_sym_6783 m) := div_le_div_of_nonneg_right h h_step_54887.le
    unfold aux_decl_55
    refine min_le_min_left _ (max_le_max ?_ le_rfl)
    have : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    nlinarith
  · intro μ i hi
    rw [aux_eq_zero_lem_1802 (by omega) h_step_40688 hr hk hi, zero_div, aux_eq_zero_lem_1044]

theorem of_measurable_lem_31 (A α : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    AuxNs5949 1 (aux_sym_8013 fun μ => (aux_decl_55 A α (φ μ)).toNNReal) :=
  of_measurable_nnreal_lem_8 (measurable_lem_123 A α hφ).real_toNNReal
    ⟨1, fun μ => by simpa using aux_le_lem_4792 A α (φ μ)⟩

section AuxNs3684
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

end AuxNs3684

end aux_sym_9833

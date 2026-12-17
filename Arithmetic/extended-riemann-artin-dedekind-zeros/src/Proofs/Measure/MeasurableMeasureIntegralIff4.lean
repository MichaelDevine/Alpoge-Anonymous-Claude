module

public import Proofs.Finset.ExpLogNnreal10
public import Proofs.Measure.MeasurableMeasureZmod34
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

namespace MeasurableMeasureNs66

theorem exp_log_iff_lem_6 {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) (k : ℤ) :
    ⌈Real.log (μ / h) / η⌉ - 1 = k ↔ h * Real.exp (k * η) < μ ∧ μ ≤ h * Real.exp ((k + 1) * η) := by
  have h_step_27654 : 0 < μ / h := div_pos hμ hh
  rw [sub_eq_iff_eq_add, Int.ceil_eq_iff]
  push_cast
  rw [add_sub_cancel_right, lt_div_iff₀ hη, div_le_iff₀ hη, Real.lt_log_iff_exp_lt h_step_27654,
    Real.log_le_iff_le_exp h_step_27654, lt_div_iff₀ hh, div_le_iff₀ hh, mul_comm (Real.exp _) h,
    mul_comm (Real.exp _) h]

theorem exp_finset_eq_lem_4 {P : aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AuxNs149 m k₀ k₁) {h η : ℝ} (hh : 0 < h)
    (hη : 0 < η) (j : ℕ) :
    (fun μ => (P.aux_sym_3831 h η j μ : ℝ)) = fun μ => ∑ k ∈ Finset.Ico k₀ k₁,
      (Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η))).indicator (fun _ => (P j k : ℝ)) μ := by
  funext μ
  by_cases hμ : 0 < μ
  · simp only [aux_sym_2427.aux_sym_3831, hμ, if_true]
    set k' := ⌈Real.log (μ / h) / η⌉ - 1 with hk'
    have hmem : ∀ k : ℤ, μ ∈ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) ↔ k = k' := by
      intro k
      rw [Set.mem_Ioc, ← exp_log_iff_lem_6 hh hη hμ k, hk', eq_comm]
    rw [Finset.sum_eq_single k']
    · rw [Set.indicator_of_mem ((hmem k').2 rfl)]
    · intro k _ hk
      rw [Set.indicator_of_notMem fun h' => hk ((hmem k).1 h')]
    · intro hk
      rw [Set.indicator_of_mem ((hmem k').2 rfl)]
      by_contra aux_sym_8036
      have h0 : P j k' ≠ 0 := fun h0 => aux_sym_8036 (by rw [h0]; rfl)
      obtain ⟨ha, hb⟩ := hP.2.2.2 j k' h0
      exact hk (Finset.mem_Ico.2 ⟨ha, hb⟩)
  · simp only [aux_sym_2427.aux_sym_3831, hμ, if_false, NNReal.coe_zero]
    refine (Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem ?_ _).symm
    intro hmem
    have hpos : 0 < h * Real.exp (k * η) := mul_pos hh (Real.exp_pos _)
    exact hμ (hpos.trans hmem.1)

end MeasurableMeasureNs66

namespace aux_sym_2427

def shift (P : aux_sym_2427) (s : ℤ) : aux_sym_2427 := fun j k => P j (k - s)

theorem aux_lem_32991 {P : aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AuxNs149 m k₀ k₁) (h η : ℝ) :
    aux_sym_9833.AuxNs5949 m (P.aux_sym_3831 h η) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact (measurable_of_countable (P j)).comp
      ((((Real.measurable_log.comp (measurable_id.div_const h)).div_const η).ceil).sub_const 1)
  · unfold aux_sym_3831
    split_ifs
    · exact hP.2.1 j _
    · exact zero_le_one
  · unfold aux_sym_3831
    split_ifs
    · exact hP.1 _ (Nat.le_succ j)
    · exact le_rfl
  · funext μ
    unfold aux_sym_3831
    split_ifs
    · exact hP.2.2.1 j _ hj
    · rfl

theorem aux_lem_25197 {P : aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AuxNs149 m k₀ k₁) (g : aux_sym_9833.aux_sym_6503) (h0 : 0 ≤ k₀)
    (h1 : k₁ ≤ g.K) : g.AuxNs4445 (P.aux_sym_3831 g.β g.η) := by
  have h_step_41141 : ∀ (i : ℕ) (μ : ℝ), μ ∈ g.aux_sym_2084 i →
      0 < μ ∧ ⌈Real.log (μ / g.β) / g.η⌉ - 1 = (i : ℤ) := by
    intro i μ hμ
    have hpos : 0 < μ := (mul_pos g.fld_2271 (Real.exp_pos _)).trans hμ.1
    refine ⟨hpos, (MeasurableMeasureNs66.exp_log_iff_lem_6 g.fld_2271 g.fld_2681 hpos i).2 ?_⟩
    push_cast
    exact hμ
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · obtain ⟨p, e⟩ := h_step_41141 i μ hμ
    obtain ⟨p', e'⟩ := h_step_41141 i μ' hμ'
    simp only [aux_sym_3831, p, p', if_true, e, e']
  · unfold aux_sym_3831
    split_ifs with hpos
    · by_contra aux_sym_8036
      set k := ⌈Real.log (μ / g.β) / g.η⌉ - 1 with hk
      obtain ⟨ha, hb⟩ := hP.2.2.2 j k aux_sym_8036
      have aux_sym_6142 : 0 ≤ k := h0.trans ha
      refine hμ k.toNat ?_ ?_
      · have : (k.toNat : ℤ) < g.K := by rw [Int.toNat_of_nonneg aux_sym_6142]; exact hb.trans_le h1
        exact_mod_cast this
      · have hc : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg aux_sym_6142
        unfold aux_sym_9833.aux_sym_6503.aux_sym_2084
        rw [hc]
        exact (MeasurableMeasureNs66.exp_log_iff_lem_6 g.fld_2271 g.fld_2681     hpos k).1 hk.symm
    · rfl

theorem exp_eq_lem_45 (P : aux_sym_2427) {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (s : ℤ) :
    P.aux_sym_3831 (h * Real.exp (s * η)) η = (P.shift s).aux_sym_3831 h η := by
  funext j μ
  unfold aux_sym_3831 shift
  split_ifs with hμ
  · congr 1
    have hl : Real.log (μ / (h * Real.exp (s * η))) / η = Real.log (μ / h) / η - s := by
      rw [div_mul_eq_div_div, Real.log_div (div_pos hμ hh).ne' (Real.exp_pos _).ne', Real.log_exp,
        sub_div, mul_div_assoc, div_self hη.ne', mul_one]
    rw [hl, Int.ceil_sub_intCast]
    ring
  · rfl

theorem integral_finset_eq_lem_6 {P : aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AuxNs149 m k₀ k₁) {h η : ℝ} (hh : 0 < h)
    (hη : 0 < η) : ∑ j ∈ Finset.range m, ∫ μ, (P.aux_sym_3831 h η j μ : ℝ) = h * P.wt η m k₀ k₁ := by
  have hj : ∀ j, ∫ μ, (P.aux_sym_3831 h η j μ : ℝ) = ∑ k ∈ Finset.Ico k₀ k₁,
      (P j k : ℝ) * (h * (Real.exp ((k + 1) * η) - Real.exp (k * η))) := by
    intro j
    rw [MeasurableMeasureNs66.exp_finset_eq_lem_4 hP hh hη j, integral_finset_sum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hle : h * Real.exp (k * η) ≤ h * Real.exp ((k + 1) * η) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hh.le
      rw [integral_indicator_const _ measurableSet_Ioc, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.2 hle), smul_eq_mul]
      ring
    · intro k _
      exact (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  simp only [hj, wt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

end aux_sym_2427

end aux_sym_10207

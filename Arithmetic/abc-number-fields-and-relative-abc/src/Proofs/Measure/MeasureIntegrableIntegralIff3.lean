import Proofs.NumberField.NumberFieldMatrixLog8

open MeasureTheory
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs5685

theorem aux_iff_lem_1529 (a : ℝ) (i : ℤ) : a ∈ Set.Ioc ((i : ℝ) - 1) i ↔ ⌈a⌉ = i := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]

theorem eq_zero_of_finset_lem_47 {A : AuxStruct6} {y : A.M.F} {R : ℕ} (hl : aux_sym_10033.AuxNs2652 y R) {n : ℤ}
    (hn : n ∉ Finset.Ioc (-(R : ℤ)) R) : A.aux_sym_377 (y.step n) = 0 := by
  rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn
  rcases hn with hn | hn
  · have h : y.step n = ⊤ := top_le_iff.1 (hl.2.1 ▸ y.anti (by exact_mod_cast hn))
    rw [h, AuxStruct6.aux_eq_zero_lem_858]
  · have h : y.step n = ⊥ := le_bot_iff.1 (hl.2.2 ▸ y.anti (by exact_mod_cast hn))
    rw [h, AuxStruct6.aux_lem_32774]

theorem finset_indicator_eq_lem {A : AuxStruct6} {y : A.M.F} {R : ℕ} (hl : aux_sym_10033.AuxNs2652 y R) (a : ℝ) :
    A.aux_sym_377 (y.step a) = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R,
      (Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => A.aux_sym_377 (y.step i)) a := by
  simp only [Set.indicator_apply, aux_iff_lem_1529, Finset.sum_ite_eq]
  rw [hl.1 a]
  split_ifs with h
  · rfl
  · exact eq_zero_of_finset_lem_47 hl h

theorem integral_indicator_eq_lem_2 (i : ℤ) (c : ℝ) :
    ∫ a, (Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => c) a = c := by
  rw [integral_indicator_const c measurableSet_Ioc, measureReal_def, Real.volume_Ioc]
  simp

end AuxNs5685

theorem aux_lem_17574 : AuxNs5685 := by
  intro A y R _ hl
  have hint : ∀ i ∈ Finset.Ioc (-(R : ℤ)) R,
      Integrable ((Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => A.aux_sym_377 (y.step i))) :=
    fun i _ => (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  rw [AuxStruct6.D, funext (AuxNs5685.finset_indicator_eq_lem hl), integral_finsetSum _ hint]
  simp only [AuxNs5685.integral_indicator_eq_lem_2]

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064

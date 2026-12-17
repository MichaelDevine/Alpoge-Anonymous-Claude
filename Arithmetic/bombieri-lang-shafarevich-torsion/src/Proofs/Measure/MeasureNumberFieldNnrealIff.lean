import Proofs.NumberField.NumberFieldNnrealFinset4

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

namespace AuxNs3749

theorem aux_iff_lem_1672 {R j : ℕ} {a : ℝ} : a ∈ Set.Ioc ((R : ℝ) - j - 1) (R - j) ↔ ⌈a⌉ = (R : ℤ) - j := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  rfl

theorem finset_indicator_eq_lem_3 (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) {p : A.F × A.F} (hp : E.aux_sym_10349 p) (a : ℝ) :
    A.aux_sym_377 ((E.aux_sym_347 p).step a) = ∑ j ∈ Finset.range (2 * E.aux_sym_5734),
      (Set.Ioc ((E.aux_sym_5734 : ℝ) - j - 1) (E.aux_sym_5734 - j)).indicator
        (fun _ => A.aux_sym_377 ((E.aux_decl_973 (j + 1)).map (aux_sym_8762 p (j + 1)))) a := by
  rw [E.aux_eq_lem_9223 hp]
  simp only [Set.indicator_apply, aux_iff_lem_1672]
  have hidx : E.aux_sym_204 a = ((E.aux_sym_5734 : ℤ) - ⌈a⌉ + 1).toNat := rfl
  generalize E.aux_sym_204 a = e at hidx ⊢
  by_cases h1 : (E.aux_sym_5734 : ℤ) < ⌈a⌉
  · obtain rfl : e = 0 := by omega
    rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by omega), AuxStruct26.Sub.aux_eq_lem_13290 (E.aux_decl_973 0) ⊥, AuxStruct26.Sub.eq_of_matrix_lem_14,
      A.aux_lem_32774]
  by_cases h2 : ⌈a⌉ ≤ -(E.aux_sym_5734 : ℤ)
  · rw [Finset.sum_eq_zero fun j hj => ite_eq_right (by simp at hj; omega), E.aux_eq_lem_4543 hp (by omega), A.aux_eq_zero_lem_858]
  · obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    rw [Finset.sum_eq_single_of_mem j (by simp; omega) fun i _ hi => ite_eq_right (by omega), ite_eq_left (by omega)]

end AuxNs3749

open AuxNs3749 in
theorem aux_lem_14420 : AuxNs3749 := by
  intro A k E p hp
  rw [AuxStruct6.D, funext (finset_indicator_eq_lem_3 A E hp), integral_finsetSum _ fun j _ =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, smul_eq_mul]
  norm_num

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802

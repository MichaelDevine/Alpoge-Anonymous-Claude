module
public import Proofs.CoreArithmetic.MatrixLinearNs8CoreArithmeticStruct524

public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

variable {ι B κ : Type*} [Fintype ι] [LinearOrder ι] [CommRing B]

private lemma card_coeff_lt_lem_2 (vertex : (ι → ℤ) → ι) (c : Finset ι → κ → matrixLinearDef_856 ι B)
    (K : Finset ι) (l : κ) (a : ι → ℤ) :
    (matrixLinearDef_1210 vertex c K l).coeff a = if vertex a ∈ K then 0 else
      (-1 : ℤ) ^ (K.filter (· < vertex a)).card • (c (insert (vertex a) K) l).coeff a :=
  rfl

omit [Fintype ι] in
private lemma card_coeff_sum_lt_lem (c : Finset ι → κ → matrixLinearDef_856 ι B) (J : Finset ι) (l : κ)
    (a : ι → ℤ) :
    (IsCardSumLtPred c J l).coeff a =
      ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (c (J.erase j) l).coeff a := by
  simp only [IsCardSumLtPred, Finset.sum_apply, Pi.smul_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]

omit [Fintype ι] in
private lemma card_lt_lem_50 {J : Finset ι} {j v : ι} (hj : j ∈ J) (core_arithmetic_eq_lem_15176 : v ∉ J) :
    (-1 : ℤ) ^ (J.filter (· < v)).card * (-1) ^ ((insert v J).filter (· < j)).card =
      -((-1) ^ (J.filter (· < j)).card * (-1) ^ ((J.erase j).filter (· < v)).card) := by
  have h_ne_hyp_74 : j ≠ v := fun h => core_arithmetic_eq_lem_15176 (h ▸ hj)
  have h_mem_hyp_2722 : ((insert v J).filter (· < j)).card =
      (J.filter (· < j)).card + if v < j then 1 else 0 := by
    rw [Finset.filter_insert]
    split_ifs
    · exact Finset.card_insert_of_notMem (by simp [core_arithmetic_eq_lem_15176])
    · rfl
  have h_card_lt_hyp_6 : ((J.erase j).filter (· < v)).card + (if j < v then 1 else 0) =
      (J.filter (· < v)).card := by
    rw [Finset.filter_erase]
    split_ifs with h
    · exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hj, h⟩)
    · rw [Finset.erase_eq_of_notMem (by simp [h]), add_zero]
  rw [h_mem_hyp_2722, ← h_card_lt_hyp_6]
  rcases h_ne_hyp_74.lt_or_gt with h | h <;> simp [h, h.not_gt, pow_add] <;> ring

theorem coeff_mem_lem_158 : CoreArithmeticStruct318 := by
  intro ι B κ _ _ _ vertex c
  funext J l
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun a => ?_)
  simp only [Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, card_coeff_sum_lt_lem,
    card_coeff_lt_lem_2]
  by_cases core_arithmetic_eq_lem_15176 : vertex a ∈ J
  · rw [ite_eq_left core_arithmetic_eq_lem_15176, add_zero, Finset.sum_eq_single_of_mem _ core_arithmetic_eq_lem_15176]
    · rw [ite_eq_right (Finset.notMem_erase _ _), Finset.insert_erase core_arithmetic_eq_lem_15176, Finset.filter_erase,
        Finset.erase_eq_of_notMem (by simp), smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩,
        one_smul]
    · intro j _ h_ne_hyp_74
      rw [ite_eq_left (Finset.mem_erase.2 ⟨Ne.symm h_ne_hyp_74, core_arithmetic_eq_lem_15176⟩), smul_zero]
  · rw [ite_eq_right core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176, Finset.erase_insert core_arithmetic_eq_lem_15176, Finset.filter_insert,
      ite_eq_right (lt_irrefl _), smul_add, smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩,
      one_smul, Finset.smul_sum, add_left_comm, ← Finset.sum_add_distrib, Finset.sum_eq_zero,
      add_zero]
    intro j hj
    have h_ne_hyp_74 : vertex a ≠ j := fun h => core_arithmetic_eq_lem_15176 (h ▸ hj)
    rw [ite_eq_right fun h => core_arithmetic_eq_lem_15176 (Finset.mem_of_mem_erase h), Finset.erase_insert_of_ne h_ne_hyp_74,
      smul_smul, smul_smul, card_lt_lem_50 hj core_arithmetic_eq_lem_15176, neg_smul, add_neg_cancel]

end Arithmetic2.AbelianHeights.MatrixLinearNs8

module
public import Proofs.Finset.FinsetCardCoeff

public section

namespace aux_sym_5167.aux_sym_6953.AuxNs41

variable {ι B κ : Type*} [Fintype ι] [LinearOrder ι] [CommRing B]

private lemma card_coeff_lt_of_finset_lem (vertex : (ι → ℤ) → ι) (c : Finset ι → κ → auxDef_7772 ι B)
    (K : Finset ι) (l : κ) (a : ι → ℤ) :
    (finsetCardCoeffDef vertex c K l).coeff a = if vertex a ∈ K then 0 else
      (-1 : ℤ) ^ (K.filter (· < vertex a)).card • (c (insert (vertex a) K) l).coeff a :=
  rfl

omit [Fintype ι] in
private lemma card_coeff_lt_of_finset_lem_3 (c : Finset ι → κ → auxDef_7772 ι B) (J : Finset ι) (l : κ)
    (a : ι → ℤ) :
    (finsetCardSumDef_6 c J l).coeff a =
      ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (c (J.erase j) l).coeff a := by
  simp only [finsetCardSumDef_6, Finset.sum_apply, Pi.smul_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]

omit [Fintype ι] in
private lemma card_lt_of_finset_lem_4 {J : Finset ι} {j v : ι} (hj : j ∈ J) (aux_sym_6589 : v ∉ J) :
    (-1 : ℤ) ^ (J.filter (· < v)).card * (-1) ^ ((insert v J).filter (· < j)).card =
      -((-1) ^ (J.filter (· < j)).card * (-1) ^ ((J.erase j).filter (· < v)).card) := by
  have h_step_9721 : j ≠ v := fun h => aux_sym_6589 (h ▸ hj)
  have h_step_35346 : ((insert v J).filter (· < j)).card =
      (J.filter (· < j)).card + if v < j then 1 else 0 := by
    rw [Finset.filter_insert]
    split_ifs
    · exact Finset.card_insert_of_notMem (by simp [aux_sym_6589])
    · rfl
  have h_step_16586 : ((J.erase j).filter (· < v)).card + (if j < v then 1 else 0) =
      (J.filter (· < v)).card := by
    rw [Finset.filter_erase]
    split_ifs with h
    · exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hj, h⟩)
    · rw [Finset.erase_eq_of_notMem (by simp [h]), add_zero]
  rw [h_step_35346, ← h_step_16586]
  rcases h_step_9721.lt_or_gt with h | h <;> simp [h, h.not_gt, pow_add] <;> ring

theorem aux_lem_22801 : finsetDef_278 := by
  intro ι B κ _ _ _ vertex c
  funext J l
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun a => ?_)
  simp only [Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, card_coeff_lt_of_finset_lem_3,
    card_coeff_lt_of_finset_lem]
  by_cases aux_sym_6589 : vertex a ∈ J
  · rw [ite_eq_left aux_sym_6589, add_zero, Finset.sum_eq_single_of_mem _ aux_sym_6589]
    · rw [ite_eq_right (Finset.notMem_erase _ _), Finset.insert_erase aux_sym_6589, Finset.filter_erase,
        Finset.erase_eq_of_notMem (by simp), smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩,
        one_smul]
    · intro j _ h_step_9721
      rw [ite_eq_left (Finset.mem_erase.2 ⟨Ne.symm h_step_9721, aux_sym_6589⟩), smul_zero]
  · rw [ite_eq_right aux_sym_6589, Finset.sum_insert aux_sym_6589, Finset.erase_insert aux_sym_6589, Finset.filter_insert,
      ite_eq_right (lt_irrefl _), smul_add, smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩,
      one_smul, Finset.smul_sum, add_left_comm, ← Finset.sum_add_distrib, Finset.sum_eq_zero,
      add_zero]
    intro j hj
    have h_step_9721 : vertex a ≠ j := fun h => aux_sym_6589 (h ▸ hj)
    rw [ite_eq_right fun h => aux_sym_6589 (Finset.mem_of_mem_erase h), Finset.erase_insert_of_ne h_step_9721,
      smul_smul, smul_smul, card_lt_of_finset_lem_4 hj aux_sym_6589, neg_smul, add_neg_cancel]

end aux_sym_5167.aux_sym_6953.AuxNs41

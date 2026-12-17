module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly9

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {ι k : Type*} [Field k]

theorem poly_of_finset_lem (a : ι → k) (s : Finset ι) : (polyFinsetProdDef_15 a s).Monic :=
  monic_prod_of_monic _ _ fun t _ => (monic_X_sub_C (a t)).pow 2

theorem poly_card_eq_of_finset_lem_3 (a : ι → k) (s : Finset ι) : (polyFinsetProdDef_15 a s).natDegree = 2 * s.card := by
  rw [polyFinsetProdDef_15, natDegree_prod_of_monic _ _ fun t _ => (monic_X_sub_C (a t)).pow 2]
  simp [mul_comm]

private theorem poly_card_le_of_finset_lem_6 (a c d : ι → k) (s : Finset ι) {t : ι} (ht : t ∈ s) :
    ((C (c t) + C (d t) * (X - C (a t))) * ∏ u ∈ s.erase t, (X - C (a u)) ^ 2).natDegree ≤
      2 * s.card - 1 := by
  have h1 : (C (c t) + C (d t) * (X - C (a t))).natDegree ≤ 1 := by compute_degree
  have h2 : (∏ u ∈ s.erase t, (X - C (a u)) ^ 2).natDegree = 2 * (s.card - 1) := by
    rw [← Finset.card_erase_of_mem ht]
    exact poly_card_eq_of_finset_lem_3 a (s.erase t)
  have h3 : 0 < s.card := Finset.card_pos.mpr ⟨t, ht⟩
  refine natDegree_mul_le.trans ?_
  omega

private theorem poly_card_eq_of_finset_lem (a : ι → k) (s : Finset ι) :
    (X * polyFinsetProdDef_15 a s).natDegree = 2 * s.card + 1 := by
  rw [monic_X.natDegree_mul (poly_of_finset_lem a s), natDegree_X, poly_card_eq_of_finset_lem_3, add_comm]

private theorem sum_prod_mem_of_finset_lem_4 (a c d : ι → k) (s : Finset ι) :
    (∑ t ∈ s, (C (c t) + C (d t) * (X - C (a t))) * ∏ u ∈ s.erase t, (X - C (a u)) ^ 2).degree <
      (X * polyFinsetProdDef_15 a s).degree := by
  refine degree_lt_degree ?_
  rw [poly_card_eq_of_finset_lem]
  refine (natDegree_sum_le_of_forall_le _ _ fun t ht => poly_card_le_of_finset_lem_6 a c d s ht).trans_lt ?_
  omega

theorem poly_of_finset_lem_2 (a c d : ι → k) (s : Finset ι) : (polyFinsetSumDef_9 a c d s).Monic :=
  (monic_X.mul (poly_of_finset_lem a s)).add_of_left (sum_prod_mem_of_finset_lem_4 a c d s)

theorem poly_card_eq_of_finset_lem_4 (a c d : ι → k) (s : Finset ι) :
    (polyFinsetSumDef_9 a c d s).natDegree = 2 * s.card + 1 := by
  rw [polyFinsetSumDef_9, natDegree_add_eq_left_of_degree_lt (sum_prod_mem_of_finset_lem_4 a c d s),
    poly_card_eq_of_finset_lem]

theorem eval_eq_of_finset_lem (a c d : ι → k) (s : Finset ι) {x : k} (hx : ∀ t ∈ s, x ≠ a t) :
    (polyFinsetSumDef_9 a c d s).eval x = (polyFinsetProdDef_15 a s).eval x * finsetSumDef_123 a c d s x := by
  have hD : ∀ t ∈ s,
      (polyFinsetProdDef_15 a s).eval x = (∏ u ∈ s.erase t, (x - a u) ^ 2) * (x - a t) ^ 2 := by
    intro t ht
    simp only [polyFinsetProdDef_15, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    rw [Finset.prod_erase_mul _ _ ht]
  simp only [polyFinsetSumDef_9, finsetSumDef_123, eval_add, eval_mul, eval_X, eval_finsetSum, eval_prod, eval_pow,
    eval_sub, eval_C]
  rw [mul_add, mul_comm (eval x (polyFinsetProdDef_15 a s)) x, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hxt : x - a t ≠ 0 := sub_ne_zero.mpr (hx t ht)
  rw [hD t ht]
  field_simp

end AuxNs3019.AuxNs273

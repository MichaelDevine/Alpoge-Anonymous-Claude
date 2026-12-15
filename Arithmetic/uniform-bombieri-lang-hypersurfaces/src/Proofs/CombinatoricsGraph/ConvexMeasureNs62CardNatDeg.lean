module
public import Proofs.AbelianHeights.ConvexMeasureNs62Sum532

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {ι k : Type*} [Field k]

theorem card_nat_deg_eq_lem_10 (a : ι → k) (s : Finset ι) : (prodDef_124 a s).Monic :=
  monic_prod_of_monic _ _ fun t _ => (monic_X_sub_C (a t)).pow 2

theorem card_nat_deg_prod_le_lem_10 (a : ι → k) (s : Finset ι) : (prodDef_124 a s).natDegree = 2 * s.card := by
  rw [prodDef_124, natDegree_prod_of_monic _ _ fun t _ => (monic_X_sub_C (a t)).pow 2]
  simp [mul_comm]

private theorem card_nat_deg_prod_le_lem_4 (a c d : ι → k) (s : Finset ι) {t : ι} (ht : t ∈ s) :
    ((C (c t) + C (d t) * (X - C (a t))) * ∏ u ∈ s.erase t, (X - C (a u)) ^ 2).natDegree ≤
      2 * s.card - 1 := by
  have h1 : (C (c t) + C (d t) * (X - C (a t))).natDegree ≤ 1 := by compute_degree
  have h2 : (∏ u ∈ s.erase t, (X - C (a u)) ^ 2).natDegree = 2 * (s.card - 1) := by
    rw [← Finset.card_erase_of_mem ht]
    exact card_nat_deg_prod_le_lem_10 a (s.erase t)
  have h3 : 0 < s.card := Finset.card_pos.mpr ⟨t, ht⟩
  refine natDegree_mul_le.trans ?_
  omega

private theorem card_nat_deg_eq_lem_12 (a : ι → k) (s : Finset ι) :
    (X * prodDef_124 a s).natDegree = 2 * s.card + 1 := by
  rw [monic_X.natDegree_mul (card_nat_deg_eq_lem_10 a s), natDegree_X, card_nat_deg_prod_le_lem_10, add_comm]

private theorem deg_sum_prod_lt_lem (a c d : ι → k) (s : Finset ι) :
    (∑ t ∈ s, (C (c t) + C (d t) * (X - C (a t))) * ∏ u ∈ s.erase t, (X - C (a u)) ^ 2).degree <
      (X * prodDef_124 a s).degree := by
  refine degree_lt_degree ?_
  rw [card_nat_deg_eq_lem_12]
  refine (natDegree_sum_le_of_forall_le _ _ fun t ht => card_nat_deg_prod_le_lem_4 a c d s ht).trans_lt ?_
  omega

theorem card_nat_deg_eq_lem_22 (a c d : ι → k) (s : Finset ι) : (sumProdDef_10 a c d s).Monic :=
  (monic_X.mul (card_nat_deg_eq_lem_10 a s)).add_of_left (deg_sum_prod_lt_lem a c d s)

theorem card_nat_deg_eq_lem_14 (a c d : ι → k) (s : Finset ι) :
    (sumProdDef_10 a c d s).natDegree = 2 * s.card + 1 := by
  rw [sumProdDef_10, natDegree_add_eq_left_of_degree_lt (deg_sum_prod_lt_lem a c d s),
    card_nat_deg_eq_lem_12]

theorem combinatorics_graph_eq_lem_486 (a c d : ι → k) (s : Finset ι) {x : k} (hx : ∀ t ∈ s, x ≠ a t) :
    (sumProdDef_10 a c d s).eval x = (prodDef_124 a s).eval x * sumDef_532 a c d s x := by
  have hD : ∀ t ∈ s,
      (prodDef_124 a s).eval x = (∏ u ∈ s.erase t, (x - a u) ^ 2) * (x - a t) ^ 2 := by
    intro t ht
    simp only [prodDef_124, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    rw [Finset.prod_erase_mul _ _ ht]
  simp only [sumProdDef_10, sumDef_532, eval_add, eval_mul, eval_X, eval_finsetSum, eval_prod, eval_pow,
    eval_sub, eval_C]
  rw [mul_add, mul_comm (eval x (prodDef_124 a s)) x, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hxt : x - a t ≠ 0 := sub_ne_zero.mpr (hx t ht)
  rw [hD t ht]
  field_simp

end Corollaries.ConvexMeasureNs62

import Proofs.WittVector.WittMvpolyPrime14

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open MvPolynomial

namespace AuxNs4850

theorem finset_sum_mem_lem_35 {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (f : ι → M) (g : ι → ℕ) :
    ∏ i, (∏ j ∈ Finset.univ.erase i, f j) ^ g i =
      ∏ j, f j ^ (∑ i ∈ Finset.univ.erase j, g i) := by
  simp_rw [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
  have e : ∀ a : ι, Finset.univ.erase a = Finset.univ.filter (fun b => b ≠ a) := fun a => by
    ext b; simp
  simp_rw [e, Finset.prod_filter]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

end AuxNs4850

theorem aux_lem_20671 : AuxNs4850 := by
  intro K _ d r aux_sym_1474 E h δ
  have h0 : Finset.univ.filter (fun i : Fin d => d ≤ (i : ℕ)) = ∅ :=
    Finset.filter_false_of_mem fun i _ => by have := i.isLt; omega
  have h1 : Finset.univ.filter (fun i : Fin d => (i : ℕ) < d) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  unfold mvpolyProdDef_7
  rw [h0, h1, Finset.prod_empty, one_mul]
  unfold auxDef_666 finsetSumDef_119
  simp_rw [Finset.prod_mul_distrib, pow_add, Finset.prod_mul_distrib]
  rw [AuxNs4850.finset_sum_mem_lem_35
    (fun i => (X (AuxNs4792.aux_sym_1845, i) : MvPolynomial (AuxNs4792 r × Fin d) K)) (fun i : Fin d => E ((i : ℕ) + 1))]

end aux_sym_5167.AuxNs477.aux_sym_9507

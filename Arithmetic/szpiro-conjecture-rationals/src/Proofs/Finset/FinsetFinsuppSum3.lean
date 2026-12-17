module

public import Proofs.Measure.MeasurePrimeCoprime3

@[expose] public section

namespace AuxNs3019.AuxNs531

open ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta

variable {R : Type*} [CommSemiring R]

private noncomputable def prodDef_42 (g : ℕ → ℕ → R) : ArithmeticFunction R :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod g, by simp⟩

private lemma prod_eq_lem_100 (g : ℕ → ℕ → R) {n : ℕ} (hn : n ≠ 0) :
    prodDef_42 g n = n.factorization.prod g := by
  simp [prodDef_42, hn]

private lemma aux_lem_17196 (g : ℕ → ℕ → R) :
    (prodDef_42 g).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.2 ⟨by simp [prod_eq_lem_100], ?_⟩
  intro m n hm hn hmn
  rw [prod_eq_lem_100 g (mul_ne_zero hm hn), prod_eq_lem_100 g hm,
    prod_eq_lem_100 g hn, Nat.factorization_mul_of_coprime hmn,
    Finsupp.prod_add_index_of_disjoint hmn.disjoint_primeFactors]

theorem aux_lem_7912 : finsetSumProdDef_5 := by
  intro R _ g hg M hM
  have hF := isMultiplicative_zeta.natCast.mul (aux_lem_17196 g)
  have hsum : ∀ n ≠ 0, ∑ d ∈ n.divisors, d.factorization.prod g = (ζ * prodDef_42 g) n :=
    fun n _ => by
      rw [coe_zeta_mul_apply]
      exact sum_congr rfl fun d hd => (prod_eq_lem_100 g (Nat.ne_of_gt
        (Nat.pos_of_mem_divisors hd))).symm
  rw [hsum M hM, hF.multiplicative_factorization _ hM, Finsupp.prod, Nat.support_factorization]
  refine prod_congr rfl fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  rw [← hsum _ (pow_ne_zero _ hp'.ne_zero), Nat.sum_divisors_prime_pow hp']
  simp [hp'.factorization_pow, Finsupp.prod_single_index (hg p)]

end AuxNs3019.AuxNs531

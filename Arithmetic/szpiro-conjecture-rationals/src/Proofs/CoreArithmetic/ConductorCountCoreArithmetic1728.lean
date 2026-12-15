module

public import Proofs.ConvexMeasure.ConductorCountNcardAbsLe

@[expose] public section

namespace Corollaries.ConductorCount

open ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta

variable {R : Type*} [CommSemiring R]

private noncomputable def coreArithmeticDef_1728 (g : ℕ → ℕ → R) : ArithmeticFunction R :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod g, by simp⟩

private lemma core_arithmetic_eq_lem_16278 (g : ℕ → ℕ → R) {n : ℕ} (hn : n ≠ 0) :
    coreArithmeticDef_1728 g n = n.factorization.prod g := by
  simp [coreArithmeticDef_1728, hn]

private lemma core_arithmetic_prop_lem_2050 (g : ℕ → ℕ → R) :
    (coreArithmeticDef_1728 g).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.2 ⟨by simp [core_arithmetic_eq_lem_16278], ?_⟩
  intro m n hm hn hmn
  rw [core_arithmetic_eq_lem_16278 g (mul_ne_zero hm hn), core_arithmetic_eq_lem_16278 g hm,
    core_arithmetic_eq_lem_16278 g hn, Nat.factorization_mul_of_coprime hmn,
    Finsupp.prod_add_index_of_disjoint hmn.disjoint_primeFactors]

theorem core_arithmetic_eq_lem_6134 : SumProdStruct12 := by
  intro R _ g hg M hM
  have hF := isMultiplicative_zeta.natCast.mul (core_arithmetic_prop_lem_2050 g)
  have hsum : ∀ n ≠ 0, ∑ d ∈ n.divisors, d.factorization.prod g = (ζ * coreArithmeticDef_1728 g) n :=
    fun n _ => by
      rw [coe_zeta_mul_apply]
      exact sum_congr rfl fun d hd => (core_arithmetic_eq_lem_16278 g (Nat.ne_of_gt
        (Nat.pos_of_mem_divisors hd))).symm
  rw [hsum M hM, hF.multiplicative_factorization _ hM, Finsupp.prod, Nat.support_factorization]
  refine prod_congr rfl fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  rw [← hsum _ (pow_ne_zero _ hp'.ne_zero), Nat.sum_divisors_prime_pow hp']
  simp [hp'.factorization_pow, Finsupp.prod_single_index (hg p)]

end Corollaries.ConductorCount

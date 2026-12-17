module
public import Mathlib

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs5351

open MvPolynomial in
private theorem mvpoly_sum_eq_of_derivation_lem_2 {ι A : Type} [Fintype ι] [CommRing A] [Algebra ℚ A]
    (D : Derivation ℚ A A) (x : ι → A) (q : MvPolynomial ι ℚ) :
    D (aeval x q) = ∑ l, aeval x (pderiv l q) * D (x l) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, map_add, pderiv_X,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply]
    simp [mul_comm, mul_left_comm]

theorem derivation_sum_eq_lem_4 {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    (y : ι → K) {a : K}
    (ha : a ∈ Algebra.adjoin ℚ (Set.range y)) :
    ∃ c : ι → K, (∀ l, c l ∈ Algebra.adjoin ℚ (Set.range y)) ∧
      ∀ D : Derivation ℚ K K, D a = ∑ l, c l * D (y l) := by
  classical
  rw [Algebra.adjoin_range_eq_range_aeval] at ha
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 ha
  refine ⟨fun l => MvPolynomial.aeval y (MvPolynomial.pderiv l p), fun l => ?_,
    fun D => mvpoly_sum_eq_of_derivation_lem_2 D y p⟩
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact AlgHom.mem_range_self _ _

end aux_sym_5167.AuxNs890.AuxNs5351

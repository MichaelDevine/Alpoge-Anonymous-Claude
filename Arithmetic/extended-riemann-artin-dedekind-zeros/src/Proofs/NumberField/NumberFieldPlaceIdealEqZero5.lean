import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.NumberField.NumberFieldPlaceTrace9
import Proofs.NumberField.NumberFieldPlaceSubmoduleIff2

namespace AuxNs288

namespace aux_sym_9369

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Ideal in
theorem aux_eq_zero_lem_1083 (c : aux_sym_851 K) {a : 𝓞 K} (ha : a ≠ 0)
    (hcop : IsCoprime (span {a}) c.modulus) (h1 : aux_sym_6469 c a ≠ 1) : complexCardSumDef_3 c = 0 := by
  classical
  set Q := 𝓞 K ⧸ c.modulus
  have hout : ∀ x : Q, Ideal.Quotient.mk c.modulus (Quotient.out x) = x := fun x =>
    Quotient.out_eq x
  obtain ⟨i, hi, j, hj, hij⟩ := Ideal.isCoprime_iff_exists.mp hcop
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hi
  have hunit : IsUnit (Ideal.Quotient.mk c.modulus a) := by
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk c.modulus u, ?_⟩
    rw [← map_mul, mul_comm, ← map_one (Ideal.Quotient.mk c.modulus), Ideal.Quotient.eq, ← hij]
    simpa using hj
  set f : Q → ℂ := fun x => aux_sym_6469 c (Quotient.out x) with hf
  have key : ∀ x : Q, f (hunit.unit * x) = aux_sym_6469 c a * f x := by
    intro x
    simp only [hf]
    rw [← aux_eq_lem_9835]
    apply aux_eq_lem_13827
    rw [← Ideal.Quotient.eq, map_mul, hout, hout, IsUnit.unit_spec]
  have hS : ∑ᶠ x : Q, f x = aux_sym_6469 c a * ∑ᶠ x : Q, f x := by
    rw [mul_finsum, ← finsum_comp_equiv (Units.mulLeft hunit.unit)]
    exact finsum_congr fun x => key x
  have hS0 : ∑ᶠ x : Q, f x = 0 := by
    have h2 : (1 - aux_sym_6469 c a) * ∑ᶠ x : Q, f x = 0 := by rw [sub_mul, one_mul, ← hS, sub_self]
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd (sub_eq_zero.mp h).symm h1
    · exact h
  unfold complexCardSumDef_3
  rw [show (∑ᶠ x : 𝓞 K ⧸ c.modulus, aux_sym_6469 c (Quotient.out x)) = ∑ᶠ x : Q, f x from rfl, hS0,
    mul_zero]

end aux_sym_9369

end AuxNs288

import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionInfPlaceProd
import Proofs.WittSubspace.DeductionWittSubspaceMem

namespace Deduction

namespace ZetaLSeriesNs44

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Ideal in
theorem witt_subspace_eq_zero_of_coprime_lem (c : ZetaLSeriesNs6 K) {a : 𝓞 K} (ha : a ≠ 0)
    (hcop : IsCoprime (span {a}) c.modulus) (h1 : wittSubspaceDef_628 c a ≠ 1) : idealCardSumDef c = 0 := by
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
  set f : Q → ℂ := fun x => wittSubspaceDef_628 c (Quotient.out x) with hf
  have key : ∀ x : Q, f (hunit.unit * x) = wittSubspaceDef_628 c a * f x := by
    intro x
    simp only [hf]
    rw [← witt_subspace_eq_zero_lem_172]
    apply witt_subspace_eq_lem_2964
    rw [← Ideal.Quotient.eq, map_mul, hout, hout, IsUnit.unit_spec]
  have hS : ∑ᶠ x : Q, f x = wittSubspaceDef_628 c a * ∑ᶠ x : Q, f x := by
    rw [mul_finsum, ← finsum_comp_equiv (Units.mulLeft hunit.unit)]
    exact finsum_congr fun x => key x
  have hS0 : ∑ᶠ x : Q, f x = 0 := by
    have h2 : (1 - wittSubspaceDef_628 c a) * ∑ᶠ x : Q, f x = 0 := by rw [sub_mul, one_mul, ← hS, sub_self]
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd (sub_eq_zero.mp h).symm h1
    · exact h
  unfold idealCardSumDef
  rw [show (∑ᶠ x : 𝓞 K ⧸ c.modulus, wittSubspaceDef_628 c (Quotient.out x)) = ∑ᶠ x : Q, f x from rfl, hS0,
    mul_zero]

end ZetaLSeriesNs44

end Deduction

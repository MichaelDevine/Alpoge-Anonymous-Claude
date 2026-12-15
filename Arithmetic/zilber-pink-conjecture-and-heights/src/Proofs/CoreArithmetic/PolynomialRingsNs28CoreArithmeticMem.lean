module

public import Proofs.MatrixLinear.PolynomialRingsNs28IdealPrimeStruct18

@[expose] public section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs28

private lemma core_arithmetic_mem_lem_786 {A : Type} [CommRing A] {x : A}
    (hx : IsSMulRegular A x) : x ∈ nonZeroDivisors A :=
  mem_nonZeroDivisors_iff_right.mpr fun y hy ↦
    hx.right_eq_zero_of_smul (by rw [smul_eq_mul, mul_comm, hy])

theorem inj_eq_lem_262 : MatrixLinearStruct250 := by
  intro A _ a b ha hb hdvd z ⟨u, m, hu⟩ ⟨v, n, core_arithmetic_eq_lem_15176⟩
  have hinj : Function.Injective (algebraMap A (Localization.Away (a * b))) :=
    IsLocalization.injective _
      (Submonoid.powers_le.mpr (core_arithmetic_mem_lem_786 (ha.mul hb)))
  obtain ⟨t, rfl, -⟩ := hdvd m n u v <| hinj <| by
    rw [map_mul, map_mul, ← hu, ← core_arithmetic_eq_lem_15176]
    ring
  have hunit : IsUnit (algebraMap A (Localization.Away (a * b)) (a ^ m)) :=
    map_pow (algebraMap A (Localization.Away (a * b))) a m ▸
      (IsLocalization.Away.isUnit_of_dvd (a * b) (dvd_mul_right a b)).pow m
  refine ⟨t, hunit.mul_left_inj.mp ?_⟩
  rw [hu, map_mul]
  exact mul_comm _ _

end Arithmetic2.AbelianHeights.PolynomialRingsNs28

module

public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLtPart7
public import Proofs.CoreArithmetic.CoreArithmeticNs1176NatDegEq
public import Proofs.CoreArithmetic.CoreArithmeticNs1176LogSumLe

@[expose] public section

namespace Corollaries

open UpperHalfPlane ModularForm

theorem core_arithmetic_lt_lem_116 : discrMatrixDef = discrDef_10 := rfl

theorem core_arithmetic_eq_lem_24746 {m : ℕ} (hm : 0 < m) :
    IsCoreArithmeticLtPred88 m = CoreArithmeticNs1176.coreArithmeticDef_1772 m := by
  ext x
  rw [CoreArithmeticNs1176.core_arithmetic_iff_lem_312]
  simp only [IsCoreArithmeticLtPred88, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, hm.ne', h2⟩
  · rintro ⟨h1, -, h2⟩
    have ha : 0 < x.1 := Nat.pos_of_ne_zero fun h ↦ by rw [h, zero_mul] at h1; omega
    have hd : 0 < x.2.2 := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at h1; omega
    have h3 : x.1 ≤ x.1 * x.2.2 := Nat.le_mul_of_pos_right x.1 hd
    have h4 : x.2.2 ≤ x.1 * x.2.2 := Nat.le_mul_of_pos_left x.2.2 ha
    exact ⟨⟨by omega, by omega, by omega⟩, h1, h2⟩

theorem core_arithmetic_mem_lem_344 {m : ℕ} (hm : 0 < m) {τ : ℍ} {pt : ℕ × ℕ × ℕ → ℍ}
    (matrix_linear_exists_lem_288 : ∀ x ∈ IsCoreArithmeticLtPred88 m, (pt x : ℂ) = (x.1 * τ + x.2.1) / x.2.2) :
    ∀ x ∈ CoreArithmeticNs1176.coreArithmeticDef_1772 m, pt x = CoreArithmeticNs1176.coreArithmeticDef_1466 x τ := by
  intro x hx
  apply UpperHalfPlane.ext
  rw [CoreArithmeticNs1176.core_arithmetic_eq_lem_1288 hx, matrix_linear_exists_lem_288 x (by rwa [core_arithmetic_eq_lem_24746 hm])]

theorem core_arithmetic_eq_lem_25476 : IsPolyPrimeNatDegExistsPred2 := by
  intro l hl
  refine ⟨CoreArithmeticNs1176.cardSumProdDef l,
    CoreArithmeticNs1176.nat_deg_eq_of_prime_lem_2 hl,
    CoreArithmeticNs1176.core_arithmetic_eq_of_prime_lem_72 hl,
    CoreArithmeticNs1176.zmod_eq_of_prime_lem_94 hl, ?_⟩
  intro τ pt matrix_linear_exists_lem_288
  rw [core_arithmetic_eq_lem_24746 hl.pos, core_arithmetic_lt_lem_116, CoreArithmeticNs1176.prod_mem_lem_66]
  exact Finset.prod_congr rfl fun x hx ↦ by rw [core_arithmetic_mem_lem_344 hl.pos matrix_linear_exists_lem_288 x hx]

theorem core_arithmetic_eq_lem_10488 : IsPolyProdExistsPred4 := by
  intro m hm hsq
  refine ⟨CoreArithmeticNs1176.cardSumProdDef m,
    CoreArithmeticNs1176.matrix_linear_prop_lem_866 hm hsq, ?_⟩
  intro τ pt matrix_linear_exists_lem_288
  rw [core_arithmetic_eq_lem_24746 hm, core_arithmetic_lt_lem_116, CoreArithmeticNs1176.prod_mem_lem_66]
  exact Finset.prod_congr rfl fun x hx ↦ by rw [core_arithmetic_mem_lem_344 hm matrix_linear_exists_lem_288 x hx]

theorem core_arithmetic_eq_lem_12826 : IsMatrixDetEqPred2 :=
  fun A hA τ hτ ↦ CoreArithmeticNs1176.matrix_linear_prop_of_matrix_det_lem_84 A hA τ hτ

theorem sum_mem_lem_824 : IsLogSumLePred12 := by
  intro m hm τ hτ hτ2 pt matrix_linear_exists_lem_288
  rw [core_arithmetic_eq_lem_24746 hm]
  calc ∑ x ∈ CoreArithmeticNs1176.coreArithmeticDef_1772 m, Corollaries.coreArithmeticDef_2598 (pt x)
      = ∑ x ∈ CoreArithmeticNs1176.coreArithmeticDef_1772 m,
          CoreArithmeticNs1176.coreArithmeticDef_2598 (CoreArithmeticNs1176.coreArithmeticDef_1466 x τ) :=
        Finset.sum_congr rfl fun x hx ↦ by rw [core_arithmetic_mem_lem_344 hm matrix_linear_exists_lem_288 x hx]; rfl
    _ ≤ 10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m) :=
        CoreArithmeticNs1176.log_sum_le_lem_4 hm hτ hτ2

end Corollaries

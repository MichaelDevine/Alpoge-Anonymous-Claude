import Proofs.CoreArithmetic.CoreArithmeticNs6CoreArithmeticLe
import Proofs.CoreArithmetic.AllDegreesFormCoreArithmeticEqPart22
import Proofs.ArtinGalois.PlaneModelArtinGaloisEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs3806PrimeEq156
import Proofs.CoreArithmetic.AllDegreesFormMvpolyPolyDeriv
import Proofs.CoreArithmetic.PolynomialRingsNs232ComputableEq916
import Proofs.PolynomialRings.AllDegreesFormPolynomialRingsLePart3

namespace Arithmetic2.AllDegreesForm.Bounded2
open CoreArithmeticNs6 NumberField E.CoreArithmeticNs3956
open AbcStatement (tower)

def coreArithmeticDef_2950 (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (4 * k + 160)
def coreArithmeticDef_2814 : ℕ → ℕ → ℕ := coreArithmeticDef_2294 coreArithmeticDef_2950
def computableDef_48 : ℕ → ℕ := sumDef_630 coreArithmeticDef_2814

open PolynomialRingsNs232.CoreArithmeticNs2356 in
theorem computable_eq_lem_822 : (Computable fun q : ℕ × ℕ => coreArithmeticDef_2814 q.1 q.2) ∧ Computable computableDef_48 :=
  have h : Computable coreArithmeticDef_2950 := computable_eq_lem_1184 (.const 2) (computable_eq_lem_1184 (.const 2) (computable_eq_lem_1184 (.const 2)
    (computable_eq_lem_818 (computable_eq_lem_1218 (.const 4) computable_eq_lem_916) (.const 160))))
  ⟨core_arithmetic_eq_of_computable_lem_42 h, computable_prop_lem_74 h⟩

variable (slope : CoreArithmeticNs910)
include slope

theorem core_arithmetic_le_lem_2654 : IsWittSubspaceEqPred1580 coreArithmeticDef_2950 := by
  intro F _ _ ι κ _ _ n s k J hι hκ hn hnk hs matrix_eq_zero_lem_168
  have one : k ≤ 2 ^ (k + 20) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : 36 * (k + 20) + 460 ≤ 2 ^ (4 * k + 160) := by
    have := Nat.lt_two_pow_self (n := 4 * k)
    rw [pow_add]
    omega
  have factor : polynomialRingsDef_786 n k k ≤ coreArithmeticDef_2950 k := CoreArithmeticNs128.core_arithmetic_le_lem_4556
    (core_arithmetic_prop_lem_3706 (by omega) hn (hnk.trans one) one (CoreArithmeticNs128.core_arithmetic_le_lem_5468 one (by omega))) matrix_linear_mem_of_mvpoly_poly_lem_134
  have exponent : polynomialRingsDef_530 n ≤ coreArithmeticDef_2950 k :=
    CoreArithmeticNs128.core_arithmetic_le_lem_5468 (y := 2 ^ (4 * k + 160)) (core_arithmetic_le_lem_5150 hn (hnk.trans one)) (by omega)
  refine WittSubspaceNs612.ExplicitInequalities.CoreArithmeticNs2410.core_arithmetic_prop_lem_346 (polynomial_rings_eq_lem_7316 slope hn hnk F ι κ s k J hι hκ hs le_rfl ?_) factor
  exact (((polynomial_rings_le_of_finrank_log_lem _ F).2.1 _ _ factor).trans ((core_arithmetic_eq_lem_22296 F).2.2.2.1 _ _ exponent)).trans matrix_eq_zero_lem_168

theorem core_arithmetic_eq_lem_15270 : IsPolynomialRingsEqPred746 coreArithmeticDef_2814 :=
  core_arithmetic_eq_lem_12258 (core_arithmetic_le_lem_2654 slope)

open PlaneModel in
theorem core_arithmetic_eq_lem_23212 : IsMvpolyPolyCoeffEqZeroPred6 computableDef_48 :=
  core_arithmetic_prop_lem_2806 (core_arithmetic_le_lem_2654 slope) artin_galois_eq_lem_5300
    (artin_galois_eq_lem_6078 artin_galois_eq_lem_6956 core_arithmetic_eq_lem_10388 (poly_exists_lem_20 core_arithmetic_eq_lem_10388) artin_galois_eq_lem_5300 mvpolyPolyMvpolyDef_170) artin_galois_eq_lem_1656
    mvpolyPolyDerivDef_4 polynomial_rings_eq_lem_5766

theorem core_arithmetic_le_lem_1068 : WittSubspaceNs612.ExplicitInequalities.PolynomialRingsNs2120 fun g => ack 12 (g + 5) :=
  (Variants.CoreArithmeticNs3806.core_arithmetic_eq_lem_24688 (core_arithmetic_le_lem_2654 slope)).mono (polynomial_rings_le_lem_1692 fun j => by
    have h : 4 * j + 160 ≤ 2 ^ (j + 180) := by
      have := Nat.lt_two_pow_self (n := j)
      rw [pow_add]
      omega
    exact core_arithmetic_le_lem_5722 3 (h.trans (Nat.pow_le_pow_right two_pos (core_arithmetic_le_lem_5170 4 _))))

theorem core_arithmetic_eq_lem_19166 : IsLogExistsPred58 := (Variants.CoreArithmeticNs3806.core_arithmetic_eq_lem_4862 (core_arithmetic_le_lem_2654 slope)).1

end Arithmetic2.AllDegreesForm.Bounded2

import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLePart2
import Proofs.PolynomialRings.FieldSized2Part2
import Proofs.WittSubspace.PolynomialRingsNs106SystemPart3
import Proofs.WittSubspace.PolynomialRingsNs52CoversMvpolyPolyExists

section

namespace Arithmetic2.V.EffectiveForm
variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem CoreArithmeticNs3494.at {i : ℕ} (h : CoreArithmeticNs3494 G^[99 ^ i] P) (hG : CoreArithmeticNs3170 G) (j : ℕ) (hij : i ≤ j := by norm_num) :
    P G^[99 ^ j] :=
  h _ (hG.discr_log_abs_le_lem_54 hij)

theorem CoreArithmeticNs3494.next {i : ℕ} (h : CoreArithmeticNs3494 G^[99 ^ i] P) (hG : CoreArithmeticNs3170 G) (hi : i ≤ 99 := by norm_num) :
    CoreArithmeticNs3494 (jump G)^[99 ^ 0] P := fun _ h' => h _ fun b => (hG.core_arithmetic_le_lem_926 hi b).trans (h' b)

end Arithmetic2.V.EffectiveForm

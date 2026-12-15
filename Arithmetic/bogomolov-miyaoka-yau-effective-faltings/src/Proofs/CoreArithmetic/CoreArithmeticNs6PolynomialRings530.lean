import Proofs.WittSubspace.AllDegreesFormValuesMatrix172
import Proofs.CoreArithmetic.MatrixLinearNs1664CoreArithmetic2104

namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs6
open E

def polynomialRingsDef_530 (n : ℕ) : ℕ := 12000 * n * (E.CoreArithmeticNs3914.coreArithmeticDef_50 n * 530) ^ 2
def polynomialRingsDef_912 (n m : ℕ) : ℕ := (200 * m ^ 3) ^ polynomialRingsDef_530 n
def polynomialRingsDef_330 (n a k : ℕ) : ℕ := polynomialRingsDef_912 n (2 * k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * k ^ 4))
def polynomialRingsDef_60 (n : ℕ) (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ :=
  (F (5 * a ^ 2) (MatrixLinearNs1664.coreArithmeticDef_2322 a a n k) + 1) * MatrixLinearNs1664.coreArithmeticDef_2322 a a n k
theorem inj_le_lem_32 : Function.Injective polynomialRingsDef_530 :=
  (strictMono_nat_of_lt_succ fun n => by
    have h : E.CoreArithmeticNs3914.coreArithmeticDef_50 n * 530 ≤ E.CoreArithmeticNs3914.coreArithmeticDef_50 (n + 1) * 530 := by
      unfold E.CoreArithmeticNs3914.coreArithmeticDef_50 coreArithmeticDef_1512
      omega
    exact Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.pow_le_pow_left h 2)
      (pow_pos (by unfold E.CoreArithmeticNs3914.coreArithmeticDef_50; omega) 2)).injective

end Arithmetic2.AllDegreesForm.CoreArithmeticNs6

noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs6
open NumberField Module

def artinGaloisDef_40 (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  max (C * (1 + Real.log (finrank ℚ F)) ^ E) (idealFinrankLogDef_2 (Function.invFun polynomialRingsDef_530 E) F)

theorem finrank_log_iff_lem {n C : ℕ} {F : Type} [Field F] [NumberField F] {J : ℝ} : artinGaloisDef_40 (polynomialRingsDef_530 n) C F ≤ J ↔
    C * (1 + Real.log (finrank ℚ F)) ^ polynomialRingsDef_530 n ≤ J ∧ idealFinrankLogDef_2 n F ≤ J := by
  rw [artinGaloisDef_40, Function.leftInverse_invFun inj_le_lem_32 n, max_le_iff]

def IsCardLePred94 (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : WittSubspaceNs848) (J : ℝ), T.MatrixLinearNs126 → IsWittSubspaceLePred48 T → (∀ l, T.τ l ≤ 1) → T.n = n →
    Fintype.card T.ι ≤ a → artinGaloisDef_40 E (B T.k) F ≤ J → IsWittPrimeExistsPred6 F T (B T.k) J

end Arithmetic2.AllDegreesForm.CoreArithmeticNs6

import Proofs.LinearRecurrence.TensorLiouvilleNs180LinearRecurrenceNs94
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.TensorLiouvilleNs180
open Matrix Polynomial
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 Eqv val_iff_lem_160)
open ArtinGaloisNs1064 (LinearRecurrenceNatNs8)
open Top (CoreArithmeticNs2402)
def IsDetPrimeSeparableExistsPred : Prop := ∀ n, PureShimuraBounds.Y.WittSubspaceNs304 (PureShimuraBounds.Y.CoreArithmeticNs3798 n) (PureShimuraBounds.Y.convex_measure_le_lem_54 3) PureShimuraBounds.Y.CoreArithmeticNs3798 fun c => 0 < c ∧ ∀ (δ : CoreArithmeticNs1920 n ℚ) (e N : ℕ), 0 < e → 0 < N → (minpoly ℚ δ).Separable → δ.det ≠ 0 →
  (∀ (l : ℕ) [Fact l.Prime], ¬ l ∣ N → ∃ g : CoreArithmeticNs1920 n ℚ_[l], g ^ e = δ.map Rat.cast) → ∃ P : ℚ[X], aeval δ P ^ e = δ ^ c ∧ IsLinearRecurrenceNeZeroPred2 (IsMvpolyPolyCoeffNeZeroPred δ) P
def IsLinearRecurrenceEqPred72 : Prop := IsLinearRecurrenceExistsPred54 → IsMatrixLinearEqZeroPred14 → IsPolynomialRingsExistsPred296 → IsDetPrimeSeparableExistsPred
def IsPrimeLtPred : Prop := ∀ (n r : ℕ) [Fact r.Prime], PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 r)) (PureShimuraBounds.Y.convex_measure_le_lem_54 2) PureShimuraBounds.Y.CoreArithmeticNs3798 fun c => 0 < c ∧ ∀ (ζ : CoreArithmeticNs1920 n ℚ_[r]) (e : ℕ), 0 < e → ζ ^ e = 1 → ζ ^ c = 1
end PureShimura.TensorLiouvilleNs180

import Proofs.WittSubspace.CoreCoreArithmeticInjPart2
import Proofs.CoreArithmetic.Arithmetic2CardLePred122Part2

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
def WittCoeffStruct : Prop := ∀ {ι : Type} (c : ℕ) (CoreArithmeticNs1746 : WittVector p (MatrixLinearNs166 K n ι)), 0 < n →
    CoreArithmeticNs1746.coeff 0 ≠ 0 →
  (∀ j < n, CoreArithmeticNs1746.coeff j ∈ IsSubmoduleAbsLePred p _ K 1 (c * (p : ℝ) ^ (j + 1) / p ^ n)) →
  ∀ E : WittVector p (FractionRing (MatrixLinearNs166 K n ι)), WittVector.map (algebraMap _ _) CoreArithmeticNs1746 * E = 1 →
      ∀ j < n,
    ∃ B ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (n * c * (p : ℝ) ^ (j + 1) / p ^ n),
      algebraMap _ _ (CoreArithmeticNs1746.coeff 0 ^ (n * p ^ j)) * E.coeff j = algebraMap _ _ B
end

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

end

end

section

noncomputable section
namespace Arithmetic2
open WittSubspaceNs70

theorem WittSubspaceNs848.MatrixLinearNs622.mono {T : WittSubspaceNs848} {J₀ Q J₁ Q₁ : ℕ} (h : T.MatrixLinearNs622 J₀ Q) (matrix_eq_zero_lem_168 : J₀ ≤ J₁)
    (hQ : Q ≤ Q₁) :
    T.MatrixLinearNs622 J₁ Q₁ := by
  intro J hJ' y hy
  refine h J (le_trans (Nat.cast_le.2 matrix_eq_zero_lem_168) hJ') y
      ⟨hy.zero, hy.adm, fun v core_arithmetic_eq_lem_15176 l => le_trans ?_ (hy.small v core_arithmetic_eq_lem_15176 l), hy.wt, hy.norm_lt_of_prime_lem⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (Real.log_nonneg (le_max_left _ _))

end Arithmetic2

end

end

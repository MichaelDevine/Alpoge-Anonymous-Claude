import Proofs.WittSubspace.WittSubspaceNs1056WittSubspaceNs170

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm

namespace PolynomialRingsNs1606

abbrev IsPrimeCoeffLtPred (r m : ℕ) (y : CoreArithmeticNs2806 r) : ConvexMeasureNs106 (matrixLinearDef_134 r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem witt_subspace_eq_of_prime_lem_28 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : CoreArithmeticNs2806 r) :
    mvpolyPolyDef_868 p K r m y = X (IsPrimeCoeffLtPred r m y) ^ p ^ m := by
  simp [mvpolyPolyDef_868, IsPolynomialRingsExistsPred102, threeSiteGhzOrWittVar, matrixLinearDef_134, IsPrimeCoeffLtPred]

theorem polynomial_rings_eq_of_prime_lem_40 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : CoreArithmeticNs2806 r) (N : ℕ) :
    mvpolyPolyDef_868 p K r m y ^ N = monomial (Finsupp.single (IsPrimeCoeffLtPred r m y) (p ^ m * N)) 1 := by
  rw [witt_subspace_eq_of_prime_lem_28, ← pow_mul, X_pow_eq_monomial]

theorem polynomial_rings_eq_of_prime_lem (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : CoreArithmeticNs2806 r) (N : ℕ) (ω : CoreArithmeticNs2806 r → ℝ) :
    deg_ne_lem p ω (Finsupp.single (IsPrimeCoeffLtPred r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul]
  simp only [val_iff_lem_160, matrixLinearDef_134]
  push_cast
  field_simp
  ring

end PolynomialRingsNs1606

open PolynomialRingsNs1606 in
theorem supp_mem_lem_48 : PolynomialRingsNs1606 := by
  intro p _ K _ r m y N Q R ω γ hQ hmem
  rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (IsPrimeCoeffLtPred r m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, polynomial_rings_eq_of_prime_lem_40, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p ω (Finsupp.single (IsPrimeCoeffLtPred r m y) (p ^ m * N) + a) ≤ γ := hmem (Finset.mem_coe.mpr hs)
  rw [witt_subspace_le_lem_1044, polynomial_rings_eq_of_prime_lem] at IsPolyCoeffNatDegLePred6
  show deg_ne_lem p ω a ≤ γ - N * ω y
  linarith

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056

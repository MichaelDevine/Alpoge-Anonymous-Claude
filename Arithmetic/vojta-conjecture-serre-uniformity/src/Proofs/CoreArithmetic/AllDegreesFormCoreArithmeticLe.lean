import Proofs.MatrixLinear.AllDegreesFormLawsIdealFinrankLog

open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module

variable {A : MatrixLinearNs110} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : CoreArithmeticNs2482 A F}
namespace CoreArithmeticNs2482

private theorem core_arithmetic_le_of_matrix_prime_lem_2 (B : CoreArithmeticNs2482 A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) {S S' : (B.pl ℓ).T.toCoreArithmeticNs170.Sub ι} (h : S ≤ S') : B.op ℓ t S ≤ B.op ℓ t S' := by
  have := B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left

private theorem matrix_eq_of_prime_lem_18 (B : CoreArithmeticNs2482 A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : (B.pl ℓ).T.toCoreArithmeticNs170.Sub ι) : B.op ℓ (0 : Matrix κ ι (𝓞 F)) S = ⊥ := by
  have h := B.matrix_eq_fld_2 ℓ (0 : Matrix κ ι ℤ) S
  rw [CoreArithmeticNs170.Sub.matrix_abs_lt_lem_54] at h
  simpa [matrixMatrixDef_262] using h

private theorem sum_le_of_matrix_prime_lem_2 (B : CoreArithmeticNs2482 A F) (ℓ : Nat.Primes) {ι κ α : Type} [Fintype ι] [Fintype κ]
    (s : Finset α) (f : α → Matrix κ ι (𝓞 F)) (S : (B.pl ℓ).T.toCoreArithmeticNs170.Sub ι) :
    B.op ℓ (∑ x ∈ s, f x) S ≤ s.sup fun x => B.op ℓ (f x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matrix_eq_of_prime_lem_18]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (B.op_add ℓ _ _ S).trans (sup_le_sup_left ih _)

omit [NumberField F] in
private theorem matrix_eq_lem_1298 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (k : κ) (i : ι) (a : 𝓞 F) :
    Matrix.single k i a = matrixMatrixDef_262 (𝓞 F) (matrixDef_76 ℤ fun _ : Unit => k).transpose *
      ((Matrix.of fun _ _ : Unit => a) * matrixMatrixDef_262 (𝓞 F) (matrixDef_76 ℤ fun _ : Unit => i)) := by
  ext k' i'
  by_cases hk : k' = k <;> by_cases hi : i' = i <;>
    simp [Matrix.mul_apply, matrixDef_76, matrixMatrixDef_262, hk, hi, @eq_comm _ k k', @eq_comm _ i i']

theorem core_arithmetic_le_of_matrix_prime_lem_4 (B : CoreArithmeticNs2482 A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F))
    (n : B.X ℓ) (hn : B.IsStable ℓ n) : B.op ℓ t (n.pt.1.pow ι) ≤ n.pt.1.pow κ := by
  classical
  rw [Matrix.matrix_eq_sum_single t]
  refine (sum_le_of_matrix_prime_lem_2 B ℓ _ _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (sum_le_of_matrix_prime_lem_2 B ℓ _ _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [matrix_eq_lem_1298, B.op_mul, B.op_mul, B.matrix_eq_fld_2, B.matrix_eq_fld_2]
  have artin_galois_le_lem_3434 : (n.pt.1.pow ι).map (matrixDef_76 ℤ fun _ : Unit => i) ≤ n.pt.1 := by
    simpa [CoreArithmeticNs170.Sub.matrix_mem_lem_262] using CoreArithmeticNs170.Sub.sum_le_of_matrix_lem_28 (matrixDef_76 ℤ fun _ : Unit => i) n.pt.1
  have mvpoly_poly_supp_mem_lem_114 := (core_arithmetic_le_of_matrix_prime_lem_2 B ℓ _ artin_galois_le_lem_3434).trans (hn (t k i))
  refine (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ mvpoly_poly_supp_mem_lem_114).trans ?_
  simpa [CoreArithmeticNs170.Sub.matrix_mem_lem_262] using CoreArithmeticNs170.Sub.sum_le_of_matrix_lem_28 (matrixDef_76 ℤ fun _ : Unit => k).transpose (n.pt.1.pow Unit)

end CoreArithmeticNs2482

end Arithmetic2.AllDegreesForm

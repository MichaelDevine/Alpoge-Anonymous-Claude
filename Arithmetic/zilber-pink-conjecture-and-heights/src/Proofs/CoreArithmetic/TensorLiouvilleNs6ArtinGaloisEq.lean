module
public import Proofs.CoreArithmetic.FieldToF
public import Proofs.CoreArithmetic.TensorLiouvilleNs6CoreArithmeticLePart2
public import Proofs.WittSubspace.TensorLiouvilleNs6WittSubspaceEq
public import Proofs.MatrixLinear.TensorLiouvilleNs6CoreArithmeticEq

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.TensorLiouvilleNs6
open PlacedTensorLiouville
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : TensorLiouvilleNs6 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem artin_galois_eq_zero_lem_8 {a : O} (ha : a ≠ 0) (n : ℕ) : B.val (a ^ n) = n * B.val a := by
  have h1 : B.val (1 : O) = 0 := by
    have h := B.artin_galois_mem_lem_24 (one_ne_zero (α := O)) (one_ne_zero (α := O))
    rw [mul_one] at h
    omega
  induction n with
  | zero => simpa using h1
  | succ k ih =>
    rw [pow_succ, B.artin_galois_mem_lem_24 (pow_ne_zero k ha) ha, ih]
    ring

theorem core_arithmetic_dvd_lem_106 (a : O) (e n : ℕ) (k : Unit) (i : Fin e) :
    a ^ n ∣ ConvexMeasureNs2026.matrixDef_770 (a, 1) e k i - (ConvexMeasureNs2026.matrixDef_770 (a, 1) n * ConvexMeasureNs2026.trunc O n e) k i := by
  simp only [ConvexMeasureNs2026.matrixDef_770, ConvexMeasureNs2026.trunc, Matrix.mul_apply, one_pow, mul_one, mul_ite, mul_zero]
  by_cases h : (i : ℕ) < n
  · rw [Finset.sum_eq_single (⟨i, h⟩ : Fin n)]
    · simp
    · intro j _ hj
      rw [ite_eq_right_iff]
      intro hji
      exact absurd (Fin.ext hji) hj
    · intro hj
      exact absurd (Finset.mem_univ _) hj
  · rw [Finset.sum_eq_zero]
    · rw [sub_zero]
      exact pow_dvd_pow a (not_lt.1 h)
    · intro j _
      rw [ite_eq_right_iff]
      intro hji
      exact absurd (hji ▸ j.2) h

theorem padic_val_le_lem_6 {a : O} (ha : a ≠ 0) {e n : ℕ} {Γ : M.Sub (Fin e)} {H : M.Sub (Fin n)}
    (matrix_eq_zero_lem_168 : Γ.map (ConvexMeasureNs2026.trunc 𝔽 n e) ≤ H) :
    B.polynomial_rings_le_of_nat_deg_lem (ConvexMeasureNs2026.matrixDef_770 (a, 1) e) (B.IsPolynomialRingsExistsPred102 Γ) ≤
      B.polynomial_rings_le_of_nat_deg_lem (ConvexMeasureNs2026.matrixDef_770 (a, 1) n) (B.IsPolynomialRingsExistsPred102 H) ⊔ B.T.tensorPower ((n * B.val a : ℕ) : ℝ) (B.T.o.pow Unit) := by
  have hY := B.prop_fld_224 Γ
  have h1 := B.core_arithmetic_le_of_matrix_lem_68 (pow_ne_zero n ha) (core_arithmetic_dvd_lem_106 a e n) hY.1.1 hY.1.2.1
  rw [artin_galois_eq_zero_lem_8 B ha n] at h1
  refine h1.trans (sup_le_sup_right ?_ _)
  rw [← B.core_arithmetic_eq_of_matrix_prime_lem_16]
  apply (B.matrix_le_lem_250 _).monotone_l
  have matrix_linear_mem_lem_1702 : toF (𝔽 := 𝔽) (ConvexMeasureNs2026.trunc O n e) = ConvexMeasureNs2026.trunc 𝔽 n e := by
    ext i j
    simp only [toF, Matrix.map_apply, ConvexMeasureNs2026.trunc]
    split_ifs <;> simp
  calc B.polynomial_rings_le_of_nat_deg_lem (ConvexMeasureNs2026.trunc O n e) (B.IsPolynomialRingsExistsPred102 Γ) ≤ B.IsPolynomialRingsExistsPred102 (Γ.map (toF (𝔽 := 𝔽) (ConvexMeasureNs2026.trunc O n e))) := B.convex_measure_eq_of_matrix_lem_88 _ Γ
    _ = B.IsPolynomialRingsExistsPred102 (Γ.map (ConvexMeasureNs2026.trunc 𝔽 n e)) := by rw [matrix_linear_mem_lem_1702]
    _ ≤ B.IsPolynomialRingsExistsPred102 H := B.IsPolynomialRingsExistsPred102.monotone matrix_eq_zero_lem_168

end AnalyticZeroFree.Field.TensorLiouvilleNs6

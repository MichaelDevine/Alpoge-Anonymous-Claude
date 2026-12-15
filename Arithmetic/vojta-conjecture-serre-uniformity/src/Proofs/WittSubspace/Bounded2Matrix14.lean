import Proofs.WittSubspace.Bounded2ConvexMeasureNs1442

open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville NumberField

private abbrev matrixDef_14 {R : Type} (c : R) : Matrix Unit Unit R := Matrix.of fun _ _ => c

private theorem witt_subspace_eq_of_matrix_lem_130 {R : Type} [CommRing R] (a b : R) : matrixDef_14 (a * b) = matrixDef_14 a * matrixDef_14 b := by
  ext i j
  simp [Matrix.mul_apply]

private theorem matrix_prime_le_lem {R : Type} [CommRing R] (a b : R) : matrixDef_14 (a + b) = matrixDef_14 a + matrixDef_14 b := by
  ext i j
  simp

private theorem core_arithmetic_le_of_matrix_prime_lem_2 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.CoreArithmeticNs16)
    {S S' : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.toCoreArithmeticNs170.Sub ι} (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem matrix_le_lem_104 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (c : A.CoreArithmeticNs16) (U : A.M.Sub Unit) :
    A.B.op ℓ (matrixDef_14 c) (A.B.IsPolynomialRingsExistsPred102 ℓ U) ≤ A.B.IsPolynomialRingsExistsPred102 ℓ U := by
  refine (A.B.matrix_fld_12 ℓ _ U).trans ((A.B.IsPolynomialRingsExistsPred102 ℓ).mono ?_)
  have e : matrixLinearDef_18 (matrixDef_14 c) = ((c : A.F)) • (1 : Matrix Unit Unit A.F) := by
    ext i j
    simp
  rw [e]
  exact (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_4274 _ _ U).trans (CoreArithmeticNs170.Sub.matrix_eq_lem U).le

private theorem prime_le_lem_60 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) : A.B.IsPolynomialRingsExistsPred102 ℓ (⊤ : A.M.Sub Unit) = (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o := by
  rw [A.B.prop_fld_2220]
  exact (A.mvpoly_poly_coeff_ne_zero_lem ℓ).core_arithmetic_eq_lem_14748

private theorem matrix_le_lem_110 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (U : A.M.Sub Unit) : A.B.IsPolynomialRingsExistsPred102 ℓ U ≤ (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o := by
  rw [← prime_le_lem_60 A ℓ]
  exact (A.B.IsPolynomialRingsExistsPred102 ℓ).mono le_top

private theorem matrix_le_lem_190 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (c : A.CoreArithmeticNs16) :
    A.B.op ℓ (matrixDef_14 c) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o ≤ (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o := by
  rw [← prime_le_lem_60 A ℓ]
  exact matrix_le_lem_104 A ℓ c ⊤

private theorem witt_subspace_eq_of_prime_lem_52 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (m : ℕ) (hm : ¬ (ℓ : ℕ) ∣ m) (U : A.M.Sub Unit) :
    A.B.op ℓ (matrixDef_14 (m : A.CoreArithmeticNs16)) (A.B.IsPolynomialRingsExistsPred102 ℓ U) = A.B.IsPolynomialRingsExistsPred102 ℓ U := by
  have e : matrixDef_14 (m : A.CoreArithmeticNs16) = matrixMatrixDef_262 A.CoreArithmeticNs16 ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.natCast_apply]
  have hC : A.B.IsPolynomialRingsExistsPred102 ℓ U ∈ (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.C Unit := (A.B.prop_fld_224 ℓ U).1.1
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by rw [Int.natCast_eq_zero.1 h]; exact dvd_zero _)
  have core_arithmetic_eq_lem_15176 : padicValInt ℓ (m : ℤ) = 0 := by
    refine padicValInt.eq_zero_of_not_dvd ?_
    exact_mod_cast hm
  rw [e, A.B.matrix_eq_fld_2, A.B.coeffAbsSumDef ℓ _ hC _ hm0, core_arithmetic_eq_lem_15176, Nat.cast_zero]
  exact Closed2.convex_measure_mem_lem_46 hC

private theorem witt_subspace_le_of_prime_lem_28 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (c : A.CoreArithmeticNs16) {S : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.toCoreArithmeticNs170.Sub Unit}
    (h : S ≤ (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o) : A.B.op ℓ (matrixDef_14 c) S ≤ A.B.op ℓ (matrixDef_14 c) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o :=
  core_arithmetic_le_of_matrix_prime_lem_2 A ℓ _ h

private theorem witt_subspace_le_of_prime_lem_48 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (α β : A.CoreArithmeticNs16) (hαβ : IsWittSubspaceExistsPred232 ℓ α β)
    (Y Z : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.toCoreArithmeticNs170.Sub Unit) (hY : A.B.op ℓ (matrixDef_14 α) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o ≤ Y)
    (IsConvexMeasureExistsPred82 : A.B.op ℓ (matrixDef_14 β) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    A.B.IsPolynomialRingsExistsPred102 ℓ U ≤ (A.B.IsPolynomialRingsExistsPred102 ℓ U ⊓ Y) ⊔ (A.B.IsPolynomialRingsExistsPred102 ℓ U ⊓ Z) := by
  obtain ⟨x, y, m, hm, hxy⟩ := hαβ
  have part : ∀ (c d : A.CoreArithmeticNs16) (W : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.toCoreArithmeticNs170.Sub Unit), A.B.op ℓ (matrixDef_14 c) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o ≤ W →
      A.B.op ℓ (matrixDef_14 (d * c)) (A.B.IsPolynomialRingsExistsPred102 ℓ U) ≤ A.B.IsPolynomialRingsExistsPred102 ℓ U ⊓ W := by
    intro c d W hW
    refine le_inf (matrix_le_lem_104 A ℓ _ U) ?_
    rw [mul_comm, witt_subspace_eq_of_matrix_lem_130, A.B.op_mul]
    exact (witt_subspace_le_of_prime_lem_28 A ℓ c ((matrix_le_lem_104 A ℓ d U).trans (matrix_le_lem_110 A ℓ U))).trans hW
  calc A.B.IsPolynomialRingsExistsPred102 ℓ U = A.B.op ℓ (matrixDef_14 (m : A.CoreArithmeticNs16)) (A.B.IsPolynomialRingsExistsPred102 ℓ U) := (witt_subspace_eq_of_prime_lem_52 A ℓ m hm U).symm
    _ = A.B.op ℓ (matrixDef_14 (x * α) + matrixDef_14 (y * β)) (A.B.IsPolynomialRingsExistsPred102 ℓ U) := by rw [← matrix_prime_le_lem, hxy]
    _ ≤ _ := (A.B.op_add ℓ _ _ _).trans (sup_le_sup (part α x Y hY) (part β y Z IsConvexMeasureExistsPred82))

private theorem witt_subspace_eq_of_prime_lem_92 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (α β : A.CoreArithmeticNs16) (hαβ : IsWittSubspaceExistsPred232 ℓ α β)
    (Y Z : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.toCoreArithmeticNs170.Sub Unit) (hY : A.B.op ℓ (matrixDef_14 α) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o ≤ Y)
    (IsConvexMeasureExistsPred82 : A.B.op ℓ (matrixDef_14 β) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U) Y + (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U) Z =
      (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U) (Y ⊓ Z) := by
  have matrix_linear_exists_of_matrix_lem_30 := (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.core_arithmetic_eq_lem_17832 (A := A.B.IsPolynomialRingsExistsPred102 ℓ U) (B := A.B.IsPolynomialRingsExistsPred102 ℓ U) (a := A.B.IsPolynomialRingsExistsPred102 ℓ U ⊓ Y)
    (b := A.B.IsPolynomialRingsExistsPred102 ℓ U ⊓ Z) inf_le_left inf_le_left
  rw [(A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.prop_fld_2318, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.prop_fld_2318, sup_idem, inf_idem,
    (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_eq_zero_lem_766 (witt_subspace_le_of_prime_lem_48 A ℓ α β hαβ Y Z hY IsConvexMeasureExistsPred82 U), zero_add] at matrix_linear_exists_of_matrix_lem_30
  rw [matrix_linear_exists_of_matrix_lem_30, ← (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.prop_fld_2318 (A.B.IsPolynomialRingsExistsPred102 ℓ U) (Y ⊓ Z)]
  congr 1
  rw [inf_inf_inf_comm, inf_idem]

private theorem witt_subspace_prop_of_prime_lem_24 {R : Type} [CommRing R] (ℓ : Nat.Primes) {a b c : R} (hb : IsWittSubspaceExistsPred232 ℓ a b)
    (hc : IsWittSubspaceExistsPred232 ℓ a c) : IsWittSubspaceExistsPred232 ℓ a (b * c) := by
  obtain ⟨x, y, m, hm, h⟩ := hb
  obtain ⟨x', y', m', hm', h'⟩ := hc
  refine ⟨x * x' * a + x * y' * c + y * b * x', y * y', m * m', fun hd => ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul ℓ.2).1 hd with hd | hd
    exacts [hm hd, hm' hd]
  · push_cast
    rw [← h, ← h']
    ring

private theorem witt_subspace_eq_of_prime_lem_114 {R : Type} [CommRing R] (ℓ : Nat.Primes) (a : R) : IsWittSubspaceExistsPred232 ℓ a 1 :=
  ⟨0, 1, 1, ℓ.2.one_lt.ne' ∘ Nat.eq_one_of_dvd_one, by simp⟩

theorem sum_prod_le_lem : IsMatrixPrimeSumLePred := by
  intro A ℓ k a Y X U matrix_linear_eq_lem_10524 hY
  classical
  have main : ∀ s : Finset (Fin k), ∑ v ∈ s, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U) (Y v) =
      (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U) (s.inf Y) ∧ A.B.op ℓ (matrixDef_14 (∏ v ∈ s, a v)) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o ≤ s.inf Y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp [(A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_eq_zero_lem_766 le_top], le_top⟩
    | insert v s core_arithmetic_eq_lem_15176 ih =>
      have hcop : IsWittSubspaceExistsPred232 ℓ (a v) (∏ w ∈ s, a w) :=
        Finset.prod_induction _ _ (fun _ _ => witt_subspace_prop_of_prime_lem_24 ℓ) (witt_subspace_eq_of_prime_lem_114 ℓ _)
          fun w hw => matrix_linear_eq_lem_10524 (fun e => core_arithmetic_eq_lem_15176 (e ▸ hw))
      rw [Finset.sum_insert core_arithmetic_eq_lem_15176, Finset.inf_insert, Finset.prod_insert core_arithmetic_eq_lem_15176, ih.1]
      refine ⟨witt_subspace_eq_of_prime_lem_92 A ℓ _ _ hcop _ _ (hY v).1 ih.2 U, le_inf ?_ ?_⟩
      · rw [witt_subspace_eq_of_matrix_lem_130, A.B.op_mul]
        exact (core_arithmetic_le_of_matrix_prime_lem_2 A ℓ _ (matrix_le_lem_190 A ℓ _)).trans (hY v).1
      · rw [mul_comm, witt_subspace_eq_of_matrix_lem_130, A.B.op_mul]
        exact (core_arithmetic_le_of_matrix_prime_lem_2 A ℓ _ (matrix_le_lem_190 A ℓ _)).trans ih.2
  rw [(main Finset.univ).1]
  exact (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_le_lem_3936 _ (Finset.le_inf fun v _ => (hY v).2)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

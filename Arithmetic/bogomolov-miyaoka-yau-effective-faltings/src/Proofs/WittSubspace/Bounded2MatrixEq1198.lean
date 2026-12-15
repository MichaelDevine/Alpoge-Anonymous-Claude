import Proofs.WittSubspace.Bounded2ConvexMeasureNs1442

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

private theorem matrix_eq_lem_1198 {R : Type} [CommRing R] {ι : Type} [Fintype ι] (c : R) (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => c) * t = c • t := by
  ext x i
  simp [Matrix.mul_apply]

private theorem core_arithmetic_eq_of_matrix_lem_816 {R : Type} [CommRing R] (c d : R) :
    (Matrix.of fun _ _ : Unit => c * d) = (Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => d := by
  ext x y
  simp [Matrix.mul_apply]

private theorem core_arithmetic_prop_of_sum_lem_88 {R : Type} [CommRing R] (u w : R) (e : ℕ) :
    ConvexMeasureNs2026.matrixDef_770 (u, w) e = ∑ i : Fin e, (u ^ (i : ℕ) * w ^ (e - 1 - i)) • ConvexMeasureNs2026.artinGaloisDef_50 R e i := by
  ext x c
  simp [ConvexMeasureNs2026.matrixDef_770, ConvexMeasureNs2026.artinGaloisDef_50, Matrix.sum_apply, Fin.val_inj]

private theorem core_arithmetic_le_lem_5976 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit) (i : Fin e) :
    (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem V).map (ConvexMeasureNs2026.artinGaloisDef_50 K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (ConvexMeasureNs2026.matrix_linear_iff_lem_502 V x).1 hx i
  convert hx' using 1
  funext k
  simp [matrix_sum_iff_lem_12, ConvexMeasureNs2026.artinGaloisDef_50, Fin.val_inj]

variable (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes)

private theorem core_arithmetic_le_of_matrix_prime_lem_2 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.CoreArithmeticNs16) {S S' : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem core_arithmetic_le_of_matrix_lem_60 {ι : Type} [Fintype ι] (t : Matrix Unit ι A.CoreArithmeticNs16) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.IsPolynomialRingsExistsPred102 ℓ S) ≤ (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o := by
  refine (A.B.matrix_fld_12 ℓ t S).trans ?_
  rw [← (A.mvpoly_poly_coeff_ne_zero_lem ℓ).core_arithmetic_eq_lem_14748, ← A.B.prop_fld_2220]
  exact (A.B.IsPolynomialRingsExistsPred102 ℓ).mono le_top

private theorem matrix_le_lem_238 (c : A.CoreArithmeticNs16) (V : A.M.Sub Unit) : V.map (matrixLinearDef_18 (Matrix.of fun _ _ : Unit => c)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : arithmeticAction A.M.W (matrixLinearDef_18 (Matrix.of fun _ _ : Unit => c)) x = (c : A.F) • x := by
    funext k
    simp [matrix_sum_iff_lem_12]
  rw [e]
  exact V.1.smul_mem _ hx

private theorem matrix_le_lem_60 (c : A.CoreArithmeticNs16) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.IsPolynomialRingsExistsPred102 ℓ V) ≤ A.B.IsPolynomialRingsExistsPred102 ℓ V :=
  (A.B.matrix_fld_12 ℓ _ _).trans ((A.B.IsPolynomialRingsExistsPred102 ℓ).mono (matrix_le_lem_238 A _ _))

private theorem matrix_eq_lem_2798 {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.CoreArithmeticNs16)) (A.B.IsPolynomialRingsExistsPred102 ℓ V) = A.B.IsPolynomialRingsExistsPred102 ℓ V := by
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by simp [Int.natCast_eq_zero.1 h])
  have hc : (Matrix.of fun _ _ : Unit => (m : A.CoreArithmeticNs16)) = matrixMatrixDef_262 A.CoreArithmeticNs16 ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext x y
    simp only [matrixMatrixDef_262, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.of_apply]
    push_cast
    rfl
  have core_arithmetic_eq_lem_15176 : padicValInt ℓ (m : ℤ) = 0 := by
    rw [padicValInt.of_nat]
    exact padicValNat.eq_zero_of_not_dvd hm
  rw [hc, A.B.matrix_eq_fld_2, A.B.coeffAbsSumDef ℓ _ (A.B.prop_fld_224 ℓ V).1.1 _ hm0, core_arithmetic_eq_lem_15176, Nat.cast_zero,
    Closed2.convex_measure_mem_lem_46 (A.B.prop_fld_224 ℓ V).1.1]

private theorem matrix_eq_lem_2778 (c d : A.CoreArithmeticNs16) {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (h : (m : A.CoreArithmeticNs16) * c = d)
    (V : A.M.Sub Unit) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.IsPolynomialRingsExistsPred102 ℓ V) =
      A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.IsPolynomialRingsExistsPred102 ℓ V) :=
  calc A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.IsPolynomialRingsExistsPred102 ℓ V)
      = A.B.op ℓ (Matrix.of fun _ _ : Unit => c)
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.CoreArithmeticNs16)) (A.B.IsPolynomialRingsExistsPred102 ℓ V)) := by rw [matrix_eq_lem_2798 A ℓ hm V]
    _ = A.B.op ℓ ((Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => (m : A.CoreArithmeticNs16)) (A.B.IsPolynomialRingsExistsPred102 ℓ V) :=
        (A.B.op_mul ℓ _ _ _).symm
    _ = A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.IsPolynomialRingsExistsPred102 ℓ V) := by rw [← core_arithmetic_eq_of_matrix_lem_816, mul_comm, h]

theorem witt_subspace_eq_lem_1694 : IsPrimeLePred6 := by
  intro A k R H N z C ℓ s a Q e v hdvd
  obtain ⟨m, hm, b, hb⟩ := hdvd
  set u : A.CoreArithmeticNs16 := s - N v * Q with hu
  set Z : ℕ → A.M.Sub Unit := fun i => (z v).step ((R : ℝ) - i) with IsConvexMeasureExistsPred82
  set g : Matrix (Fin 2) (Fin 2) A.CoreArithmeticNs16 := !![1, (N v : A.CoreArithmeticNs16); 0, 1] with hg
  set MatrixLinearNs730 : Fin e → Matrix Unit (Fin e) A.CoreArithmeticNs16 := fun i => ConvexMeasureNs2026.artinGaloisDef_50 A.CoreArithmeticNs16 e i * ConvexMeasureNs2026.matrixDef_736 g e with hCf
  have hG : C.E.polynomialRingsDef_1168 e ≤ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun j : Fin e => Z j).map (ConvexMeasureNs2026.matrixDef_736 (matrixMatrixDef_262 A.F (CoreArithmeticNs1622.coreArithmeticDef_22 (N v))) e) := by
    have h0 : C.E.polynomialRingsDef_1168 e ≤ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun j : Fin e => (C.E.z v).step (C.E.R v - j)).map (ConvexMeasureNs2026.matrixDef_736 (C.E.g v) e) :=
      iInf_le (fun w => (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun j : Fin e => (C.E.z w).step (C.E.R w - j)).map (ConvexMeasureNs2026.matrixDef_736 (C.E.g w) e)) v
    rwa [C.E.cast v, C.submoduleZmodDef_2 v, C.convexMeasureDef_462 v, C.range v] at h0
  have coef : ∀ i, A.B.op ℓ (MatrixLinearNs730 i) (A.B.IsPolynomialRingsExistsPred102 ℓ (C.E.polynomialRingsDef_1168 e)) ≤ A.B.IsPolynomialRingsExistsPred102 ℓ (Z i) := by
    intro i
    refine (A.B.matrix_fld_12 ℓ _ _).trans ((A.B.IsPolynomialRingsExistsPred102 ℓ).mono ((CoreArithmeticNs170.Sub.matrix_le_lem_6 _ hG).trans ?_))
    have hgn : matrixMatrixDef_262 A.F (CoreArithmeticNs1622.coreArithmeticDef_22 (N v)) * g.map (algebraMap A.CoreArithmeticNs16 A.F) = 1 := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [g, matrixMatrixDef_262, CoreArithmeticNs1622.coreArithmeticDef_22, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (ConvexMeasureNs2026.artinGaloisDef_50 A.CoreArithmeticNs16 e i).map (algebraMap A.CoreArithmeticNs16 A.F) = ConvexMeasureNs2026.artinGaloisDef_50 A.F e i := by
      ext x c
      simp [ConvexMeasureNs2026.artinGaloisDef_50, apply_ite (algebraMap A.CoreArithmeticNs16 A.F)]
    have ht : matrixLinearDef_18 (MatrixLinearNs730 i) * ConvexMeasureNs2026.matrixDef_736 (matrixMatrixDef_262 A.F (CoreArithmeticNs1622.coreArithmeticDef_22 (N v))) e = ConvexMeasureNs2026.artinGaloisDef_50 A.F e i := by
      rw [matrixLinearDef_18, Matrix.map_mul, hc, ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_174, Matrix.mul_assoc, ← ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_104, hgn, ConvexMeasureNs2026.matrix_det_coeff_ne_zero_lem,
        Matrix.mul_one]
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ht]
    exact core_arithmetic_le_lem_5976 _ i
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) e =
      ∑ i : Fin e, (Matrix.of fun _ _ : Unit => u ^ (i : ℕ) * (Q : A.CoreArithmeticNs16) ^ (e - 1 - i)) * MatrixLinearNs730 i := by
    have h1 : ConvexMeasureNs2026.matrixDef_736 !![1, -(N v : A.CoreArithmeticNs16); 0, 1] e * ConvexMeasureNs2026.matrixDef_736 g e = 1 := by
      rw [← ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_104]
      have : g * !![1, -(N v : A.CoreArithmeticNs16); 0, 1] = 1 := by
        ext x y
        fin_cases x <;> fin_cases y <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, ConvexMeasureNs2026.matrix_det_coeff_ne_zero_lem]
    calc ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) e
        = ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) e * ConvexMeasureNs2026.matrixDef_736 !![1, -(N v : A.CoreArithmeticNs16); 0, 1] e * ConvexMeasureNs2026.matrixDef_736 g e := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = ConvexMeasureNs2026.matrixDef_770 (u, (Q : A.CoreArithmeticNs16)) e * ConvexMeasureNs2026.matrixDef_736 g e := by
          rw [ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_176]
          congr 3 <;> simp [hu, sub_eq_add_neg]
      _ = _ := by
          rw [core_arithmetic_prop_of_sum_lem_88, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, matrix_eq_lem_1198]
  have hm' : ∀ i : ℕ, ¬ (ℓ : ℕ) ∣ m ^ i := fun i h => hm (ℓ.2.dvd_of_dvd_pow h)
  have abs_eq_lem_1044 : ∀ i : ℕ, ((m ^ i : ℕ) : A.CoreArithmeticNs16) * (u ^ i * (Q : A.CoreArithmeticNs16) ^ (e - 1 - i)) = a ^ i * (b ^ i * (Q : A.CoreArithmeticNs16) ^ (e - 1 - i)) := by
    intro i
    rw [Nat.cast_pow, ← mul_assoc, ← mul_pow, hb, mul_pow, mul_assoc]
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
  refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.IsPolynomialRingsExistsPred102 ℓ (C.E.polynomialRingsDef_1168 e)) ≤ _)
    (fun t t' ht ht' => (A.B.op_add ℓ t t' _).trans (sup_le ht ht')) ?_ fun i _ => ?_
  · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => a ^ (2 * R) : Matrix Unit Unit A.CoreArithmeticNs16)) (o := Fin e),
      A.B.op_mul]
    exact le_sup_of_le_right (core_arithmetic_le_of_matrix_prime_lem_2 A ℓ _ (core_arithmetic_le_of_matrix_lem_60 A ℓ _ _))
  rw [A.B.op_mul]
  refine (core_arithmetic_le_of_matrix_prime_lem_2 A ℓ _ (coef i)).trans ?_
  rw [matrix_eq_lem_2778 A ℓ _ _ (hm' i) (abs_eq_lem_1044 i)]
  rcases lt_or_ge (i : ℕ) (2 * R) with hi | hi
  · rw [core_arithmetic_eq_of_matrix_lem_816, A.B.op_mul]
    refine le_sup_of_le_left ((core_arithmetic_le_of_matrix_prime_lem_2 A ℓ _ (matrix_le_lem_60 A ℓ _ _)).trans ?_)
    exact Finset.le_sup (f := fun j => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ j) (A.B.IsPolynomialRingsExistsPred102 ℓ (Z j)))
      (Finset.mem_range.2 hi)
  · obtain ⟨c, hc⟩ : a ^ (2 * R) ∣ a ^ (i : ℕ) * (b ^ (i : ℕ) * (Q : A.CoreArithmeticNs16) ^ (e - 1 - i)) :=
      (pow_dvd_pow a hi).mul_right _
    rw [hc, core_arithmetic_eq_of_matrix_lem_816, A.B.op_mul]
    exact le_sup_of_le_right (core_arithmetic_le_of_matrix_prime_lem_2 A ℓ _ (core_arithmetic_le_of_matrix_lem_60 A ℓ _ _))

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

import Proofs.CoreArithmetic.WittSubspaceNs334CoreArithmeticLe

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs2316

theorem matrix_eq_lem_1198 {R : Type} [CommRing R] {ι : Type} [Fintype ι] (a : R) (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => a) * t = a • t := by
  ext x i
  simp [Matrix.mul_apply]

theorem core_arithmetic_eq_of_matrix_lem_816 {R : Type} [CommRing R] (a b : R) :
    (Matrix.of fun _ _ : Unit => a * b) = (Matrix.of fun _ _ : Unit => a) * Matrix.of fun _ _ : Unit => b := by
  ext x y
  simp [Matrix.mul_apply]

theorem core_arithmetic_prop_of_sum_lem_88 {R : Type} [CommRing R] (a : R) (e : ℕ) :
    ConvexMeasureNs2026.matrixDef_770 (a, 1) e = ∑ i : Fin e, a ^ (i : ℕ) • ConvexMeasureNs2026.artinGaloisDef_50 R e i := by
  ext x c
  simp [ConvexMeasureNs2026.matrixDef_770, ConvexMeasureNs2026.artinGaloisDef_50, Matrix.sum_apply, Fin.val_inj]

theorem core_arithmetic_le_lem_5976 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit) (i : Fin e) :
    (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem V).map (ConvexMeasureNs2026.artinGaloisDef_50 K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (ConvexMeasureNs2026.matrix_linear_iff_lem_502 V x).1 hx i
  convert hx' using 1
  funext k
  simp [matrix_sum_iff_lem_12, ConvexMeasureNs2026.artinGaloisDef_50, Fin.val_inj]

variable (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes)

theorem core_arithmetic_le_of_matrix_prime_lem_2 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.CoreArithmeticNs16) {S S' : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

theorem core_arithmetic_le_of_matrix_lem_60 {ι : Type} [Fintype ι] (t : Matrix Unit ι A.CoreArithmeticNs16) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.IsPolynomialRingsExistsPred102 ℓ S) ≤ (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o := by
  refine (A.B.matrix_fld_12 ℓ t S).trans ?_
  rw [← (A.mvpoly_poly_coeff_ne_zero_lem ℓ).core_arithmetic_eq_lem_14748, ← A.B.prop_fld_2220]
  exact (A.B.IsPolynomialRingsExistsPred102 ℓ).mono le_top

theorem matrix_le_lem_238 (a : A.CoreArithmeticNs16) (V : A.M.Sub Unit) : V.map (matrixLinearDef_18 (Matrix.of fun _ _ : Unit => a)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : arithmeticAction A.M.W (matrixLinearDef_18 (Matrix.of fun _ _ : Unit => a)) x = (a : A.F) • x := by
    funext k
    simp [matrix_sum_iff_lem_12]
  rw [e]
  exact V.1.smul_mem _ hx

end CoreArithmeticNs2316

open CoreArithmeticNs2316 in
theorem core_arithmetic_eq_lem_15298 : ∀ (h : IsCoreArithmeticLePred132), CoreArithmeticNs2316 := by
  intro h A k E ℓ s u j G hk hs hus h₀ hs'
  set V : Fin (j + 1) → A.M.Sub Unit := fun i => (E.convex_measure_eq_lem_120 ((s : A.F), 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j - (i : ℕ) * k)
  set Y := A.B.IsPolynomialRingsExistsPred102 ℓ ((E.convex_measure_eq_lem_120 ((s : A.F), 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j - G * k)) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o
  set g : Matrix (Fin 2) (Fin 2) A.CoreArithmeticNs16 := !![1, s; 0, 1]
  set C : Fin (j + 1) → Matrix Unit (Fin (j + 1)) A.CoreArithmeticNs16 := fun i => ConvexMeasureNs2026.artinGaloisDef_50 A.CoreArithmeticNs16 (j + 1) i * ConvexMeasureNs2026.matrixDef_736 g (j + 1)
  have hΓ := h A E (s : A.F) j hk hs'
  have coef : ∀ i, A.B.op ℓ (C i) (A.B.IsPolynomialRingsExistsPred102 ℓ (E.polynomialRingsDef_1168 (j + 1))) ≤ A.B.IsPolynomialRingsExistsPred102 ℓ (V i) := by
    intro i
    refine (A.B.matrix_fld_12 ℓ _ _).trans ((A.B.IsPolynomialRingsExistsPred102 ℓ).mono ((CoreArithmeticNs170.Sub.matrix_le_lem_6 _ hΓ).trans ?_))
    have hg : (!![1, -(s : A.F); 0, 1] : Matrix (Fin 2) (Fin 2) A.F) * g.map (algebraMap A.CoreArithmeticNs16 A.F) = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (ConvexMeasureNs2026.artinGaloisDef_50 A.CoreArithmeticNs16 (j + 1) i).map (algebraMap A.CoreArithmeticNs16 A.F) = ConvexMeasureNs2026.artinGaloisDef_50 A.F (j + 1) i := by
      ext x c
      simp [ConvexMeasureNs2026.artinGaloisDef_50, apply_ite (algebraMap A.CoreArithmeticNs16 A.F)]
    have ht : matrixLinearDef_18 (C i) * ConvexMeasureNs2026.matrixDef_736 !![1, -(s : A.F); 0, 1] (j + 1) = ConvexMeasureNs2026.artinGaloisDef_50 A.F (j + 1) i := by
      rw [matrixLinearDef_18, Matrix.map_mul, hc, ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_174, Matrix.mul_assoc, ← ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_104, hg, ConvexMeasureNs2026.matrix_det_coeff_ne_zero_lem,
        Matrix.mul_one]
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ht]
    exact core_arithmetic_le_lem_5976 _ i
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : matrixMatrixDef_262 A.CoreArithmeticNs16 (WittSubspaceNs806.ev 0 (j + 1)) =
      ∑ i : Fin (j + 1), (Matrix.of fun _ _ : Unit => (-s) ^ (i : ℕ)) * C i := by
    have h1 : ConvexMeasureNs2026.matrixDef_736 !![1, -s; 0, 1] (j + 1) * ConvexMeasureNs2026.matrixDef_736 g (j + 1) = 1 := by
      rw [← ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_104]
      have : g * !![1, -s; 0, 1] = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, ConvexMeasureNs2026.matrix_det_coeff_ne_zero_lem]
    have h0 : matrixMatrixDef_262 A.CoreArithmeticNs16 (WittSubspaceNs806.ev 0 (j + 1)) = ConvexMeasureNs2026.matrixDef_770 ((0 : A.CoreArithmeticNs16), 1) (j + 1) := by
      simpa [matrixMatrixDef_262] using ConvexMeasureNs2026.matrix_linear_eq_lem_11462 (Int.castRingHom A.CoreArithmeticNs16) ((0 : ℤ), (1 : ℤ)) (j + 1)
    calc matrixMatrixDef_262 A.CoreArithmeticNs16 (WittSubspaceNs806.ev 0 (j + 1))
        = ConvexMeasureNs2026.matrixDef_770 ((0 : A.CoreArithmeticNs16), 1) (j + 1) * ConvexMeasureNs2026.matrixDef_736 !![1, -s; 0, 1] (j + 1) * ConvexMeasureNs2026.matrixDef_736 g (j + 1) := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one, h0]
      _ = ConvexMeasureNs2026.matrixDef_770 (-s, 1) (j + 1) * ConvexMeasureNs2026.matrixDef_736 g (j + 1) := by
          rw [ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_176]
          simp
      _ = _ := by
          rw [core_arithmetic_prop_of_sum_lem_88, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, matrix_eq_lem_1198]
  have key : (A.B.IsPolynomialRingsExistsPred102 ℓ (E.polynomialRingsDef_1168 (j + 1))).map (WittSubspaceNs806.ev 0 (j + 1)) ≤ Y := by
    rw [← A.B.matrix_eq_fld_2, matrix_linear_eq_of_mvpoly_poly_lem_12]
    refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.IsPolynomialRingsExistsPred102 ℓ (E.polynomialRingsDef_1168 (j + 1))) ≤ Y)
      (fun a b ha hb => (A.B.op_add ℓ a b _).trans (sup_le ha hb)) ?_ fun i _ => ?_
    · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => u ^ G : Matrix Unit Unit A.CoreArithmeticNs16)) (o := Fin (j + 1)),
        A.B.op_mul]
      exact le_sup_of_le_right (core_arithmetic_le_of_matrix_prime_lem_2 A ℓ _ (core_arithmetic_le_of_matrix_lem_60 A ℓ _ _))
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · rw [A.B.op_mul]
      refine le_sup_of_le_left ((core_arithmetic_le_of_matrix_prime_lem_2 A ℓ _ (coef i)).trans ((A.B.matrix_fld_12 ℓ _ _).trans
        ((A.B.IsPolynomialRingsExistsPred102 ℓ).mono ((matrix_le_lem_238 A _ _).trans (FilteredRingGrading.anti _ ?_)))))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨b, hb⟩ : u ^ G ∣ (-s) ^ (i : ℕ) :=
        (pow_dvd_pow_of_dvd (dvd_neg.2 hus) G).trans (pow_dvd_pow _ hi)
      rw [hb, core_arithmetic_eq_of_matrix_lem_816, Matrix.mul_assoc, A.B.op_mul, A.B.op_mul]
      refine le_sup_of_le_right (core_arithmetic_le_of_matrix_prime_lem_2 A ℓ _ ?_)
      rw [← A.B.op_mul]
      exact core_arithmetic_le_of_matrix_lem_60 A ℓ _ _
  have e0 : (E.convex_measure_eq_lem_120 (0, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j) = (E.polynomialRingsDef_1168 (j + 1)).map (matrixMatrixDef_262 A.F (WittSubspaceNs806.ev 0 (j + 1))) := by
    rw [CoreArithmeticFieldNs48.convex_measure_eq_lem_3294 E.toData2 h₀ j]
    congr 1
    simpa [matrixMatrixDef_262] using (ConvexMeasureNs2026.matrix_linear_eq_lem_11462 (Int.castRingHom A.F) ((0 : ℤ), (1 : ℤ)) (j + 1)).symm
  calc (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ ((E.convex_measure_eq_lem_120 (0, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j))) Y
      ≤ (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ ((E.convex_measure_eq_lem_120 (0, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j)))
          ((A.B.IsPolynomialRingsExistsPred102 ℓ (E.polynomialRingsDef_1168 (j + 1))).map (WittSubspaceNs806.ev 0 (j + 1))) +
        (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel ((A.B.IsPolynomialRingsExistsPred102 ℓ (E.polynomialRingsDef_1168 (j + 1))).map (WittSubspaceNs806.ev 0 (j + 1))) Y :=
        CoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ _ _
    _ = A.B.matrixMatrixPrimeDef ℓ (WittSubspaceNs806.ev 0 (j + 1)) (E.polynomialRingsDef_1168 (j + 1)) := by
        rw [(A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_eq_zero_lem_766 key, add_zero, e0]
        rfl

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334

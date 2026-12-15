import Proofs.WittSubspace.Bounded2ConvexMeasureNs1442

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs3246
variable {A : ConvexMeasureReductionNs}

theorem log_le_lem_1074 {s : A.CoreArithmeticNs16} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) (j : ℕ) (i : Fin (j + 1)) :
    logHeightFinrankDef_2 (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1) () i) ≤ j * Real.log Q := by
  have h_step_hyp_9322 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have discrLogAbsDef_8 : house ((Q : A.CoreArithmeticNs16) : A.F) = Q := by
    rw [show ((Q : A.CoreArithmeticNs16) : A.F) = ((Q : ℤ) : A.F) by push_cast; rfl, house_intCast]
    simp
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have key : house ((ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1) () i : A.CoreArithmeticNs16) : A.F) ≤ (Q : ℝ) ^ j := by
    simp only [ConvexMeasureNs2026.matrixDef_770, map_mul, map_pow]
    calc house ((s : A.F) ^ (i : ℕ) * ((Q : A.CoreArithmeticNs16) : A.F) ^ (j + 1 - 1 - i))
        ≤ house (s : A.F) ^ (i : ℕ) * house ((Q : A.CoreArithmeticNs16) : A.F) ^ (j + 1 - 1 - i) :=
          (house_mul_le _ _).trans (mul_le_mul (house_pow _ _).le (house_pow _ _).le
            (house_nonneg _) (pow_nonneg (house_nonneg _) _))
      _ ≤ (Q : ℝ) ^ (i : ℕ) * (Q : ℝ) ^ (j - i) := by
          rw [discrLogAbsDef_8, show j + 1 - 1 - (i : ℕ) = j - i by omega]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (house_nonneg _) hs _) (by positivity)
      _ = (Q : ℝ) ^ j := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [logHeightFinrankDef_2, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ h_step_hyp_9322) key)

theorem matrix_eq_lem_1256 {ι κ μ : Type} [Fintype κ] (a : Matrix μ κ A.CoreArithmeticNs16) (b : Matrix κ ι A.CoreArithmeticNs16) :
    matrixLinearDef_18 (a * b) = matrixLinearDef_18 a * matrixLinearDef_18 b :=
  Matrix.map_mul

theorem matrix_le_lem_258 {ι κ : Type} (t : Matrix κ ι ℤ) : matrixLinearDef_18 (matrixMatrixDef_262 A.CoreArithmeticNs16 t) = matrixMatrixDef_262 A.F t := by
  ext k i
  simp [matrixMatrixDef_262, matrixLinearDef_18]

theorem prime_coprime_ne_lem (e : ℕ) : ConvexMeasureNs2026.matrixDef_770 ((0 : A.CoreArithmeticNs16), (1 : A.CoreArithmeticNs16)) e = matrixMatrixDef_262 A.CoreArithmeticNs16 (ConvexMeasureNs2026.matrixDef_770 ((0 : ℤ), (1 : ℤ)) e) := by
  ext k i
  simp [ConvexMeasureNs2026.matrixDef_770, matrixMatrixDef_262]

theorem core_arithmetic_le_of_prime_coprime_lem (matrix_linear_mem_of_ideal_lem_42 : MatrixCoprimeStruct) (h_step_hyp_49114 : ConvexMeasureNs1442 A) {q : Nat.Primes} {n : A.X q}
    (h_step_hyp_23066 : A.B.IsStable q n) {s : A.CoreArithmeticNs16} {Q j : ℕ} (hc : IsCoprime s (Q : A.CoreArithmeticNs16)) (S : A.M.Sub (Fin (j + 1)))
    (hfin : A.B.primeMatrixPrimeDef q (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1)) S ≠ ∞) :
    A.B.primePrimeDef_26 q S n ≤ A.B.primePrimeDef_26 q (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1))) (⊥ : A.M.Sub Unit)) n +
      A.B.primePrimeDef_26 q (S.map (matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1))) : A.M.Sub Unit) n +
      (A.B.primeMatrixPrimeDef q (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1)) S).toReal := by
  obtain ⟨m, m', hm⟩ := matrix_linear_mem_of_ideal_lem_42 A.CoreArithmeticNs16 s Q hc
  obtain ⟨hinv, matrix_linear_eq_of_mvpoly_poly_lem_12, -⟩ := hm (j + 1)
  set e₀ : Matrix Unit (Fin (j + 1)) ℤ := ConvexMeasureNs2026.matrixDef_770 ((0 : ℤ), (1 : ℤ)) (j + 1)
  set t := ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1)
  set S₁ : A.M.Sub (Fin (j + 1)) := S.map (matrixLinearDef_18 (m (j + 1)))
  have ht' : t = matrixMatrixDef_262 A.CoreArithmeticNs16 e₀ * m (j + 1) := by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, prime_coprime_ne_lem]
  have h_step_hyp_18522 : matrixLinearDef_18 t = matrixMatrixDef_262 A.F e₀ * matrixLinearDef_18 (m (j + 1)) := by rw [ht', matrix_eq_lem_1256, matrix_le_lem_258]
  have himage : (S.map (matrixLinearDef_18 t) : A.M.Sub Unit) = S₁.map (matrixMatrixDef_262 A.F e₀) := by
    rw [h_step_hyp_18522, CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  have h_step_hyp_56312 : (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixLinearDef_18 t) (⊥ : A.M.Sub Unit)).map (matrixLinearDef_18 (m (j + 1))) =
      S₁ ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F e₀) (⊥ : A.M.Sub Unit) := by
    rw [h_step_hyp_18522, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14]
  have hS := h_step_hyp_49114.1.matrix_eq_fld q (m (j + 1)) (m' (j + 1)) S n hinv h_step_hyp_23066
  have hK := h_step_hyp_49114.1.matrix_eq_fld q (m (j + 1)) (m' (j + 1)) (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixLinearDef_18 t) (⊥ : A.M.Sub Unit)) n
    hinv h_step_hyp_23066
  rw [h_step_hyp_56312] at hK
  rw [← hS, ← hK, himage]
  have hbot : A.B.IsPolynomialRingsExistsPred102 q (⊥ : A.M.Sub Unit) = ⊥ := by rw [A.B.prop_fld_2220, (A.mvpoly_poly_coeff_ne_zero_lem q).matrix_eq_lem_1346]
  have h_step_hyp_34472 : A.B.IsPolynomialRingsExistsPred102 q (S₁ ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F e₀) (⊥ : A.M.Sub Unit)) =
      A.B.IsPolynomialRingsExistsPred102 q S₁ ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 e₀ ⊥ := by
    rw [A.B.core_arithmetic_eq_of_matrix_prime_lem_12, hbot]
  have hle : (A.B.IsPolynomialRingsExistsPred102 q S₁).map e₀ ≤ A.B.IsPolynomialRingsExistsPred102 q (S₁.map (matrixMatrixDef_262 A.F e₀)) := by
    have h := A.B.matrix_fld_12 q (matrixMatrixDef_262 A.CoreArithmeticNs16 e₀) S₁
    rwa [A.B.matrix_eq_fld_2, matrix_le_lem_258] at h
  have complex_analytic_eq_lem_858 : A.B.op q t (A.B.IsPolynomialRingsExistsPred102 q S) ≤ (A.B.IsPolynomialRingsExistsPred102 q S₁).map e₀ := by
    rw [ht', A.B.op_mul, A.B.matrix_eq_fld_2]
    exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (A.B.matrix_fld_12 q _ S)
  have hrel : (A.mvpoly_poly_coeff_ne_zero_lem q).T.rel (A.B.IsPolynomialRingsExistsPred102 q (S₁.map (matrixMatrixDef_262 A.F e₀))) ((A.B.IsPolynomialRingsExistsPred102 q S₁).map e₀) ≤
      A.B.primeMatrixPrimeDef q t S := by
    rw [CoreArithmeticNs2482.primeMatrixPrimeDef, himage]
    exact MatrixLinearNs938.convex_measure_le_lem_3936 _ _ complex_analytic_eq_lem_858
  have h_eq_hyp_1326 := Closed2.convex_measure_le_of_matrix_lem_28 e₀ (A.B.prop_fld_224 q S₁).1 (h_step_hyp_34472 ▸ (A.B.prop_fld_224 q _).1)
    (A.B.prop_fld_224 q (S₁.map (matrixMatrixDef_262 A.F e₀))).1 hle (ne_top_of_le_ne_top hfin hrel) n.pt.2
  simp only [CoreArithmeticNs2482.primePrimeDef_26]
  rw [h_step_hyp_34472]
  linarith [ENNReal.toReal_mono hfin hrel]

end CoreArithmeticNs3246

open CoreArithmeticNs3246 in
theorem core_arithmetic_eq_lem_17332 : CoreArithmeticNs3246 := by
  intro matrix_linear_mem_of_ideal_lem_42 A q n s Q j S 𝔓 h_step_hyp_49114 h_step_hyp_23066 hQ hc hs h_step_hyp_38392 hq t
  obtain ⟨coeff_ne_zero_of_val_lem, hvol⟩ := h_step_hyp_49114.2 t S (j * Real.log Q) (insert q 𝔓) h_step_hyp_38392
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg Q)) fun _ i => log_le_lem_1074 hQ hs j i
  rw [Finset.sum_insert hq] at hvol
  have hb := core_arithmetic_le_of_prime_coprime_lem matrix_linear_mem_of_ideal_lem_42 h_step_hyp_49114 h_step_hyp_23066 hc S (coeff_ne_zero_of_val_lem q)
  have hlg : ConvexMeasureNs826.matrixLinearDef_900 (S.map (matrixLinearDef_18 t) : A.M.Sub Unit) ≤ 1 := by
    have h := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (le_top : (S.map (matrixLinearDef_18 t) : A.M.Sub Unit) ≤ ⊤)
    rwa [ConvexMeasureNs826.card_eq_lem_38, Fintype.card_unit, Nat.cast_one, one_mul, A.mass_2] at h
  have h_step_hyp_22378 : 0 ≤ idealFinrankLogDef A.F := by unfold idealFinrankLogDef; positivity
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hb hlq
  have h2 := mul_le_of_le_one_left h_step_hyp_22378 hlg
  simp only [Fintype.card_fin, Fintype.card_unit] at hvol
  simp only [logPrimeDef_4, finrankLogDef_12]
  push_cast at hvol ⊢
  nlinarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

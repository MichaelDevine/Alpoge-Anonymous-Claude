module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart2
import Proofs.WittSubspace.CoreArithmeticNs1216MatrixEq1088
import Proofs.WittSubspace.PlacedTensorLiouvillePadicSumLog

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace MatrixLinearNs110
variable {A : MatrixLinearNs110} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (ℓ : Nat.Primes)

open CoreArithmeticNs170 CoreArithmeticNs170.Sub

section Cast
variable (R : Type) [CommRing R]
omit [Fintype ι] in
private theorem matrix_lt_lem_2 [DecidableEq ι] : matrixMatrixDef_262 R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one
omit [Fintype ι] [Fintype μ] in
private theorem core_arithmetic_eq_of_matrix_lem (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matrixMatrixDef_262 R (s * t) = matrixMatrixDef_262 R s * matrixMatrixDef_262 R t :=
  Matrix.map_mul (f := Int.castRingHom R)
omit [Fintype ι] [Fintype κ] in
private theorem witt_subspace_eq_lem_3342 (f : κ → ι) : matrixMatrixDef_262 R (matrixDef_76 ℤ f) = matrixDef_76 R f := core_arithmetic_eq_lem_510 (Int.castRingHom R) f
omit [Fintype ι] [Fintype κ] in
private theorem witt_subspace_eq_lem_1232 (f : κ → ι) : matrixMatrixDef_262 R (matrixDef_76 ℤ f).transpose = (matrixDef_76 R f).transpose := by
  rw [← witt_subspace_eq_lem_3342 R]; rfl
omit [Fintype ι] [Fintype κ] in
private theorem matrix_lt_lem_152 (e : ι ≃ κ) : matrixDef_274 R e = matrixDef_76 R e.symm := by
  ext k i
  by_cases h : e i = k <;> simp [matrixDef_274, matrixDef_76, h, e.eq_symm_apply]
end Cast
private theorem witt_subspace_eq_of_matrix_lem_54 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : IsAbsExistsPred156 (s * t) S = IsAbsExistsPred156 s (IsAbsExistsPred156 t S) := by
  rw [IsAbsExistsPred156, core_arithmetic_eq_of_matrix_lem, ← Sub.matrix_eq_lem_46]
private theorem matrix_linear_eq_lem_4232 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (U : ι → M.Sub Unit) :
    ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U = Finset.univ.inf fun j => (U j).tensorLiouvilleDef_10 (matrixDef_76 K fun _ => j) :=
  (Finset.inf_univ_eq_iInf _).symm

private theorem convex_measure_le_lem_18 (S : A.M.Sub ι) : (A.pl ℓ).T.ConvexMeasureNs26 (A.IsPolynomialRingsExistsPred102 ℓ S) := (A.prop_fld_224 ℓ S).1
private theorem convex_measure_le_lem_2116 (S : A.M.Sub ι) : A.IsPolynomialRingsExistsPred102 ℓ S ∈ (A.pl ℓ).T.C ι := (convex_measure_le_lem_18 ℓ S).1
private theorem convex_measure_le_lem_3632 (S : A.M.Sub ι) : A.IsPolynomialRingsExistsPred102 ℓ S ≤ (A.pl ℓ).T.o.pow ι := (convex_measure_le_lem_18 ℓ S).2.1
theorem core_arithmetic_eq_lem_14748 : A.IsPolynomialRingsExistsPred102 ℓ (⊤ : A.M.Sub ι) = (A.pl ℓ).T.o.pow ι := 
  CoreArithmeticNs1216.core_arithmetic_eq_lem_12322 (convex_measure_le_lem_18 ℓ ⊤) CoreArithmeticNs1216.card_eq_zero_lem_52 (convex_measure_le_lem_3632 ℓ ⊤) (by
    rw [(A.prop_fld_224 ℓ ⊤).2, CoreArithmeticNs1216.matrix_card_le_lem_34, ConvexMeasureNs826.card_eq_lem_38, A.mass, mul_one])
theorem matrix_eq_lem_1346 : A.IsPolynomialRingsExistsPred102 ℓ (⊥ : A.M.Sub ι) = ⊥ := 
  (CoreArithmeticNs1216.core_arithmetic_eq_lem_12322 CoreArithmeticNs1216.convex_measure_eq_zero_lem_876 (convex_measure_le_lem_18 ℓ ⊥) bot_le (by rw [(A.prop_fld_224 ℓ ⊥).2, CoreArithmeticNs1216.core_arithmetic_eq_zero_lem_786, ConvexMeasureNs826.convex_measure_eq_zero_lem_754])).symm
theorem matrix_eq_lem_1782 (S S' : A.M.Sub ι) : A.IsPolynomialRingsExistsPred102 ℓ (S ⊓ S') = A.IsPolynomialRingsExistsPred102 ℓ S ⊓ A.IsPolynomialRingsExistsPred102 ℓ S' := by
  classical
  simpa only [matrix_lt_lem_2, matrix_eq_lem_2506] using A.core_arithmetic_eq_of_matrix_prime_lem_12 ℓ 1 S S'
theorem core_arithmetic_eq_of_matrix_lem_190 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.IsPolynomialRingsExistsPred102 ℓ (card_eq_lem_12 t S) = A.IsPolynomialRingsExistsPred102 ℓ S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥ := by
  rw [A.core_arithmetic_eq_of_matrix_prime_lem_12, matrix_eq_lem_1346]
private theorem witt_subspace_eq_of_matrix_lem_118 {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.IsPolynomialRingsExistsPred102 ℓ (s.inf fun j => (S j).tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (t j))) =
      (A.pl ℓ).T.o.pow ι ⊓ s.inf fun j => (A.IsPolynomialRingsExistsPred102 ℓ (S j)).tensorLiouvilleDef_10 (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using core_arithmetic_eq_lem_14748 ℓ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.core_arithmetic_eq_of_matrix_prime_lem_12, ih, inf_assoc, inf_comm (s.inf _)]
theorem witt_subspace_eq_lem_1292 {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.IsPolynomialRingsExistsPred102 ℓ (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S : A.M.Sub (ι × J)) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => A.IsPolynomialRingsExistsPred102 ℓ (S j) := by
  have h := witt_subspace_eq_of_matrix_lem_118 ℓ Finset.univ (fun j => matrixDef_76 ℤ fun i : ι => (i, j)) S
  simp only [witt_subspace_eq_lem_3342, ← core_arithmetic_eq_lem_5466] at h
  rw [h, inf_eq_right]
  exact fun x hx => submodule_iff_lem_6.2 fun p => submodule_iff_lem_6.1 (convex_measure_le_lem_3632 ℓ (S p.2) (matrix_linear_iff_lem_6.1 hx p.2)) p.1
open Classical in
theorem witt_subspace_eq_lem_3514 (U : ι → A.M.Sub Unit) : A.IsPolynomialRingsExistsPred102 ℓ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) =
    Finset.univ.inf fun j => (A.IsPolynomialRingsExistsPred102 ℓ (U j)).tensorLiouvilleDef_10 fun (_ : Unit) i => if i = j then 1 else 0 := by
  have h := witt_subspace_eq_of_matrix_lem_118 ℓ Finset.univ (fun j : ι => matrixDef_76 ℤ fun _ : Unit => j) U
  simp only [witt_subspace_eq_lem_3342] at h
  rw [matrix_linear_eq_lem_4232, h]
  refine inf_eq_right.2 fun x hx => submodule_iff_lem_6.2 fun j => ?_
  have := convex_measure_le_lem_3632 ℓ (U j) (core_arithmetic_iff_lem_32.1 (core_arithmetic_iff_lem_1006.1 hx j (Finset.mem_univ j)))
  rwa [matrix_mem_lem_262] at this
theorem witt_subspace_eq_of_matrix_lem_20 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 t S) = (A.IsPolynomialRingsExistsPred102 ℓ S).map t := by
  classical
  refine le_antisymm ?_ (A.convex_measure_eq_of_matrix_lem_88 ℓ t S)
  have h' : matrixMatrixDef_262 ℚ s * matrixMatrixDef_262 ℚ t = 1 := by rw [← core_arithmetic_eq_of_matrix_lem, h, matrix_lt_lem_2]
  have e : (1 - matrixMatrixDef_262 ℚ t * matrixMatrixDef_262 ℚ s) = matrixMatrixDef_262 ℚ (1 - t * s) := by
    rw [← core_arithmetic_eq_of_matrix_lem, ← matrix_lt_lem_2 ℚ]
    exact (Matrix.map_sub _ Int.cast_sub _ _).symm
  rw [IsAbsExistsPred156, core_arithmetic_eq_of_matrix_lem_616 h', core_arithmetic_eq_of_matrix_lem_616 h, A.core_arithmetic_eq_of_matrix_prime_lem_12, e, ← top_inf_eq (Sub.tensorLiouvilleDef_10 _ ⊥), core_arithmetic_eq_of_matrix_lem_190]
  exact inf_le_inf_right _ inf_le_right
theorem witt_subspace_eq_of_matrix_lem_128 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.pl ℓ).T.rel ((A.IsPolynomialRingsExistsPred102 ℓ S).map t) ((A.pl ℓ).T.tensorPower ϑ ((A.IsPolynomialRingsExistsPred102 ℓ S).map t)) =
      ENNReal.ofReal (ϑ * ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S)) := by
  have e := CoreArithmeticNs1216.core_arithmetic_eq_of_matrix_lem_202 t (convex_measure_le_lem_18 ℓ S) (core_arithmetic_eq_of_matrix_lem_190 ℓ t S ▸ convex_measure_le_lem_18 ℓ (card_eq_lem_12 t S)) h
  rw [← core_arithmetic_eq_of_matrix_lem_190, (A.prop_fld_224 ℓ S).2, (A.prop_fld_224 ℓ _).2, ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 ℚ t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (ConvexMeasureNs826.matrix_le_lem_220 _)) (mul_nonneg h (ConvexMeasureNs826.matrix_le_lem_220 _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e
theorem padic_val_det_eq_of_matrix_lem [DecidableEq ι] {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {t : Matrix ι κ ℤ} {S : A.M.Sub κ}
    (hS : IsAbsExistsPred156 t S = ⊤) :
    A.matrixMatrixPrimeDef ℓ (p * t) S = A.matrixMatrixPrimeDef ℓ t S + (padicValInt ℓ p.det : ℕ) := by
  have hq : IsUnit (matrixMatrixDef_262 ℚ p).det := by
    rw [matrixMatrixDef_262, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have hS' : IsAbsExistsPred156 (p * t) S = ⊤ := by
    rw [witt_subspace_eq_of_matrix_lem_54, hS]
    exact Sub.core_arithmetic_eq_of_matrix_lem_8 (Matrix.mul_nonsing_inv _ hq)
  have hle : (A.IsPolynomialRingsExistsPred102 ℓ S).map t ≤ (A.pl ℓ).T.o.pow ι := (A.convex_measure_eq_of_matrix_lem_88 ℓ t S).trans (convex_measure_le_lem_3632 ℓ _)
  unfold IsAbsExistsPred156 at hS hS'
  rw [matrixMatrixPrimeDef, matrixMatrixPrimeDef, hS, hS', core_arithmetic_eq_lem_14748, ← Sub.matrix_eq_lem_46,
    CoreArithmeticNs1216.witt_subspace_eq_of_matrix_det_lem A ℓ hp ((A.pl ℓ).T.matrix_mem_fld_2 t _ (convex_measure_le_lem_2116 ℓ S)) hle, CoreArithmeticNs1216.padic_val_det_eq_of_matrix_lem_2 A ℓ hp, add_comm]

theorem witt_subspace_eq_zero_of_matrix_lem_4 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.matrixMatrixPrimeDef ℓ t S = 0 := 
  (A.pl ℓ).T.convex_measure_eq_zero_lem_766 (witt_subspace_eq_of_matrix_lem_20 ℓ h S).le
theorem witt_subspace_eq_of_matrix_lem_18 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrixMatrixPrimeDef ℓ (s * t) S + (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ (card_eq_lem_12 s (IsAbsExistsPred156 t S))) ((A.IsPolynomialRingsExistsPred102 ℓ (card_eq_lem_12 (s * t) S)).map t) =
      A.matrixMatrixPrimeDef ℓ s (IsAbsExistsPred156 t S) + A.matrixMatrixPrimeDef ℓ t S := by
  have hXY : (A.IsPolynomialRingsExistsPred102 ℓ S).map t ≤ A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 t S) := A.convex_measure_eq_of_matrix_lem_88 ℓ t S
  have hK : A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 t S) ⊓ Sub.tensorLiouvilleDef_10 s ⊥ ⊓ (A.IsPolynomialRingsExistsPred102 ℓ S).map t = (A.IsPolynomialRingsExistsPred102 ℓ S ⊓ Sub.tensorLiouvilleDef_10 (s * t) ⊥).map t := by
    rw [← Sub.submodule_matrix_abs_lt_lem, submodule_matrix_eq_lem_14, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.matrixMatrixPrimeDef ℓ (s * t) S = A.matrixMatrixPrimeDef ℓ s (IsAbsExistsPred156 t S) +
      (A.pl ℓ).T.rel ((A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 t S)).map s) (((A.IsPolynomialRingsExistsPred102 ℓ S).map t).map s) := by
    rw [matrixMatrixPrimeDef, core_arithmetic_eq_of_matrix_lem, ← Sub.matrix_eq_lem_46, ← Sub.matrix_eq_lem_46]
    exact (A.pl ℓ).T.rel_add (Sub.matrix_le_lem_6 s hXY) (A.convex_measure_eq_of_matrix_lem_88 ℓ s (IsAbsExistsPred156 t S))
  have h₂ := (A.pl ℓ).T.core_arithmetic_eq_of_matrix_lem_782 s hXY
  rw [← (A.pl ℓ).T.prop_fld_2318 (_ ⊓ _), hK] at h₂
  rw [h₁, core_arithmetic_eq_of_matrix_lem_190, core_arithmetic_eq_of_matrix_lem_190, add_assoc, ← h₂]
  rfl
theorem witt_subspace_le_of_matrix_lem_42 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrixMatrixPrimeDef ℓ (s * t) S ≤ A.matrixMatrixPrimeDef ℓ s (IsAbsExistsPred156 t S) + A.matrixMatrixPrimeDef ℓ t S := 
  le_self_add.trans (witt_subspace_eq_of_matrix_lem_18 ℓ s t S).le
theorem padic_val_eq_of_matrix_lem {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrixMatrixPrimeDef ℓ (q • t) S = A.matrixMatrixPrimeDef ℓ t S + ENNReal.ofReal (padicValInt ℓ q * ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S)) := by
  classical
  have e : matrixMatrixDef_262 ℚ (q • t) = (q : ℚ) • matrixMatrixDef_262 ℚ t := by ext; simp
  have hC := (A.pl ℓ).T.matrix_mem_fld_2 t _ (convex_measure_le_lem_2116 ℓ S)
  have e' : (A.IsPolynomialRingsExistsPred102 ℓ S).map (q • t) = (A.pl ℓ).T.tensorPower (padicValInt ℓ q) ((A.IsPolynomialRingsExistsPred102 ℓ S).map t) := by
    rw [← A.coeffAbsSumDef ℓ _ hC q hq, Sub.matrix_eq_lem_46, Matrix.smul_mul, Matrix.one_mul]
  rw [matrixMatrixPrimeDef, e, matrix_linear_eq_of_matrix_lem_842 (Int.cast_ne_zero.2 hq).isUnit,
    (A.pl ℓ).T.rel_add (core_arithmetic_le_lem_4274 q t _) (A.convex_measure_eq_of_matrix_lem_88 ℓ t S), e', witt_subspace_eq_of_matrix_lem_128 ℓ t S (Nat.cast_nonneg _), matrixMatrixPrimeDef]
theorem matrix_eq_lem_1186 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ)
    (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    A.matrixMatrixPrimeDef ℓ (Matrix.fromBlocks t 0 0 t') (matrix_linear_prop_lem_1388 S S') = A.matrixMatrixPrimeDef ℓ t S + A.matrixMatrixPrimeDef ℓ t' S' := by
  have e : matrixMatrixDef_262 ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (matrixMatrixDef_262 ℚ t) 0 0 (matrixMatrixDef_262 ℚ t') := by
    simp [matrixMatrixDef_262, Matrix.fromBlocks_map]
  rw [matrixMatrixPrimeDef, e, matrix_eq_lem_878, A.prop_fld_1888, A.prop_fld_1888, matrix_eq_lem_878, CoreArithmeticNs3730.core_arithmetic_eq_lem_420, matrixMatrixPrimeDef, matrixMatrixPrimeDef]
theorem witt_subspace_eq_of_matrix_lem_4 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : A.matrixMatrixPrimeDef ℓ (t.submatrix f.symm e.symm) (combinatoricsGraphDef_24 e S) = A.matrixMatrixPrimeDef ℓ t S := by
  classical
  have he : matrixDef_76 ℤ e * matrixDef_76 ℤ e.symm = 1 := by ext; simp [core_arithmetic_eq_of_matrix_lem_92, matrixDef_76, Matrix.one_apply, eq_comm]
  have hf : matrixDef_76 ℤ f * matrixDef_76 ℤ f.symm = 1 := by ext; simp [core_arithmetic_eq_of_matrix_lem_92, matrixDef_76, Matrix.one_apply, eq_comm]
  have hc : t.submatrix f.symm e.symm * matrixDef_76 ℤ e.symm = matrixDef_76 ℤ f.symm * t := by
    rw [core_arithmetic_eq_of_matrix_lem_92 f.symm]
    ext; simp [matrixDef_76, Matrix.mul_apply, Equiv.eq_symm_apply, @eq_comm _ (e _)]
  have h₁ : IsAbsExistsPred156 (t.submatrix f.symm e.symm) (IsAbsExistsPred156 (matrixDef_76 ℤ e.symm) S) = IsAbsExistsPred156 (matrixDef_76 ℤ f.symm) (IsAbsExistsPred156 t S) := by
    rw [← witt_subspace_eq_of_matrix_lem_54, hc, witt_subspace_eq_of_matrix_lem_54]
  have h₂ := witt_subspace_eq_of_matrix_lem_20 ℓ he S
  have h₃ := witt_subspace_eq_of_matrix_lem_20 ℓ hf (IsAbsExistsPred156 t S)
  unfold IsAbsExistsPred156 at h₁ h₂ h₃
  rw [matrixMatrixPrimeDef, combinatoricsGraphDef_24, matrix_lt_lem_152, ← witt_subspace_eq_lem_3342, h₁, h₂, h₃, Sub.matrix_eq_lem_46, hc, ← Sub.matrix_eq_lem_46, CoreArithmeticNs3730.core_arithmetic_eq_of_matrix_lem_112 _ hf,
    matrixMatrixPrimeDef]
theorem witt_subspace_eq_of_matrix_lem_96 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrixMatrixPrimeDef ℓ t ((A.act.hom g).app ι S) = A.matrixMatrixPrimeDef ℓ t S := by
  rw [matrixMatrixPrimeDef, ← (A.act.hom g).core_arithmetic_eq_lem_4674, ← A.prop_fld_916, ← A.prop_fld_916, ← (A.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).map g t _ (convex_measure_le_lem_2116 ℓ S),
    (A.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).rel g _ (convex_measure_le_lem_2116 ℓ _) _ ((A.pl ℓ).T.matrix_mem_fld_2 t _ (convex_measure_le_lem_2116 ℓ S)), matrixMatrixPrimeDef]
theorem matrix_eq_lem_808 [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.matrixPrimeDef_8 ℓ S S' = A.matrixMatrixPrimeDef_2 ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (matrix_linear_prop_lem_1388 S S') := by
  have e : matrixMatrixDef_262 ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = Matrix.fromCols 1 1 := by
    rw [matrixMatrixDef_262, Matrix.fromCols_map, ← matrixMatrixDef_262, matrix_lt_lem_2]
  rw [matrixMatrixPrimeDef_2, e, matrix_eq_lem_624, A.prop_fld_1888, matrix_eq_lem_624, matrixPrimeDef_8]
  simp only [Sub.matrix_eq_lem]
theorem matrix_ne_lem_22 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.matrixMatrixPrimeDef_2 ℓ t S = (A.matrixMatrixPrimeDef ℓ t S).toReal := rfl
theorem log_ne_zero_of_matrix_lem {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.logPrimeSumDef_10 t S ≠ ∞) : A.matrixMatrixPrimeDef ℓ t S ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
private theorem log_eq_of_matrix_lem (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (ENNReal.ofReal (Real.log ℓ) * A.matrixMatrixPrimeDef ℓ t S).toReal = Real.log ℓ * A.matrixMatrixPrimeDef_2 ℓ t S := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), matrix_ne_lem_22]
theorem matrix_log_prime_ne_lem {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.logPrimeSumDef_10 t S ≠ ∞) : A.tau_2 t S = (A.logPrimeSumDef_10 t S).toReal := by
  rw [logPrimeSumDef_10, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), tau_2]
  simp only [log_eq_of_matrix_lem]
theorem log_prime_eq_of_matrix_lem {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.logPrimeSumDef_10 t S ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.matrixMatrixPrimeDef_2 ℓ t S := by
  simpa only [log_eq_of_matrix_lem] using ENNReal.summable_toReal h
theorem log_abs_eq_of_matrix_lem_2 {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.logPrimeSumDef_10 (q • t) S = A.logPrimeSumDef_10 t S + ENNReal.ofReal (ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S) * Real.log |(q : ℝ)|) := by
  have hsum := (padic_val_has_sum_log_eq_lem q).mul_left (ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S))
  have hpos : ∀ ℓ : Nat.Primes, 0 ≤ ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S) * (Real.log ℓ * padicValInt ℓ q) := fun ℓ =>
    mul_nonneg (ConvexMeasureNs826.matrix_le_lem_220 _) (mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hpos hsum.summable, logPrimeSumDef_10, logPrimeSumDef_10, ← ENNReal.tsum_add]
  refine tsum_congr fun ℓ => ?_
  rw [padic_val_eq_of_matrix_lem ℓ hq, mul_add, ← ENNReal.ofReal_mul (Real.log_natCast_nonneg _)]
  congr 2
  ring

variable (P : Nat.Primes)
theorem witt_subspace_eq_lem_2762 : A.red P (⊤ : A.M.Sub ι) = ⊤ := 
  ConvexMeasureNs826.core_arithmetic_le_lem_3452 le_top (by rw [A.convex_measure_eq_lem_6836, ConvexMeasureNs826.card_eq_lem_38, ConvexMeasureNs826.card_eq_lem_38, A.mass, (A.res P).mass])
theorem matrix_le_lem_152 : A.red P (⊥ : A.M.Sub ι) = ⊥ := 
  (ConvexMeasureNs826.core_arithmetic_le_lem_3452 bot_le (by rw [A.convex_measure_eq_lem_6836, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, ConvexMeasureNs826.convex_measure_eq_zero_lem_754])).symm
private theorem witt_subspace_le_of_matrix_lem_40 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : S.map (matrixMatrixDef_262 ℚ t) ≤ S') :
    (A.red P S).map (matrixMatrixDef_262 _ t) ≤ A.red P S' := (A.convex_measure_le_of_matrix_lem_34 P t S).1.trans ((A.red P).monotone h)
theorem witt_subspace_eq_lem_1636 (U : ι → A.M.Sub Unit) : A.red P (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) = ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun j => A.red P (U j) := by
  classical
  rw [matrix_linear_eq_lem_4232, matrix_linear_eq_lem_4232]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (core_arithmetic_le_of_matrix_sum_lem _ _ (core_arithmetic_eq_of_sum_lem _ ι) fun j => ?_)
  · rw [← witt_subspace_eq_lem_3342]
    exact submodule_matrix_iff_lem_4.1 (witt_subspace_le_of_matrix_lem_40 P (submodule_matrix_iff_lem_4.2 (witt_subspace_eq_lem_3342 ℚ _ ▸ Finset.inf_le hj)))
  · rw [← witt_subspace_eq_lem_1232]
    exact witt_subspace_le_of_matrix_lem_40 P (witt_subspace_eq_lem_1232 ℚ _ ▸ core_arithmetic_le_lem_416 U j)
theorem matrix_linear_eq_of_prime_lem_100 {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.red P (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S : A.M.Sub (ι × J)) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => A.red P (S j) := by
  classical
  rw [core_arithmetic_eq_lem_5466 fun j => A.red P (S j)]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (core_arithmetic_le_of_matrix_sum_lem _ _ (core_arithmetic_eq_of_sum_lem_16 _ ι J) fun j => ?_)
  · rw [← witt_subspace_eq_lem_3342, core_arithmetic_eq_lem_5466]
    exact submodule_matrix_iff_lem_4.1 (witt_subspace_le_of_matrix_lem_40 P (submodule_matrix_iff_lem_4.2 (witt_subspace_eq_lem_3342 ℚ _ ▸ Finset.inf_le hj)))
  · rw [← witt_subspace_eq_lem_1232]
    exact witt_subspace_le_of_matrix_lem_40 P (witt_subspace_eq_lem_1232 ℚ _ ▸ core_arithmetic_le_lem_6246 S j)
theorem witt_subspace_le_of_matrix_lem_26 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    A.red P (S ⊓ S'.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t)) ≤ A.red P S ⊓ (A.red P S').tensorLiouvilleDef_10 (matrixMatrixDef_262 _ t) := 
  le_inf ((A.red P).monotone inf_le_left)
    (submodule_matrix_iff_lem_4.1 (witt_subspace_le_of_matrix_lem_40 P (submodule_matrix_iff_lem_4.2 inf_le_right)))
theorem witt_subspace_le_of_matrix_lem_12 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (X : (A.res P).M.Sub ι) (h : A.matrixMatrixPrimeDef P t S ≠ ∞) :
    ConvexMeasureNs2062.convexMeasureDef_34 (A.red P (IsAbsExistsPred156 t S)) (X.map (matrixMatrixDef_262 _ t) : (A.res P).M.Sub κ) +
      ConvexMeasureNs2062.convexMeasureDef_34 (A.red P (card_eq_lem_12 t S)) (X ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 _ t) ⊥) ≤
    ConvexMeasureNs2062.convexMeasureDef_34 (A.red P S) X + 2 * A.matrixMatrixPrimeDef_2 P t S := by
  obtain ⟨hle, hrel⟩ := A.convex_measure_le_of_matrix_lem_34 P t S
  have det_exists_lem_30 : A.red P (card_eq_lem_12 t S) ≤ A.red P S ⊓ Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 _ t) ⊥ := matrix_le_lem_152 (ι := κ) P ▸ witt_subspace_le_of_matrix_lem_26 P t S ⊥
  have h₁ : ConvexMeasureNs2062.convexMeasureDef_34 (A.red P (IsAbsExistsPred156 t S)) ((A.red P S).map (matrixMatrixDef_262 _ t) : (A.res P).M.Sub κ) ≤ A.matrixMatrixPrimeDef_2 P t S := by
    rw [ConvexMeasureNs826.convex_measure_eq_lem_1834 hle, ← ConvexMeasureNs826.core_arithmetic_le_lem_3296 hle]
    exact ENNReal.toReal_mono h hrel
  have h₂ : ConvexMeasureNs2062.convexMeasureDef_34 (A.red P (card_eq_lem_12 t S)) (A.red P S ⊓ Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 _ t) ⊥) =
      ConvexMeasureNs2062.convexMeasureDef_34 (A.red P (IsAbsExistsPred156 t S)) ((A.red P S).map (matrixMatrixDef_262 _ t) : (A.res P).M.Sub κ) := by
    have e := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 ℚ t) S
    have e' := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 _ t) (A.red P S)
    rw [ConvexMeasureNs2062.convex_measure_le_lem_2826, ConvexMeasureNs826.convex_measure_eq_lem_1834 det_exists_lem_30, ConvexMeasureNs826.convex_measure_eq_lem_1834 hle, A.convex_measure_eq_lem_6836, A.convex_measure_eq_lem_6836]
    rw [A.convex_measure_eq_lem_6836] at e'
    linarith
  have h₃ := ConvexMeasureNs826.core_arithmetic_le_of_matrix_lem_80 (matrixMatrixDef_262 _ t) (A.red P S) X
  have h₄ := ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (A.red P (IsAbsExistsPred156 t S)) ((A.red P S).map (matrixMatrixDef_262 _ t) : (A.res P).M.Sub κ)
    (X.map (matrixMatrixDef_262 _ t))
  have h₅ := ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (A.red P (card_eq_lem_12 t S)) (A.red P S ⊓ Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 _ t) ⊥)
    (X ⊓ Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 _ t) ⊥)
  linarith

end MatrixLinearNs110
end PlacedTensorLiouville

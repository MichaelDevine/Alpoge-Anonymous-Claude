module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5
import Proofs.WittSubspace.CoreArithmeticNs1216MatrixEq1088Part2
import Proofs.WittSubspace.PlacedTensorLiouvillePadicSumLogPart2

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
private theorem core_arithmetic_eq_of_matrix_lem (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    matrixMatrixDef_262 R (s * t) = matrixMatrixDef_262 R s * matrixMatrixDef_262 R t :=
  Matrix.map_mul (f := Int.castRingHom R)
omit [Fintype ι] [Fintype κ] [Fintype μ] in
private theorem matrix_linear_eq_of_matrix_lem_660 (s : Matrix ι κ ℤ) (t : Matrix ι μ ℤ) :
    matrixMatrixDef_262 R (Matrix.fromCols s t) = Matrix.fromCols (matrixMatrixDef_262 R s) (matrixMatrixDef_262 R t) := by
  ext i (j | j) <;> rfl
omit [Fintype ι] [Fintype κ] in
private theorem matrix_linear_eq_of_matrix_lem_1402 {ι' κ' : Type} (s : Matrix κ ι ℤ) (t : Matrix κ' ι' ℤ) :
    matrixMatrixDef_262 R (Matrix.fromBlocks s 0 0 t) = Matrix.fromBlocks (matrixMatrixDef_262 R s) 0 0 (matrixMatrixDef_262 R t) := by
  ext (i | i) (j | j) <;> simp [matrixMatrixDef_262]
end Cast

private theorem witt_subspace_eq_of_matrix_lem_54 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    IsAbsExistsPred156 (s * t) S = IsAbsExistsPred156 s (IsAbsExistsPred156 t S) := by
  simp only [IsAbsExistsPred156, core_arithmetic_eq_of_matrix_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_46]
private theorem matrix_linear_eq_lem_4232 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (U : ι → M.Sub Unit) :
    ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U = Finset.univ.inf fun j => (U j).tensorLiouvilleDef_10 (matrixMatrixDef_262 K (matrixDef_76 ℤ fun _ : Unit => j)) := by
  simp only [matrixMatrixDef_262, ← Int.coe_castRingHom, core_arithmetic_eq_lem_510, Finset.inf_univ_eq_iInf]
  rfl
private theorem submodule_eq_lem_2 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {J : Type} [Fintype J] (X : J → M.Sub ι) :
    CoreArithmeticNs170.Sub.coreArithmeticDef_34 X = Finset.univ.inf fun j => (X j).tensorLiouvilleDef_10 (matrixMatrixDef_262 K (matrixDef_76 ℤ fun i : ι => (i, j))) := by
  rw [core_arithmetic_eq_lem_5466 X]
  simp only [matrixMatrixDef_262, ← Int.coe_castRingHom, core_arithmetic_eq_lem_510]
private theorem witt_subspace_le_lem_326 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} [DecidableEq ι] (U : ι → M.Sub Unit)
    (j : ι) :
    (U j).map (matrixDef_76 K fun _ : Unit => j).transpose ≤
      Finset.univ.inf fun k => (U k).tensorLiouvilleDef_10 (matrixDef_76 K fun _ : Unit => k) := by
  rintro _ ⟨x, hx, rfl⟩
  refine core_arithmetic_iff_lem_1006.2 fun k _ => core_arithmetic_iff_lem_32.2 ?_
  by_cases h : k = j
  · subst h
    simpa [matrix_sum_iff_lem_12, matrixDef_76] using hx
  · simp only [matrix_sum_iff_lem_12, matrixDef_76, Matrix.transpose_apply, h, ite_false, _root_.zero_smul,
      Finset.sum_const_zero]
    exact (U k).1.zero_mem
private theorem witt_subspace_eq_of_matrix_lem_118 {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.IsPolynomialRingsExistsPred102 ℓ (s.inf fun j => (S j).tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (t j))) =
      (A.pl ℓ).T.o.pow ι ⊓ s.inf fun j => (A.IsPolynomialRingsExistsPred102 ℓ (S j)).tensorLiouvilleDef_10 (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, Finset.inf_empty, inf_top_eq]
    exact (A.primePrimeDef_18 ℓ).core_arithmetic_eq_lem_14748 A.mass
  | insert j s hj ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.core_arithmetic_eq_of_matrix_prime_lem_12, ih]
    ac_rfl
theorem core_arithmetic_eq_lem_14748 : A.IsPolynomialRingsExistsPred102 ℓ (⊤ : A.M.Sub ι) = (A.pl ℓ).T.o.pow ι :=
  (A.primePrimeDef_18 ℓ).core_arithmetic_eq_lem_14748 A.mass
theorem matrix_eq_lem_1346 : A.IsPolynomialRingsExistsPred102 ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (A.primePrimeDef_18 ℓ).matrix_eq_lem_1346
theorem matrix_eq_lem_1782 (S S' : A.M.Sub ι) : A.IsPolynomialRingsExistsPred102 ℓ (S ⊓ S') = A.IsPolynomialRingsExistsPred102 ℓ S ⊓ A.IsPolynomialRingsExistsPred102 ℓ S' :=
  (A.primePrimeDef_18 ℓ).matrix_eq_lem_1782 S S'
theorem core_arithmetic_eq_of_matrix_lem_190 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.IsPolynomialRingsExistsPred102 ℓ (card_eq_lem_12 t S) = A.IsPolynomialRingsExistsPred102 ℓ S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥ := by
  change A.IsPolynomialRingsExistsPred102 ℓ (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t) ⊥) = _
  rw [A.core_arithmetic_eq_of_matrix_prime_lem_12, matrix_eq_lem_1346]
theorem witt_subspace_eq_lem_1292 {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.IsPolynomialRingsExistsPred102 ℓ (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S : A.M.Sub (ι × J)) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => A.IsPolynomialRingsExistsPred102 ℓ (S j) := by
  classical
  rw [submodule_eq_lem_2, witt_subspace_eq_of_matrix_lem_118, core_arithmetic_eq_lem_5466]
  refine inf_eq_right.2 fun x hx => submodule_iff_lem_6.2 fun p => ?_
  have hj := core_arithmetic_iff_lem_32.mp ((core_arithmetic_iff_lem_1006.mp hx) p.2 (Finset.mem_univ _))
  exact submodule_iff_lem_6.1 ((A.prop_fld_224 ℓ (S p.2)).1.2.1 hj) p.1
open Classical in
theorem witt_subspace_eq_lem_3514 (U : ι → A.M.Sub Unit) : A.IsPolynomialRingsExistsPred102 ℓ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) =
    Finset.univ.inf fun j => (A.IsPolynomialRingsExistsPred102 ℓ (U j)).tensorLiouvilleDef_10 fun (_ : Unit) i => if i = j then 1 else 0 := by
  rw [matrix_linear_eq_lem_4232, witt_subspace_eq_of_matrix_lem_118]
  refine inf_eq_right.2 fun x hx => submodule_iff_lem_6.2 fun j => ?_
  have hj := core_arithmetic_iff_lem_32.mp ((core_arithmetic_iff_lem_1006.mp hx) j (Finset.mem_univ j))
  exact submodule_iff_lem_6.1 ((A.prop_fld_224 ℓ (U j)).1.2.1 hj) ()
theorem witt_subspace_eq_of_matrix_lem_20 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 t S) = (A.IsPolynomialRingsExistsPred102 ℓ S).map t := by
  classical
  refine le_antisymm ?_ (A.convex_measure_eq_of_matrix_lem_88 ℓ t S)
  have hq : matrixMatrixDef_262 ℚ s * matrixMatrixDef_262 ℚ t = 1 := by
    rw [← core_arithmetic_eq_of_matrix_lem, h, matrix_lt_lem_2]
  have hsub : (1 : Matrix κ κ ℚ) - matrixMatrixDef_262 ℚ t * matrixMatrixDef_262 ℚ s = matrixMatrixDef_262 ℚ (1 - t * s) := by
    rw [show matrixMatrixDef_262 ℚ (1 - t * s) = matrixMatrixDef_262 ℚ 1 - matrixMatrixDef_262 ℚ (t * s) from
      Matrix.map_sub _ (fun a b => Int.cast_sub a b) _ _, core_arithmetic_eq_of_matrix_lem,
      matrix_lt_lem_2]
  have e : IsAbsExistsPred156 t S = ((⊤ : A.M.Sub κ) ⊓ tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ s) S) ⊓ tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (1 - t * s)) ⊥ := by
    change map (matrixMatrixDef_262 ℚ t) S = _
    rw [core_arithmetic_eq_of_matrix_lem_616 hq, hsub, top_inf_eq, inf_comm]
  rw [e, A.core_arithmetic_eq_of_matrix_prime_lem_12, A.core_arithmetic_eq_of_matrix_prime_lem_12, matrix_eq_lem_1346, core_arithmetic_eq_of_matrix_lem_616 h]
  exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
theorem witt_subspace_eq_of_matrix_lem_128 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.pl ℓ).T.rel ((A.IsPolynomialRingsExistsPred102 ℓ S).map t) ((A.pl ℓ).T.tensorPower ϑ ((A.IsPolynomialRingsExistsPred102 ℓ S).map t)) =
      ENNReal.ofReal (ϑ * ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S)) := by
  have hX := A.prop_fld_224 ℓ S
  have hK := A.prop_fld_224 ℓ (card_eq_lem_12 t S)
  rw [core_arithmetic_eq_of_matrix_lem_190] at hK
  have e := CoreArithmeticNs1216.core_arithmetic_eq_of_matrix_lem_202 t hX.1 hK.1 h
  rw [hK.2, hX.2, ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 ℚ t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (ConvexMeasureNs826.matrix_le_lem_220 _)) (mul_nonneg h (ConvexMeasureNs826.matrix_le_lem_220 _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e
theorem padic_val_det_eq_of_matrix_lem [DecidableEq ι] {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {t : Matrix ι κ ℤ} {S : A.M.Sub κ}
    (hS : IsAbsExistsPred156 t S = ⊤) :
    A.matrixMatrixPrimeDef ℓ (p * t) S = A.matrixMatrixPrimeDef ℓ t S + (padicValInt ℓ p.det : ℕ) := by
  have hY : (A.IsPolynomialRingsExistsPred102 ℓ S).map t ∈ (A.pl ℓ).T.C ι := (A.pl ℓ).T.matrix_mem_fld_2 t _ (A.prop_fld_224 ℓ S).1.1
  have hS' : CoreArithmeticNs170.Sub.map (matrixMatrixDef_262 ℚ t) S = ⊤ := hS
  have hle : (A.IsPolynomialRingsExistsPred102 ℓ S).map t ≤ (A.pl ℓ).T.o.pow ι :=
    (A.convex_measure_eq_of_matrix_lem_88 ℓ t S).trans (by rw [hS', core_arithmetic_eq_lem_14748])
  have hu : IsUnit (matrixMatrixDef_262 ℚ p).det := by
    rw [show (matrixMatrixDef_262 ℚ p).det = ((p.det : ℤ) : ℚ) from (RingHom.map_det (Int.castRingHom ℚ) p).symm]
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hp)
  have matrix_linear_exists_lem_288 : CoreArithmeticNs170.Sub.map (matrixMatrixDef_262 ℚ (p * t)) S = ⊤ := by
    rw [core_arithmetic_eq_of_matrix_lem, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46, hS']
    exact core_arithmetic_eq_of_matrix_lem_8 (Matrix.mul_nonsing_inv _ hu)
  unfold matrixMatrixPrimeDef
  rw [matrix_linear_exists_lem_288, hS', core_arithmetic_eq_lem_14748, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46, CoreArithmeticNs1216.witt_subspace_eq_of_matrix_det_lem A ℓ hp hY hle, CoreArithmeticNs1216.padic_val_det_eq_of_matrix_lem_2 A ℓ hp,
      add_comm]

theorem witt_subspace_eq_zero_of_matrix_lem_4 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.matrixMatrixPrimeDef ℓ t S = 0 := by
  change (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 t S)) ((A.IsPolynomialRingsExistsPred102 ℓ S).map t) = 0
  rw [witt_subspace_eq_of_matrix_lem_20 ℓ h, CoreArithmeticNs3730.matrix_linear_eq_zero_lem_1078]
theorem witt_subspace_eq_of_matrix_lem_18 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrixMatrixPrimeDef ℓ (s * t) S + (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ (card_eq_lem_12 s (IsAbsExistsPred156 t S))) ((A.IsPolynomialRingsExistsPred102 ℓ (card_eq_lem_12 (s * t) S)).map t) =
      A.matrixMatrixPrimeDef ℓ s (IsAbsExistsPred156 t S) + A.matrixMatrixPrimeDef ℓ t S := by
  have hK : (A.IsPolynomialRingsExistsPred102 ℓ (card_eq_lem_12 (s * t) S)).map t = (A.IsPolynomialRingsExistsPred102 ℓ S).map t ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 s ⊥ := by
    rw [core_arithmetic_eq_of_matrix_lem_190, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, submodule_matrix_eq_lem_14]
  have htX : (A.IsPolynomialRingsExistsPred102 ℓ S).map t ≤ A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 t S) := A.convex_measure_eq_of_matrix_lem_88 ℓ t S
  have hsY : (A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 t S)).map s ≤ A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 s (IsAbsExistsPred156 t S)) := A.convex_measure_eq_of_matrix_lem_88 ℓ s _
  unfold matrixMatrixPrimeDef
  rw [show CoreArithmeticNs170.Sub.map (matrixMatrixDef_262 ℚ (s * t)) S = IsAbsExistsPred156 s (IsAbsExistsPred156 t S) from witt_subspace_eq_of_matrix_lem_54 s t S, hK, ←
      CoreArithmeticNs170.Sub.matrix_eq_lem_46, core_arithmetic_eq_of_matrix_lem_190,
    (A.pl ℓ).T.rel_add (matrix_le_lem_6 s htX) hsY, CoreArithmeticNs3730.core_arithmetic_eq_of_matrix_lem_782 _ s htX, add_assoc]
  congr 2
  exact CoreArithmeticNs3730.matrix_linear_le_lem_34 _ (le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_left))
    (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right))))
theorem witt_subspace_le_of_matrix_lem_42 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrixMatrixPrimeDef ℓ (s * t) S ≤ A.matrixMatrixPrimeDef ℓ s (IsAbsExistsPred156 t S) + A.matrixMatrixPrimeDef ℓ t S :=
  le_self_add.trans_eq (witt_subspace_eq_of_matrix_lem_18 ℓ s t S)
theorem padic_val_eq_of_matrix_lem {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrixMatrixPrimeDef ℓ (q • t) S = A.matrixMatrixPrimeDef ℓ t S + ENNReal.ofReal (padicValInt ℓ q * ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S)) := by
  classical
  have hc : matrixMatrixDef_262 ℚ (q • t) = (q : ℚ) • matrixMatrixDef_262 ℚ t := by
    ext i j
    simp [matrixMatrixDef_262]
  have hI : CoreArithmeticNs170.Sub.map (matrixMatrixDef_262 ℚ (q • t)) S = CoreArithmeticNs170.Sub.map (matrixMatrixDef_262 ℚ t) S := by
    refine le_antisymm (hc ▸ core_arithmetic_le_lem_4274 _ _ _) ?_
    conv_lhs => rw [← inv_smul_smul₀ (Int.cast_ne_zero.2 hq : (q : ℚ) ≠ 0) (matrixMatrixDef_262 ℚ t), ← hc]
    exact core_arithmetic_le_lem_4274 _ _ _
  have hX : (A.IsPolynomialRingsExistsPred102 ℓ S).map t ∈ (A.pl ℓ).T.C κ := (A.pl ℓ).T.matrix_mem_fld_2 t _ (A.prop_fld_224 ℓ S).1.1
  have hm : (A.IsPolynomialRingsExistsPred102 ℓ S).map (q • t) = (A.pl ℓ).T.tensorPower (padicValInt ℓ q) ((A.IsPolynomialRingsExistsPred102 ℓ S).map t) := by
    rw [← A.coeffAbsSumDef ℓ _ hX q hq, CoreArithmeticNs170.Sub.matrix_eq_lem_46, Matrix.smul_mul, Matrix.one_mul]
  unfold matrixMatrixPrimeDef
  rw [hI, hm, (A.pl ℓ).T.rel_add ((A.pl ℓ).T.polynomial_rings_le_lem_388 _ (Nat.cast_nonneg _) _ hX) (A.convex_measure_eq_of_matrix_lem_88 ℓ t S),
    witt_subspace_eq_of_matrix_lem_128 ℓ t S (Nat.cast_nonneg _)]
theorem matrix_eq_lem_1186 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ)
    (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    A.matrixMatrixPrimeDef ℓ (Matrix.fromBlocks t 0 0 t') (matrix_linear_prop_lem_1388 S S') = A.matrixMatrixPrimeDef ℓ t S + A.matrixMatrixPrimeDef ℓ t' S' := by
  unfold matrixMatrixPrimeDef
  rw [matrix_linear_eq_of_matrix_lem_1402, matrix_eq_lem_878, A.prop_fld_1888, A.prop_fld_1888, matrix_eq_lem_878, CoreArithmeticNs3730.core_arithmetic_eq_lem_420]
theorem witt_subspace_eq_of_matrix_lem_4 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : A.matrixMatrixPrimeDef ℓ (t.submatrix f.symm e.symm) (combinatoricsGraphDef_24 e S) = A.matrixMatrixPrimeDef ℓ t S := by
  classical
  have hP : ∀ {α β : Type} [Fintype α] [Fintype β] (g : α ≃ β), matrixDef_274 ℤ g.symm * matrixDef_274 ℤ g = 1 := by
    intro α β _ _ g
    ext a b
    simp [matrixDef_274, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hc : ∀ {α β : Type} (g : α ≃ β), matrixMatrixDef_262 ℚ (matrixDef_274 ℤ g) = matrixDef_274 ℚ g := by
    intro α β g
    ext a b
    simp [matrixMatrixDef_262, matrixDef_274, apply_ite]
  have key : t.submatrix f.symm e.symm * matrixDef_274 ℤ e = matrixDef_274 ℤ f * t := by
    ext k i
    simp only [matrixDef_274, Matrix.mul_apply, Matrix.submatrix_apply, mul_ite, ite_mul, mul_one, one_mul,
      mul_zero, zero_mul]
    simp
    simp [← Equiv.eq_symm_apply]
  have hS : combinatoricsGraphDef_24 e S = IsAbsExistsPred156 (matrixDef_274 ℤ e) S := by
    change CoreArithmeticNs170.Sub.map (matrixDef_274 ℚ e) S = CoreArithmeticNs170.Sub.map (matrixMatrixDef_262 ℚ (matrixDef_274 ℤ e)) S
    rw [hc]
  unfold matrixMatrixPrimeDef
  rw [show CoreArithmeticNs170.Sub.map (matrixMatrixDef_262 ℚ (t.submatrix f.symm e.symm)) (combinatoricsGraphDef_24 e S) = IsAbsExistsPred156 (matrixDef_274 ℤ f) (IsAbsExistsPred156 t S)
      by
      rw [hS]
      change IsAbsExistsPred156 _ (IsAbsExistsPred156 (matrixDef_274 ℤ e) S) = _
      rw [← witt_subspace_eq_of_matrix_lem_54, ← witt_subspace_eq_of_matrix_lem_54, key],
    hS, witt_subspace_eq_of_matrix_lem_20 ℓ (hP e) S, witt_subspace_eq_of_matrix_lem_20 ℓ (hP f) (IsAbsExistsPred156 t
        S), CoreArithmeticNs170.Sub.matrix_eq_lem_46, key, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46,
    CoreArithmeticNs3730.core_arithmetic_eq_of_matrix_lem_112 _ (hP f)]
theorem witt_subspace_eq_of_matrix_lem_96 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrixMatrixPrimeDef ℓ t ((A.act.hom g).app ι S) = A.matrixMatrixPrimeDef ℓ t S := by
  unfold matrixMatrixPrimeDef
  have hC : ∀ {α : Type} [Fintype α] (X : A.M.Sub α), A.IsPolynomialRingsExistsPred102 ℓ X ∈ (A.pl ℓ).T.C α :=
    fun X => (A.prop_fld_224 ℓ X).1.1
  rw [← (A.act.hom g).core_arithmetic_eq_lem_4674, ← A.prop_fld_916, ← A.prop_fld_916, ← (A.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).map g t _ (hC S),
    (A.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).rel g _ (hC _) _ ((A.pl ℓ).T.matrix_mem_fld_2 t _ (hC S))]
theorem matrix_eq_lem_808 [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.matrixPrimeDef_8 ℓ S S' = A.matrixMatrixPrimeDef_2 ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (matrix_linear_prop_lem_1388 S S') := by
  simp only [matrixPrimeDef_8, matrixMatrixPrimeDef_2, matrix_linear_prop_lem_1388, matrix_linear_eq_of_matrix_lem_660, matrix_lt_lem_2, matrix_eq_lem_624,
    Sub.matrix_eq_lem, A.prop_fld_1888]
theorem matrix_ne_lem_22 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.matrixMatrixPrimeDef_2 ℓ t S = (A.matrixMatrixPrimeDef ℓ t S).toReal :=
  rfl
theorem log_ne_zero_of_matrix_lem {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.logPrimeSumDef_10 t S ≠ ∞) : A.matrixMatrixPrimeDef ℓ t S ≠ ∞ :=
    fun htop => ENNReal.ne_top_of_tsum_ne_top h ℓ <| by
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.log_pos (mod_cast ℓ.2.one_lt))).ne']
theorem matrix_log_prime_ne_lem {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.logPrimeSumDef_10 t S ≠ ∞) : A.tau_2 t S = (A.logPrimeSumDef_10 t S).toReal := by
  unfold MatrixLinearNs110.tau_2 MatrixLinearNs110.logPrimeSumDef_10
  rw [ENNReal.tsum_toReal_eq fun ℓ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (log_ne_zero_of_matrix_lem ℓ h)]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), matrix_ne_lem_22]
theorem log_prime_eq_of_matrix_lem {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.logPrimeSumDef_10 t S ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.matrixMatrixPrimeDef_2 ℓ t S :=
  (ENNReal.summable_toReal h).congr fun ℓ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), matrix_ne_lem_22]
theorem log_abs_eq_of_matrix_lem_2 {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.logPrimeSumDef_10 (q • t) S = A.logPrimeSumDef_10 t S + ENNReal.ofReal (ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S) * Real.log |(q : ℝ)|) := by
  have hs : HasSum (fun ℓ : Nat.Primes => Real.log ℓ * (padicValInt ℓ q * ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S)))
      (ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S) * Real.log |(q : ℝ)|) := by
    convert (padic_val_has_sum_log_eq_lem q).mul_right (ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S)) using 1
    · funext ℓ
      ring
    · ring
  have e : ∀ ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * A.matrixMatrixPrimeDef ℓ (q • t) S =
      ENNReal.ofReal (Real.log ℓ) * A.matrixMatrixPrimeDef ℓ t S +
        ENNReal.ofReal (Real.log ℓ * (padicValInt ℓ q * ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S))) := fun ℓ => by
    rw [padic_val_eq_of_matrix_lem ℓ hq, mul_add, ENNReal.ofReal_mul (Real.log_natCast_nonneg _)]
  unfold MatrixLinearNs110.logPrimeSumDef_10
  rw [tsum_congr e, ENNReal.tsum_add, ← ENNReal.ofReal_tsum_of_nonneg (fun ℓ => mul_nonneg
    (Real.log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (ConvexMeasureNs826.matrix_le_lem_220
        _))) hs.summable, hs.tsum_eq]

variable (P : Nat.Primes)
private theorem witt_subspace_le_of_matrix_lem_40 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} {S' : A.M.Sub κ}
    (h : S.map (matrixMatrixDef_262 ℚ t) ≤ S') : (A.red P S).map (matrixMatrixDef_262 _ t) ≤ A.red P S' :=
  (A.convex_measure_le_of_matrix_lem_34 P t S).1.trans ((A.red P).monotone h)
private theorem witt_subspace_eq_of_matrix_sum_lem_2 {J α : Type} [Fintype J] [Fintype α] [DecidableEq ι] (p : J → Matrix α ι ℤ)
    (i : J → Matrix ι α ℤ) (hs : ∑ j, i j * p j = 1) (U : J → A.M.Sub α)
    (hU : ∀ j, (U j).map (matrixMatrixDef_262 ℚ (i j)) ≤ Finset.univ.inf fun k => (U k).tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (p k))) :
    A.red P (Finset.univ.inf fun j => (U j).tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (p j))) =
      Finset.univ.inf fun j => (A.red P (U j)).tensorLiouvilleDef_10 (matrixMatrixDef_262 _ (p j)) := by
  refine le_antisymm (Finset.le_inf fun j _ => submodule_matrix_iff_lem_4.1 (witt_subspace_le_of_matrix_lem_40 P
      (submodule_matrix_iff_lem_4.2
    (Finset.inf_le (f := fun k => (U k).tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (p k))) (Finset.mem_univ j))))) ?_
  refine core_arithmetic_le_of_matrix_sum_lem _ (fun j => matrixMatrixDef_262 _ (i j)) ?_ fun j => witt_subspace_le_of_matrix_lem_40 P (hU j)
  have e := congrArg (Int.castRingHom (PrimeZmodPrimeStruct P)).mapMatrix hs
  simp only [map_sum, _root_.map_one] at e
  rw [← e]
  exact Finset.sum_congr rfl fun j _ => (core_arithmetic_eq_of_matrix_lem _ (i j) (p j)).symm
theorem witt_subspace_eq_lem_2762 : A.red P (⊤ : A.M.Sub ι) = ⊤ :=
  ConvexMeasureNs826.core_arithmetic_le_lem_3452 le_top <| by
    rw [A.convex_measure_eq_lem_6836, ConvexMeasureNs826.card_eq_lem_38, ConvexMeasureNs826.card_eq_lem_38, A.toConvexMeasureNs210.mass, (A.res P).mass]
theorem matrix_le_lem_152 : A.red P (⊥ : A.M.Sub ι) = ⊥ :=
  (ConvexMeasureNs826.core_arithmetic_le_lem_3452 bot_le <| by rw [A.convex_measure_eq_lem_6836, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]).symm
theorem witt_subspace_eq_lem_1636 (U : ι → A.M.Sub Unit) : A.red P (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) = ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun j => A.red P (U j) := by
  classical
  rw [matrix_linear_eq_lem_4232, matrix_linear_eq_lem_4232,
    witt_subspace_eq_of_matrix_sum_lem_2 P _ (fun j => (matrixDef_76 ℤ fun _ : Unit => j).transpose) (core_arithmetic_eq_of_sum_lem _ ι)]
  intro j
  simpa only [matrixMatrixDef_262, ← Int.coe_castRingHom, Matrix.transpose_map, core_arithmetic_eq_lem_510] using witt_subspace_le_lem_326 U j
theorem matrix_linear_eq_of_prime_lem_100 {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.red P (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S : A.M.Sub (ι × J)) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => A.red P (S j) := by
  classical
  rw [submodule_eq_lem_2, submodule_eq_lem_2,
    witt_subspace_eq_of_matrix_sum_lem_2 P _ (fun j => (matrixDef_76 ℤ fun i : ι => (i, j)).transpose) (core_arithmetic_eq_of_sum_lem_16 _ ι J)]
  intro j
  rw [← submodule_eq_lem_2]
  simpa only [matrixMatrixDef_262, ← Int.coe_castRingHom, Matrix.transpose_map, core_arithmetic_eq_lem_510] using core_arithmetic_le_lem_6246 S j
theorem witt_subspace_le_of_matrix_lem_26 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    A.red P (S ⊓ S'.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t)) ≤ A.red P S ⊓ (A.red P S').tensorLiouvilleDef_10 (matrixMatrixDef_262 _ t) :=
  le_inf ((A.red P).monotone inf_le_left)
    (submodule_matrix_iff_lem_4.1 (witt_subspace_le_of_matrix_lem_40 P (submodule_matrix_iff_lem_4.2 inf_le_right)))
theorem witt_subspace_le_of_matrix_lem_12 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (X : (A.res P).M.Sub ι) (h : A.matrixMatrixPrimeDef P t S ≠ ∞) :
    ConvexMeasureNs2062.convexMeasureDef_34 (A.red P (IsAbsExistsPred156 t S)) (X.map (matrixMatrixDef_262 _ t) : (A.res P).M.Sub κ) +
      ConvexMeasureNs2062.convexMeasureDef_34 (A.red P (card_eq_lem_12 t S)) (X ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 _ t) ⊥) ≤
    ConvexMeasureNs2062.convexMeasureDef_34 (A.red P S) X + 2 * A.matrixMatrixPrimeDef_2 P t S := by
  set c := matrixMatrixDef_262 (PrimeZmodPrimeStruct P) t
  set T := A.red P S
  obtain ⟨hI, hrel⟩ := A.convex_measure_le_of_matrix_lem_34 P t S
  have h_ideal_le_hyp_12 : ConvexMeasureNs2062.convexMeasureDef_34 (A.red P (IsAbsExistsPred156 t S)) (T.map c) ≤ A.matrixMatrixPrimeDef_2 P t S := by
    rw [ConvexMeasureNs826.convex_measure_eq_lem_1834 hI, ← ConvexMeasureNs826.core_arithmetic_le_lem_3296 hI, matrix_ne_lem_22]
    exact ENNReal.toReal_mono h hrel
  have hK : A.red P (card_eq_lem_12 t S) ≤ T ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 c ⊥ := by
    refine le_inf ((A.red P).monotone inf_le_left) (submodule_matrix_iff_lem_4.1 ?_)
    rw [← matrix_le_lem_152 (A := A) P]
    exact witt_subspace_le_of_matrix_lem_40 P (submodule_matrix_iff_lem_4.2 inf_le_right)
  have h_le_hyp_2772 : ConvexMeasureNs2062.convexMeasureDef_34 (A.red P (card_eq_lem_12 t S)) (T ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 c ⊥) ≤ A.matrixMatrixPrimeDef_2 P t S := by
    have := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 ℚ t) S
    have := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 c T
    have := A.convex_measure_eq_lem_6836 P (IsAbsExistsPred156 t S)
    have := A.convex_measure_eq_lem_6836 P (card_eq_lem_12 t S)
    have := A.convex_measure_eq_lem_6836 P S
    rw [ConvexMeasureNs826.convex_measure_eq_lem_1834 hI] at h_ideal_le_hyp_12
    rw [ConvexMeasureNs2062.convex_measure_le_lem_2826, ConvexMeasureNs826.convex_measure_eq_lem_1834 hK]
    simp only [IsAbsExistsPred156, card_eq_lem_12] at *
    linarith
  linarith [ConvexMeasureNs826.core_arithmetic_le_of_matrix_lem_80 c T X,
    ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (A.red P (IsAbsExistsPred156 t S)) (T.map c) (X.map c),
    ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (A.red P (card_eq_lem_12 t S)) (T ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 c ⊥) (X ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 c ⊥)]

end MatrixLinearNs110
end PlacedTensorLiouville

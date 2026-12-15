module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrix2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleActMatrixLinearEqPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace MatrixLinearNs110
open CoreArithmeticNs170.Sub
variable {A : MatrixLinearNs110} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem matrix_linear_ne_lem_76 (e : ι ≃ κ) (y : ι → A.M.W) :
    PlacedTensorLiouville.arithmeticAction A.M.W (matrixDef_274 ℚ e) y = fun k => y (e.symm k) :=
  matrix_linear_eq_of_matrix_lem_370 _ _ (fun k => by simp [matrixDef_274]) (fun k i hi => by
    simp only [matrixDef_274, ite_eq_right_iff, one_ne_zero]; rintro rfl; simp at hi) y
private theorem abs_lt_lem_460 (x : κ → A.M.W) :
    PlacedTensorLiouville.arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixDef_774 ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  funext j; cases j <;> simp [matrix_sum_iff_lem_12, matrixDef_774]
private theorem matrix_linear_eq_lem_9434 (z : ι ⊕ κ → A.M.W) :
    PlacedTensorLiouville.arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixDef_212 ι κ)) z = fun i => z (.inl i) := by
  classical
  funext i; simp [matrix_sum_iff_lem_12, matrixDef_212]
private theorem matrix_linear_iff_lem_1054 {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} :
    x ∈ (combinatoricsGraphDef_24 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  rw [show combinatoricsGraphDef_24 e S = CoreArithmeticNs170.Sub.map (matrixDef_274 ℚ e) S from rfl, CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6]
  refine ⟨fun ⟨y, hy, h⟩ => ?_, fun h => ⟨_, h, ?_⟩⟩ <;> simp only [matrix_linear_ne_lem_76] at * <;> subst_vars
  · simpa using hy
  · simp
private theorem matrix_linear_iff_lem_1040 {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} :
    x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  rw [← abs_lt_lem_460]; rfl
private theorem abs_iff_lem_30 {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} :
    x ∈ (core_arithmetic_eq_lem_20108 S).1 ↔ ∃ z ∈ S.1, (fun i => z (.inl i)) = x := by
  exact CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.trans (by simp only [matrix_linear_eq_lem_9434])

private def matrixMatrixDef_252 [DecidableEq ι] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) ι ℤ := Matrix.fromRows t 1
private def matrixInjMatrixDef [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) (ι ⊕ κ) ℤ :=
  Matrix.fromBlocks t (-1) 1 0

omit [Fintype κ] in
private theorem matrix_inj_eq_lem_14 [DecidableEq ι] (t : Matrix κ ι ℤ) :
    Function.Injective (matrixMatrixDef_252 t).mulVec := by
  intro v w h
  funext i
  simpa [matrixMatrixDef_252, Matrix.fromRows_mulVec] using congrFun h (.inr i)
private theorem inj_prop_of_matrix_lem_20 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) :
    Function.Injective (matrixInjMatrixDef t).mulVec := by
  intro v w h
  have h1 : ∀ i, v (.inl i) = w (.inl i) := fun i => by
    simpa [matrixInjMatrixDef, Matrix.fromBlocks_mulVec] using congrFun h (.inr i)
  have e : v ∘ Sum.inl = w ∘ Sum.inl := funext h1
  funext j
  cases j with
  | inl i => exact h1 i
  | inr k => simpa [matrixInjMatrixDef, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, e] using congrFun h (.inl k)
omit [Fintype ι] in
private theorem matrix_inj_exists_lem_8 [DecidableEq ι] : matrixMatrixDef_262 ℚ (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; simp [Matrix.one_apply]
omit [Fintype κ] in
private theorem core_arithmetic_eq_of_matrix_lem_270 [DecidableEq ι] (t : Matrix κ ι ℤ) (x : ι → A.M.W) :
    PlacedTensorLiouville.arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixMatrixDef_252 t)) x = Sum.elim (PlacedTensorLiouville.arithmeticAction A.M.W (matrixMatrixDef_262 ℚ t) x) x := by
  funext j; cases j <;> simp [matrix_sum_iff_lem_12, matrixMatrixDef_252, Matrix.one_apply]
private theorem core_arithmetic_eq_of_matrix_lem_844 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (x : ι ⊕ κ → A.M.W) :
    PlacedTensorLiouville.arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixInjMatrixDef t)) x =
      Sum.elim (PlacedTensorLiouville.arithmeticAction A.M.W (matrixMatrixDef_262 ℚ t) (fun i => x (.inl i)) - fun k => x (.inr k))
        fun i => x (.inl i) := by
  funext j
  cases j <;> simp [matrix_sum_iff_lem_12, matrixInjMatrixDef, Fintype.sum_sum_type, Matrix.one_apply, sub_eq_add_neg]
private theorem core_arithmetic_eq_of_matrix_lem_780 [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    core_arithmetic_eq_lem_20108 (IsAbsExistsPred156 (matrixMatrixDef_252 t) S) = IsAbsExistsPred156 t S := by
  exact submodule_iff_lem_212 fun x => by simp [core_arithmetic_eq_of_matrix_lem_270, matrix_linear_eq_lem_9434]
private theorem core_arithmetic_eq_of_matrix_lem_308 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (S' : A.M.Sub κ) :
    flat (IsAbsExistsPred156 (matrixInjMatrixDef t) (matrix_linear_prop_lem_1388 S S')) = S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t) S' := by
  refine submodule_iff_lem_212 fun x => ?_
  simp only [abs_lt_lem_460, CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6, core_arithmetic_eq_of_matrix_lem_844, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem,
    CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, e⟩
    obtain ⟨e1, rfl⟩ := Sum.elim_eq_iff.1 e
    exact ⟨h1, by rwa [sub_eq_zero.1 e1]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Sum.elim x (PlacedTensorLiouville.arithmeticAction A.M.W (matrixMatrixDef_262 ℚ t) x), ⟨h1, h2⟩, by simp⟩
private theorem matrix_eq_lem_474 [DecidableEq ι] (S S' : A.M.Sub ι) :
    IsAbsExistsPred156 (Matrix.fromCols 1 1) (matrix_linear_prop_lem_1388 S S') = S ⊔ S' := by
  have h (z : ι ⊕ ι → A.M.W) : PlacedTensorLiouville.arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (Matrix.fromCols 1 1)) z =
      (fun i => z (.inl i)) + fun i => z (.inr i) := by
    funext i; simp [matrix_sum_iff_lem_12, Fintype.sum_sum_type, Matrix.one_apply]
  refine submodule_iff_lem_212 fun x => ?_
  simp only [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, CoreArithmeticNs170.Sub.submodule_matrix_iff_lem, h]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩; exact ⟨_, h1, _, h2, rfl⟩
  · rintro ⟨y, hy, w, hw, rfl⟩; exact ⟨Sum.elim y w, ⟨hy, hw⟩, rfl⟩
private theorem matrix_exists_lem_248 (t : Matrix κ ι ℚ) :
    ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • matrixMatrixDef_262 ℚ t' := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : κ × ι => t p.1 p.2
  choose t' ht' using fun p => RingHom.mem_rangeS.1 (hb p)
  have polynomial_rings_eq_lem_496 : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
  refine ⟨((b : ℤ) : ℚ)⁻¹, fun k i => t' (k, i), isUnit_iff_ne_zero.2 (inv_ne_zero polynomial_rings_eq_lem_496), ?_⟩
  ext k i
  have h := ht' (k, i)
  simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at h
  show t k i = _ * ((t' (k, i) : ℤ) : ℚ)
  rw [h, inv_mul_cancel_left₀ polynomial_rings_eq_lem_496]

structure CoreArithmeticNs3788 (Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop) : Prop where
  top : Q Unit ⊤
  sum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {S' : A.M.Sub κ}, Q ι S → Q κ S' →
    Q (ι ⊕ κ) (matrix_linear_prop_lem_1388 S S')
  perm : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) {S : A.M.Sub ι}, Q ι S → Q κ (combinatoricsGraphDef_24 e S)
  IsAbsExistsPred156 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : A.M.Sub ι},
    Function.Injective g.mulVec → Q ι S → Q κ (IsAbsExistsPred156 g S)
  flat : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q κ (flat S)
  core_arithmetic_eq_lem_20108 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q ι (core_arithmetic_eq_lem_20108 S)

namespace CoreArithmeticNs3788
variable {Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop} (hQ : CoreArithmeticNs3788 Q)
include hQ

theorem core_arithmetic_eq_lem_292 [IsEmpty κ] (S : A.M.Sub κ) : Q κ S := by
  convert hQ.flat (hQ.perm (Equiv.sumEmpty Unit κ).symm hQ.top)
  exact CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 _ _
theorem core_arithmetic_eq_lem_156 (ι : Type) [Fintype ι] : Q ι ⊥ := by
  convert hQ.IsAbsExistsPred156 (0 : Matrix ι Empty ℤ) (fun _ _ _ => Subsingleton.elim _ _) (hQ.core_arithmetic_eq_lem_292 ⊥)
  exact (CoreArithmeticNs170.Sub.matrix_eq_lem_58 _).symm
theorem core_arithmetic_eq_lem_6588 (e : ι ≃ κ) (h : Q ι ⊤) : Q κ ⊤ := by
  convert hQ.perm e h
  exact submodule_iff_lem_212 fun x => iff_of_true (CoreArithmeticNs170.Sub.submodule_iff_lem_4 x) (matrix_linear_iff_lem_1054.2 (CoreArithmeticNs170.Sub.submodule_iff_lem_4 _))
theorem core_arithmetic_eq_of_zmod_lem (ι : Type) [Fintype ι] : Q ι ⊤ := by
  refine hQ.core_arithmetic_eq_lem_6588 (Fintype.equivFin ι).symm ?_
  generalize Fintype.card ι = n
  induction n with
  | zero => exact hQ.core_arithmetic_eq_lem_292 ⊤
  | succ n ih =>
    refine hQ.core_arithmetic_eq_lem_6588 finSumFinEquiv ?_
    simpa [MatrixLinearNs110.matrix_linear_prop_lem_1388] using hQ.sum ih (hQ.core_arithmetic_eq_lem_6588 (Equiv.ofUnique Unit (Fin 1)) hQ.top)
theorem matrix_eq_lem_552 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : Q ι S) : Q κ (MatrixLinearNs110.IsAbsExistsPred156 t S) := by
  classical
  rw [← core_arithmetic_eq_of_matrix_lem_780]
  exact hQ.core_arithmetic_eq_lem_20108 (hQ.IsAbsExistsPred156 _ (matrix_inj_eq_lem_14 t) h)
theorem core_arithmetic_prop_of_matrix_lem_134 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Q ι S)
    (h' : Q κ S') :
    Q ι (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t) S') := by
  classical
  rw [← core_arithmetic_eq_of_matrix_lem_308]
  exact hQ.flat (hQ.IsAbsExistsPred156 _ (inj_prop_of_matrix_lem_20 t) (hQ.sum h h'))
theorem core_arithmetic_prop_lem_34 {𝒰 : Set (A.M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Q Unit U) {S : A.M.Sub ι}
    (h : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι S) :
    Q ι S := by
  classical
  induction h with
  | gen hU => exact h𝒰 _ hU
  | bot ι => exact hQ.core_arithmetic_eq_lem_156 ι
  | inf _ _ a b => simpa [matrix_inj_exists_lem_8] using hQ.core_arithmetic_prop_of_matrix_lem_134 1 a b
  | sup _ _ a b => rw [← matrix_eq_lem_474]; exact hQ.matrix_eq_lem_552 _ (hQ.sum a b)
  | map t _ a =>
    obtain ⟨c, t', hc, rfl⟩ := matrix_exists_lem_248 t
    rw [CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_842 hc]; exact hQ.matrix_eq_lem_552 t' a
  | comap t _ b =>
    obtain ⟨c, t', hc, rfl⟩ := matrix_exists_lem_248 t
    simpa [CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1384 hc] using hQ.core_arithmetic_prop_of_matrix_lem_134 t' (hQ.core_arithmetic_eq_of_zmod_lem _) b
end CoreArithmeticNs3788

end MatrixLinearNs110
end PlacedTensorLiouville

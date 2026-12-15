module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrix2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleActMatrixLinearEq

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace MatrixLinearNs110
open CoreArithmeticNs170.Sub
variable {A : MatrixLinearNs110} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem matrix_linear_iff_lem_1054 {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} :
    x ∈ (combinatoricsGraphDef_24 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, PlacedTensorLiouville.arithmeticAction A.M.W (matrixDef_274 ℚ e) z = fun k => z (e.symm k) :=
    matrix_linear_eq_of_matrix_lem_370 e.symm _ (by simp [matrixDef_274]) fun k i hi => by simpa [matrixDef_274, ← Equiv.eq_symm_apply] using hi
  refine ⟨fun ⟨z, hz, e'⟩ => ?_, fun h => ⟨_, h, ?_⟩⟩
  · rw [← e', key]; simpa using hz
  · rw [key]; simp

private theorem matrix_linear_iff_lem_1040 {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} :
    x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  have key : PlacedTensorLiouville.arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixDef_774 ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
    classical
    ext (j | j) <;> simp [matrix_sum_iff_lem_12, matrixDef_774, Sum.inr.injEq]
  rw [matrix_linear_iff_of_matrix_lem, key]

private theorem abs_iff_lem_30 {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} :
    x ∈ (core_arithmetic_eq_lem_20108 S).1 ↔ ∃ z ∈ S.1, (fun i => z (.inl i)) = x := by
  have key : ∀ z : ι ⊕ κ → A.M.W, PlacedTensorLiouville.arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixDef_212 ι κ)) z = fun i => z (.inl i) :=
    matrix_linear_eq_of_matrix_lem_370 Sum.inl _ (by simp [matrixDef_212]) (by simp +contextual [matrixDef_212])
  simp only [polynomial_rings_iff_lem_6, key]

private def matrixMatrixDef_252 [DecidableEq ι] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) ι ℤ := Matrix.fromRows t 1
private def matrixInjMatrixDef [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) (ι ⊕ κ) ℤ :=
  Matrix.fromBlocks t (-1) 1 0

omit [Fintype κ] in
private theorem matrix_inj_eq_lem_14 [DecidableEq ι] (t : Matrix κ ι ℤ) : Function.Injective (matrixMatrixDef_252 t).mulVec := by
  intro x y h
  funext i
  simpa [matrixMatrixDef_252, Matrix.fromRows_mulVec] using congrFun h (.inr i)

private theorem inj_prop_of_matrix_lem_20 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) :
    Function.Injective (matrixInjMatrixDef t).mulVec := by
  intro x y h
  have h₁ : x ∘ Sum.inl = y ∘ Sum.inl := funext fun i => by
    simpa [matrixInjMatrixDef, Matrix.fromBlocks_mulVec] using congrFun h (.inr i)
  have h₂ : x ∘ Sum.inr = y ∘ Sum.inr := funext fun k => by
    simpa [matrixInjMatrixDef, Matrix.fromBlocks_mulVec, h₁, Matrix.neg_mulVec] using congrFun h (.inl k)
  rw [← Sum.elim_comp_inl_inr x, h₁, h₂, Sum.elim_comp_inl_inr]

omit [Fintype ι] in
private theorem matrix_inj_exists_lem_8 [DecidableEq ι] : matrixMatrixDef_262 ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

omit [Fintype κ] in
private theorem core_arithmetic_eq_of_matrix_lem_270 [DecidableEq ι] (t : Matrix κ ι ℤ) (x : ι → A.M.W) :
    PlacedTensorLiouville.arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixMatrixDef_252 t)) x = Sum.elim (PlacedTensorLiouville.arithmeticAction A.M.W (matrixMatrixDef_262 ℚ t) x) x := by
  rw [matrixMatrixDef_252, matrixMatrixDef_262, Matrix.fromRows_map, matrix_eq_lem_2080, ← matrixMatrixDef_262, ← matrixMatrixDef_262, matrix_inj_exists_lem_8, core_arithmetic_eq_lem_248]

private theorem core_arithmetic_eq_of_matrix_lem_844 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (x : ι ⊕ κ → A.M.W) :
    PlacedTensorLiouville.arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixInjMatrixDef t)) x =
      Sum.elim (PlacedTensorLiouville.arithmeticAction A.M.W (matrixMatrixDef_262 ℚ t) (fun i => x (.inl i)) - fun k => x (.inr k)) fun i => x (.inl i) := by
  have e : matrixMatrixDef_262 ℚ (matrixInjMatrixDef t) = Matrix.fromBlocks (matrixMatrixDef_262 ℚ t) (-1) 1 0 := by
    ext (k | i) (i' | k') <;> simp [matrixInjMatrixDef, Matrix.one_apply]
  rw [e, matrix_eq_lem_1444, polynomial_rings_eq_lem_5172, core_arithmetic_eq_lem_248, core_arithmetic_eq_lem_248, matrix_eq_zero_lem_84, add_zero, sub_eq_add_neg]

private theorem core_arithmetic_eq_of_matrix_lem_780 [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    core_arithmetic_eq_lem_20108 (IsAbsExistsPred156 (matrixMatrixDef_252 t) S) = IsAbsExistsPred156 t S := by
  refine submodule_iff_lem_212 fun y => ?_
  rw [abs_iff_lem_30]
  exact ⟨fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, by rw [← e', ← e, core_arithmetic_eq_of_matrix_lem_270]; rfl⟩,
    fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, by rw [core_arithmetic_eq_of_matrix_lem_270, e]; rfl⟩⟩

private theorem core_arithmetic_eq_of_matrix_lem_308 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    flat (IsAbsExistsPred156 (matrixInjMatrixDef t) (matrix_linear_prop_lem_1388 S S')) = S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t) S' := by
  refine submodule_iff_lem_212 fun x => ?_
  rw [matrix_linear_iff_lem_1040, matrix_linear_iff_lem_16, matrix_linear_iff_of_matrix_lem, polynomial_rings_iff_lem_6]
  constructor
  · rintro ⟨z, ⟨hz, hz'⟩, e⟩
    rw [core_arithmetic_eq_of_matrix_lem_844] at e
    have e₁ : (fun i => z (.inl i)) = x := funext fun i => congrFun e (.inr i)
    have e₂ : PlacedTensorLiouville.arithmeticAction A.M.W (matrixMatrixDef_262 ℚ t) (fun i => z (.inl i)) = fun k => z (.inr k) :=
      sub_eq_zero.1 (funext fun k => congrFun e (.inl k))
    rw [← e₁, e₂]
    exact ⟨hz, hz'⟩
  · rintro ⟨hx, hx'⟩
    refine ⟨Sum.elim x (PlacedTensorLiouville.arithmeticAction A.M.W (matrixMatrixDef_262 ℚ t) x), ⟨hx, hx'⟩, ?_⟩
    rw [core_arithmetic_eq_of_matrix_lem_844]
    simp

private theorem matrix_eq_lem_474 [DecidableEq ι] (S S' : A.M.Sub ι) :
    IsAbsExistsPred156 (Matrix.fromCols 1 1) (matrix_linear_prop_lem_1388 S S') = S ⊔ S' := by
  have key : ∀ z : ι ⊕ ι → A.M.W, PlacedTensorLiouville.arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1)) z =
      (fun i => z (.inl i)) + fun i => z (.inr i) := fun z => by
    rw [matrixMatrixDef_262, Matrix.fromCols_map, matrix_eq_lem_122, ← matrixMatrixDef_262, matrix_inj_exists_lem_8, core_arithmetic_eq_lem_248, core_arithmetic_eq_lem_248]
  refine submodule_iff_lem_212 fun x => ?_
  rw [submodule_matrix_iff_lem, polynomial_rings_iff_lem_6]
  exact ⟨fun ⟨z, hz, e⟩ => ⟨_, hz.1, _, hz.2, by rw [← e, key]; rfl⟩,
    fun ⟨y, hy, y', hy', e⟩ => ⟨Sum.elim y y', ⟨hy, hy'⟩, by rw [key, ← e]; rfl⟩⟩

private theorem matrix_exists_lem_248 (t : Matrix κ ι ℚ) : ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • matrixMatrixDef_262 ℚ t' :=
  ⟨(t.den : ℚ)⁻¹, t.num, (inv_ne_zero (Nat.cast_ne_zero.2 t.den_ne_zero)).isUnit, t.inv_denom_smul_num.symm⟩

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
  have := hQ.flat (hQ.perm (Equiv.sumEmpty Unit κ).symm hQ.top)
  rwa [matrix_linear_eq_lem_11300 (MatrixLinearNs110.flat _) S] at this

theorem core_arithmetic_eq_lem_156 (ι : Type) [Fintype ι] : Q ι ⊥ := by
  have := hQ.IsAbsExistsPred156 (0 : Matrix ι Empty ℤ) (Function.injective_of_subsingleton _) (hQ.core_arithmetic_eq_lem_292 ⊥)
  rwa [MatrixLinearNs110.IsAbsExistsPred156, CoreArithmeticNs170.Sub.matrix_eq_lem_58] at this

theorem core_arithmetic_eq_lem_6588 (e : ι ≃ κ) (h : Q ι ⊤) : Q κ ⊤ := by
  have e' : MatrixLinearNs110.combinatoricsGraphDef_24 e (⊤ : A.M.Sub ι) = ⊤ := submodule_iff_lem_212 fun x => iff_of_true (matrix_linear_iff_lem_1054.2 (submodule_iff_lem_4 _)) (submodule_iff_lem_4 x)
  exact e' ▸ hQ.perm e h

theorem core_arithmetic_eq_of_zmod_lem (ι : Type) [Fintype ι] : Q ι ⊤ := by
  refine Fintype.induction_empty_option (P := fun ι _ => Q ι ⊤)
    (fun α β _ e h => @core_arithmetic_eq_lem_6588 _ _ _ (Fintype.ofEquiv β e.symm) _ _ hQ e h) (hQ.core_arithmetic_eq_lem_292 ⊤)
    (fun α _ h => ?_) ι
  have := hQ.sum h hQ.top
  rw [matrix_linear_prop_lem_1388, matrix_linear_eq_lem_12710] at this
  exact hQ.core_arithmetic_eq_lem_6588 (Equiv.optionEquivSumPUnit α).symm this

theorem matrix_eq_lem_552 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : Q ι S) : Q κ (MatrixLinearNs110.IsAbsExistsPred156 t S) := by
  classical
  exact core_arithmetic_eq_of_matrix_lem_780 t S ▸ hQ.core_arithmetic_eq_lem_20108 (hQ.IsAbsExistsPred156 _ (matrix_inj_eq_lem_14 t) h)

theorem core_arithmetic_prop_of_matrix_lem_134 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Q ι S) (h' : Q κ S') :
    Q ι (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t) S') := by
  classical
  exact core_arithmetic_eq_of_matrix_lem_308 t S S' ▸ hQ.flat (hQ.IsAbsExistsPred156 _ (inj_prop_of_matrix_lem_20 t) (hQ.sum h h'))

theorem core_arithmetic_prop_lem_34 {𝒰 : Set (A.M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Q Unit U) {S : A.M.Sub ι} (h : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι S) :
    Q ι S := by
  classical
  induction h with
  | gen h => exact h𝒰 _ h
  | bot ι => exact hQ.core_arithmetic_eq_lem_156 ι
  | inf _ _ h h' =>
    have := hQ.core_arithmetic_prop_of_matrix_lem_134 1 h h'
    rwa [matrix_inj_exists_lem_8, matrix_eq_lem_2506] at this
  | sup _ _ h h' =>
    rw [← matrix_eq_lem_474]
    exact hQ.matrix_eq_lem_552 _ (hQ.sum h h')
  | map t _ h =>
    obtain ⟨c, t', hc, rfl⟩ := matrix_exists_lem_248 t
    rw [matrix_linear_eq_of_matrix_lem_842 hc]
    exact hQ.matrix_eq_lem_552 t' h
  | comap t _ h =>
    obtain ⟨c, t', hc, rfl⟩ := matrix_exists_lem_248 t
    have := hQ.core_arithmetic_prop_of_matrix_lem_134 t' (hQ.core_arithmetic_eq_of_zmod_lem _) h
    rwa [top_inf_eq, ← matrix_linear_eq_of_matrix_lem_1384 hc] at this
end CoreArithmeticNs3788

end MatrixLinearNs110
end PlacedTensorLiouville

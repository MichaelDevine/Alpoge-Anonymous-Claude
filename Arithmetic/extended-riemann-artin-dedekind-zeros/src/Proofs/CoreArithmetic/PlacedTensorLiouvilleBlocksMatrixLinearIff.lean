module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1988
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2026
namespace MatrixLinearNs254
open CoreArithmeticNs170.Sub ConvexMeasureNs826
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_linear_iff_lem_2 {J : Type} [Fintype J] {A : J → M.Sub ι} {x} : x ∈ (⨅ j, A j).1 ↔ ∀ j, x ∈ (A j).1 := by
  rw [← Finset.inf_univ_eq_iInf, core_arithmetic_iff_lem_1006]; simp

theorem matrix_linear_eq_of_matrix_lem_12 {J : Type} (t : Matrix κ ι K) (A : J → M.Sub ι) :
    CoreArithmeticNs170.Sub.map t (⨆ j, A j : M.Sub ι) = (⨆ j, (A j).map t : M.Sub κ) := ConvexMeasureNs826.matrix_linear_eq_of_matrix_lem_12 t A

theorem matrix_linear_eq_lem_3872 {A B : M.Sub ι} (h : A ≤ B) (h' : matrixLinearDef_900 B ≤ matrixLinearDef_900 A) : A = B := core_arithmetic_le_lem_3452 h h'

theorem matrix_sum_le_lem (s t : Matrix κ ι K) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact submodule_matrix_iff_lem.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, (matrix_eq_zero_lem_80 s t x).symm⟩

theorem sum_le_of_matrix_lem {J : Type} (s : Finset J) (t : J → Matrix κ ι K) {A : M.Sub ι} {B : M.Sub κ}
    (h : ∀ j ∈ s, A.map (t j) ≤ B) : A.map (∑ j ∈ s, t j) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (matrix_sum_le_lem _ _ A).trans (sup_le (h j (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem core_arithmetic_prop_of_matrix_lem_88 {t : Matrix κ ι K} (ht : tensorLiouvilleDef_10 t (⊥ : M.Sub κ) = ⊥) (A : M.Sub ι) :
    matrixLinearDef_900 (M := M) (A.map t) = matrixLinearDef_900 A := by
  rw [eq_comm, convex_measure_eq_of_matrix_lem_64 t A, ht, inf_bot_eq, convex_measure_eq_zero_lem_754, add_zero]

theorem matrix_det_ne_zero_lem_46 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) : tensorLiouvilleDef_10 t (⊥ : M.Sub ι) = ⊥ :=
  core_arithmetic_eq_of_matrix_lem_10 (Matrix.nonsing_inv_mul t (isUnit_iff_ne_zero.2 ht))

theorem matrix_linear_eq_of_matrix_det_lem_36 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.map t).tensorLiouvilleDef_10 t = A := by
  rw [ideal_eq_of_mvpoly_poly_lem, matrix_det_ne_zero_lem_46 ht, sup_bot_eq]

theorem matrix_linear_eq_of_matrix_det_lem_8 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    A.tensorLiouvilleDef_10 t = A.map t⁻¹ :=
  (matrix_linear_eq_of_matrix_lem_1352 (Matrix.nonsing_inv_mul t (isUnit_iff_ne_zero.2 ht))
    (Matrix.mul_nonsing_inv t (isUnit_iff_ne_zero.2 ht)) A).symm

theorem matrix_linear_eq_of_matrix_det_lem_78 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.tensorLiouvilleDef_10 t).map t = A := by
  rw [matrix_linear_eq_lem_28, core_arithmetic_eq_of_matrix_lem_8 (Matrix.mul_nonsing_inv t (isUnit_iff_ne_zero.2 ht)), top_inf_eq]

theorem matrix_linear_eq_of_matrix_lem_210 {μ : Type} [Fintype μ] {J : Matrix μ κ K} {t : Matrix κ ι K}
    (ht : tensorLiouvilleDef_10 t (⊥ : M.Sub κ) = ⊥) (matrix_eq_zero_lem_168 : tensorLiouvilleDef_10 J (⊥ : M.Sub μ) = (⊤ : M.Sub ι).map t) (B : M.Sub κ) :
    matrixLinearDef_900 B = matrixLinearDef_900 (M := M) (B.map J) + matrixLinearDef_900 (M := M) (B.tensorLiouvilleDef_10 t) := by
  rw [convex_measure_eq_of_matrix_lem_64 J B, matrix_eq_zero_lem_168, inf_comm, ← matrix_linear_eq_lem_28, core_arithmetic_prop_of_matrix_lem_88 ht]

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] (f : ∀ j, τ j → ι)

def IsMatrixLinearIffPred68 (A : ∀ j, M.Sub (τ j)) : M.Sub ι := ⨅ j, (A j).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 K (f j))

theorem matrix_linear_iff_lem_550 {A : ∀ j, M.Sub (τ j)} {x} : x ∈ (IsMatrixLinearIffPred68 f A).1 ↔ ∀ j, x ∘ f j ∈ (A j).1 :=
  matrix_linear_iff_lem_2.trans (forall_congr' fun _ => matrix_linear_iff_lem_450)

theorem matrix_linear_eq_lem_4768 (A B : ∀ j, M.Sub (τ j)) :
    IsMatrixLinearIffPred68 f A ⊓ IsMatrixLinearIffPred68 f B = IsMatrixLinearIffPred68 f fun j => A j ⊓ B j :=
  submodule_iff_lem_212 fun x => by simp only [matrix_linear_iff_lem_16, matrix_linear_iff_lem_550, forall_and]

theorem matrix_linear_le_of_matrix_lem_20 {t : Matrix ι κ K} {B : M.Sub κ} {A : ∀ j, M.Sub (τ j)}
    (h : ∀ j, B.map (t.submatrix (f j) id) ≤ A j) : B.map t ≤ IsMatrixLinearIffPred68 f A := by
  rintro _ ⟨x, hx, rfl⟩
  refine (matrix_linear_iff_lem_550 _).2 fun j => ?_
  convert h j ⟨x, hx, rfl⟩ using 1
  funext k; simp [matrix_sum_iff_lem_12]

variable {f} (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2)
include hf

omit [Fintype κ] in
theorem sum_eq_of_matrix_lem_80 (t : Matrix κ ι K) (x : ι → M.W) :
    arithmeticAction M.W t x = ∑ j, arithmeticAction M.W (t.submatrix id (f j)) (x ∘ f j) := by
  funext k; simp only [matrix_sum_iff_lem_12, Finset.sum_apply, Matrix.submatrix_apply, id, Function.comp_apply]
  rw [← (Equiv.ofBijective _ hf).sum_comp, Fintype.sum_sigma]
  rfl

theorem matrix_linear_le_of_matrix_lem_68 {t : Matrix κ ι K} {A : ∀ j, M.Sub (τ j)} {B : M.Sub κ}
    (h : ∀ j, (A j).map (t.submatrix id (f j)) ≤ B) : (IsMatrixLinearIffPred68 f A).map t ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [sum_eq_of_matrix_lem_80 hf]
  exact B.1.sum_mem fun j _ => h j ⟨x ∘ f j, (matrix_linear_iff_lem_550 _).1 hx j, rfl⟩

open Classical in
private theorem matrix_linear_mem_lem_1848 (A : ∀ j, M.Sub (τ j)) (s : Finset J) {j : J} (hj : j ∉ s) :
    matrixLinearDef_900 (IsMatrixLinearIffPred68 f fun i => if i ∈ insert j s then A i else ⊥) =
      matrixLinearDef_900 (A j) + matrixLinearDef_900 (IsMatrixLinearIffPred68 f fun i => if i ∈ s then A i else ⊥) := by
  have inj : ∀ {a b : J} {k : τ a} {l : τ b}, f a k = f b l → a = b ∧ HEq k l := fun e =>
    Sigma.mk.inj_iff.1 (hf.1 e)
  have statement_type_bridge : ∀ i, i ≠ j → (if i ∈ insert j s then A i else ⊥) = (if i ∈ s then A i else ⊥) :=
    fun i hij => by simp [Finset.mem_insert, hij]
  have core_arithmetic_eq_of_has_deriv_lem : (IsMatrixLinearIffPred68 f fun i => if i ∈ insert j s then A i else ⊥).map (IsCoreArithmeticExistsPred526 K (f j)) = A j := by
    refine le_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [matrix_linear_eq_lem_7196]; simpa using (matrix_linear_iff_lem_550 _).1 hx j
    let x : ι → M.W := fun i => if h : ∃ k, f j k = i then y h.choose else 0
    have xj : x ∘ f j = y := funext fun k => by
      have h : ∃ k', f j k' = f j k := ⟨k, rfl⟩
      simpa [x, h] using congrArg y (eq_of_heq (inj h.choose_spec).2)
    have x0 : ∀ i, i ≠ j → x ∘ f i = 0 := fun i hij => funext fun k => by
      simp only [x, Function.comp_apply, Pi.zero_apply, dite_eq_right_iff]
      exact fun ⟨_, e⟩ => absurd (inj e).1.symm hij
    refine matrix_linear_iff_lem_948.2 ⟨x, (matrix_linear_iff_lem_550 _).2 fun i => ?_, xj⟩
    rcases eq_or_ne i j with rfl | hij
    · simpa [xj] using hy
    · simp [x0 i hij]
  have det_exists_lem_30 : (IsMatrixLinearIffPred68 f fun i => if i ∈ insert j s then A i else ⊥) ⊓ tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 K (f j)) ⊥ =
      IsMatrixLinearIffPred68 f fun i => if i ∈ s then A i else ⊥ := by
    refine submodule_iff_lem_212 fun x => ?_
    simp only [matrix_linear_iff_lem_16, matrix_linear_iff_lem_550, matrix_linear_iff_lem_450, submodule_iff_lem_2]
    refine ⟨fun ⟨h, h0⟩ i => ?_, fun h => ⟨fun i => ?_, by simpa [hj] using h j⟩⟩ <;>
      rcases eq_or_ne i j with rfl | hij
    · simp [hj, h0]
    · exact statement_type_bridge i hij ▸ h i
    · simp [show x ∘ f i = 0 by simpa [hj] using h i]
    · exact (statement_type_bridge i hij).symm ▸ h i
  rw [convex_measure_eq_of_matrix_lem_64 (IsCoreArithmeticExistsPred526 K (f j)), core_arithmetic_eq_of_has_deriv_lem, det_exists_lem_30]

theorem sum_mem_lem_1420 (A : ∀ j, M.Sub (τ j)) : matrixLinearDef_900 (IsMatrixLinearIffPred68 f A) = ∑ j, matrixLinearDef_900 (A j) := by
  classical
  have key : ∀ s : Finset J, matrixLinearDef_900 (IsMatrixLinearIffPred68 f fun i => if i ∈ s then A i else ⊥) = ∑ j ∈ s, matrixLinearDef_900 (A j) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      have h0 : (IsMatrixLinearIffPred68 f fun i => if i ∈ (∅ : Finset J) then A i else ⊥) = ⊥ :=
        bot_unique fun x hx => submodule_iff_lem_2.2 <| funext fun i => by
          obtain ⟨⟨a, k⟩, rfl⟩ := hf.2 i
          simpa using congrFun ((matrix_linear_iff_lem_550 _).1 hx a) k
      rw [h0, convex_measure_eq_zero_lem_754, Finset.sum_empty]
    | insert j s hj ih => rw [matrix_linear_mem_lem_1848 hf A s hj, ih, Finset.sum_insert hj]
  simpa using key Finset.univ
end Blocks

section Hom
variable {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
  (hφ : ∀ A : M.Sub Unit, matrixLinearDef_900 (M := N) (φ.app Unit A) = matrixLinearDef_900 A)
include hφ

theorem convex_measure_eq_lem_4046 (A : M.Sub ι) : matrixLinearDef_900 (M := N) (φ.app ι A) = matrixLinearDef_900 A := by
  classical
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : Finset ι → M.Sub ι,
      ∀ s, Z s = (Finset.univ \ s).inf fun k => tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 K fun _ : Unit => k) ⊥ := ⟨_, fun _ => rfl⟩
  have key : ∀ s, matrixLinearDef_900 (M := N) (φ.app ι (A ⊓ Z s)) = matrixLinearDef_900 (A ⊓ Z s) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      have h0 : Z ∅ = ⊥ := by
        rw [IsConvexMeasureExistsPred82, Finset.sdiff_empty]
        exact bot_unique fun x hx => submodule_iff_lem_2.2 <| funext fun k =>
          congrFun (submodule_iff_lem_2.1 (matrix_linear_iff_lem_450.1 (core_arithmetic_iff_lem_1006.1 hx k (Finset.mem_univ k)))) ()
      rw [h0, inf_bot_eq, φ.matrix_linear_eq_lem_9968, convex_measure_eq_zero_lem_754, convex_measure_eq_zero_lem_754]
    | insert i s hi ih =>
      have hs : Finset.univ \ s = insert i (Finset.univ \ insert i s) := by
        ext k; by_cases hk : k = i <;> simp [hk, hi]
      have hY : A ⊓ Z (insert i s) ⊓ tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 K fun _ : Unit => i) ⊥ = A ⊓ Z s := by
        rw [IsConvexMeasureExistsPred82 s, hs, Finset.inf_insert, ← IsConvexMeasureExistsPred82, inf_comm (tensorLiouvilleDef_10 _ _) (Z _), inf_assoc]
      calc matrixLinearDef_900 (M := N) (φ.app ι (A ⊓ Z (insert i s)))
          = matrixLinearDef_900 (M := N) (φ.app Unit ((A ⊓ Z (insert i s)).map (IsCoreArithmeticExistsPred526 K fun _ : Unit => i))) +
              matrixLinearDef_900 (M := N) (φ.app ι (A ⊓ Z (insert i s) ⊓ tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 K fun _ : Unit => i) ⊥)) := by
            rw [φ.core_arithmetic_eq_lem_4674, φ.matrix_linear_eq_lem_1646 (A ⊓ Z (insert i s)), φ.matrix_fld_26, φ.matrix_linear_eq_lem_9968]; exact convex_measure_eq_of_matrix_lem_64 _ _
        _ = matrixLinearDef_900 (A ⊓ Z (insert i s)) := by rw [hφ, hY, ih, ← hY, ← convex_measure_eq_of_matrix_lem_64]
  simpa [IsConvexMeasureExistsPred82] using key Finset.univ

theorem matrix_linear_eq_lem_13568 {J : Type} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j : M.Sub ι) = (⨆ j, φ.app ι (A j) : N.Sub ι) :=
  ConvexMeasureNs826.ConvexMeasureNs748.matrix_linear_eq_lem_13568 (fun _ _ B => convex_measure_eq_lem_4046 φ hφ B) A
end Hom

end MatrixLinearNs254
end ConvexMeasureNs2026
end PlacedTensorLiouville

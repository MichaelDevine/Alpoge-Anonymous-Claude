module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1988
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrix76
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
  rw [← Finset.inf_univ_eq_iInf]
  exact core_arithmetic_iff_lem_1006.trans (by simp)

theorem matrix_linear_eq_of_matrix_lem_12 {J : Type} (t : Matrix κ ι K) (A : J → M.Sub ι) :
    CoreArithmeticNs170.Sub.map t (⨆ j, A j : M.Sub ι) = (⨆ j, (A j).map t : M.Sub κ) :=
  GaloisConnection.l_iSup (α := M.Sub ι) (β := M.Sub κ) (submodule_matrix_iff_lem_2 t)

theorem matrix_linear_eq_lem_3872 {A B : M.Sub ι} (h : A ≤ B) (h' : matrixLinearDef_900 B ≤ matrixLinearDef_900 A) : A = B :=
  ConvexMeasureNs2062.convex_measure_le_lem_460 (L := M.Sub ι) h h'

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
    exact (matrix_sum_le_lem _ _ A).trans (sup_le (h j (Finset.mem_insert_self j s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem core_arithmetic_prop_of_matrix_lem_88 {t : Matrix κ ι K} (ht : tensorLiouvilleDef_10 t (⊥ : M.Sub κ) = ⊥) (A : M.Sub ι) :
    matrixLinearDef_900 (M := M) (A.map t) = matrixLinearDef_900 A := by
  rw [convex_measure_eq_of_matrix_lem_64 t A, ht, inf_bot_eq, convex_measure_eq_zero_lem_754, add_zero]

theorem matrix_det_ne_zero_lem_46 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) : tensorLiouvilleDef_10 t (⊥ : M.Sub ι) = ⊥ :=
  core_arithmetic_eq_of_matrix_lem_10 (Matrix.nonsing_inv_mul t ht.isUnit)

theorem matrix_linear_eq_of_matrix_det_lem_36 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.map t).tensorLiouvilleDef_10 t = A := by
  rw [ideal_eq_of_mvpoly_poly_lem, matrix_det_ne_zero_lem_46 ht, sup_bot_eq]

theorem matrix_linear_eq_of_matrix_det_lem_8 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    A.tensorLiouvilleDef_10 t = A.map t⁻¹ :=
  (matrix_linear_eq_of_matrix_lem_1352 (Matrix.nonsing_inv_mul t ht.isUnit) (Matrix.mul_nonsing_inv t ht.isUnit) A).symm

theorem matrix_linear_eq_of_matrix_det_lem_78 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.tensorLiouvilleDef_10 t).map t = A := by
  rw [matrix_linear_eq_of_matrix_det_lem_8 ht, matrix_eq_lem_46, Matrix.mul_nonsing_inv t ht.isUnit, CoreArithmeticNs170.Sub.matrix_eq_lem]

theorem matrix_linear_eq_of_matrix_lem_210 {μ : Type} [Fintype μ] {J : Matrix μ κ K} {t : Matrix κ ι K}
    (ht : tensorLiouvilleDef_10 t (⊥ : M.Sub κ) = ⊥) (matrix_eq_zero_lem_168 : tensorLiouvilleDef_10 J (⊥ : M.Sub μ) = (⊤ : M.Sub ι).map t) (B : M.Sub κ) :
    matrixLinearDef_900 B = matrixLinearDef_900 (M := M) (B.map J) + matrixLinearDef_900 (M := M) (B.tensorLiouvilleDef_10 t) := by
  rw [convex_measure_eq_of_matrix_lem_64 J B, matrix_eq_zero_lem_168, inf_comm, ← matrix_linear_eq_lem_28, core_arithmetic_prop_of_matrix_lem_88 ht]

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] (f : ∀ j, τ j → ι)

def IsMatrixLinearIffPred68 (A : ∀ j, M.Sub (τ j)) : M.Sub ι := ⨅ j, (A j).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 K (f j))

theorem matrix_linear_iff_lem_550 {A : ∀ j, M.Sub (τ j)} {x} : x ∈ (IsMatrixLinearIffPred68 f A).1 ↔ ∀ j, x ∘ f j ∈ (A j).1 := by
  simp only [IsMatrixLinearIffPred68, matrix_linear_iff_lem_2, matrix_linear_iff_lem_450]

theorem matrix_linear_eq_lem_4768 (A B : ∀ j, M.Sub (τ j)) :
    IsMatrixLinearIffPred68 f A ⊓ IsMatrixLinearIffPred68 f B = IsMatrixLinearIffPred68 f fun j => A j ⊓ B j :=
  submodule_iff_lem_212 fun x => by simp only [matrix_linear_iff_lem_16, matrix_linear_iff_lem_550, forall_and]

theorem matrix_linear_le_of_matrix_lem_20 {t : Matrix ι κ K} {B : M.Sub κ} {A : ∀ j, M.Sub (τ j)}
    (h : ∀ j, B.map (t.submatrix (f j) id) ≤ A j) : B.map t ≤ IsMatrixLinearIffPred68 f A := by
  rintro _ ⟨x, hx, rfl⟩
  exact (matrix_linear_iff_lem_550 f).2 fun j => h j ⟨x, hx, rfl⟩

variable {f} (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2)
include hf

omit [Fintype κ] in
theorem sum_eq_of_matrix_lem_80 (t : Matrix κ ι K) (x : ι → M.W) :
    arithmeticAction M.W t x = ∑ j, arithmeticAction M.W (t.submatrix id (f j)) (x ∘ f j) := by
  funext k
  rw [Finset.sum_apply, matrix_sum_iff_lem_12, ← hf.sum_comp, Fintype.sum_sigma]
  rfl

theorem matrix_linear_le_of_matrix_lem_68 {t : Matrix κ ι K} {A : ∀ j, M.Sub (τ j)} {B : M.Sub κ}
    (h : ∀ j, (A j).map (t.submatrix id (f j)) ≤ B) : (IsMatrixLinearIffPred68 f A).map t ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [sum_eq_of_matrix_lem_80 hf]
  exact B.1.sum_mem fun j _ => h j ⟨_, (matrix_linear_iff_lem_550 f).1 hx j, rfl⟩

open Classical in
private theorem matrix_linear_mem_lem_1848 (A : ∀ j, M.Sub (τ j)) (s : Finset J) {j : J} (hj : j ∉ s) :
    matrixLinearDef_900 (IsMatrixLinearIffPred68 f fun i => if i ∈ insert j s then A i else ⊥) =
      matrixLinearDef_900 (A j) + matrixLinearDef_900 (IsMatrixLinearIffPred68 f fun i => if i ∈ s then A i else ⊥) := by
  rw [convex_measure_eq_of_matrix_lem_64 (IsCoreArithmeticExistsPred526 K (f j))]
  congr 2
  · refine le_antisymm (matrix_iff_lem_18.2 fun x hx => matrix_linear_iff_lem_450.2 ?_) fun y hy => ?_
    · simpa using (matrix_linear_iff_lem_550 f).1 hx j
    · let e := Equiv.ofBijective _ hf
      let x : ι → M.W := fun i => Pi.single (M := fun i => τ i → M.W) j y (e.symm i).1 (e.symm i).2
      have hx : ∀ i, x ∘ f i = Pi.single (M := fun i => τ i → M.W) j y i := fun i => funext fun a => by
        have : e.symm (f i a) = ⟨i, a⟩ := e.symm_apply_apply ⟨i, a⟩
        simp only [x, Function.comp_apply]
        rw [this]
      refine matrix_linear_iff_lem_948.2 ⟨x, (matrix_linear_iff_lem_550 f).2 fun i => ?_, by rw [hx, Pi.single_eq_same]⟩
      rw [hx]
      by_cases hi : i = j
      · subst hi
        simpa using hy
      · rw [Pi.single_eq_of_ne hi]
        exact Submodule.zero_mem _
  · refine submodule_iff_lem_212 fun x => ?_
    simp only [matrix_linear_iff_lem_16, matrix_linear_iff_lem_550, matrix_linear_iff_lem_450]
    constructor
    · rintro ⟨h, h'⟩ i
      by_cases hi : i = j
      · subst hi
        simpa [hj] using h'
      · simpa [hi] using h i
    · intro h
      refine ⟨fun i => ?_, by simpa [hj] using h j⟩
      by_cases hi : i = j
      · subst hi
        rw [show x ∘ f i = 0 by simpa [hj] using h i]
        exact Submodule.zero_mem _
      · simpa [hi] using h i

theorem sum_mem_lem_1420 (A : ∀ j, M.Sub (τ j)) : matrixLinearDef_900 (IsMatrixLinearIffPred68 f A) = ∑ j, matrixLinearDef_900 (A j) := by
  classical
  have h : ∀ s : Finset J, matrixLinearDef_900 (IsMatrixLinearIffPred68 f fun i => if i ∈ s then A i else ⊥) = ∑ j ∈ s, matrixLinearDef_900 (A j) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      have : (IsMatrixLinearIffPred68 f fun i => (⊥ : M.Sub (τ i))) = ⊥ := le_bot_iff.1 fun x hx => submodule_iff_lem_2.2 <| funext fun i => by
        obtain ⟨p, rfl⟩ := hf.2 i
        exact congrFun (submodule_iff_lem_2.1 ((matrix_linear_iff_lem_550 f).1 hx p.1)) p.2
      simp [this, convex_measure_eq_zero_lem_754]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, ← ih]
      convert matrix_linear_mem_lem_1848 hf A s hj
  simpa using h Finset.univ
end Blocks

section Hom
variable {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
  (hφ : ∀ A : M.Sub Unit, matrixLinearDef_900 (M := N) (φ.app Unit A) = matrixLinearDef_900 A)
include hφ

theorem convex_measure_eq_lem_4046 (A : M.Sub ι) : matrixLinearDef_900 (M := N) (φ.app ι A) = matrixLinearDef_900 A := by
  classical
  have h : ∀ (s : Finset ι) (A : M.Sub ι), (∀ x ∈ A.1, ∀ i ∉ s, x i = 0) → matrixLinearDef_900 (M := N) (φ.app ι A) = matrixLinearDef_900 A := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro A hA
      have : A = ⊥ := le_bot_iff.1 fun x hx => submodule_iff_lem_2.2 (funext fun i => hA x hx i (by simp))
      rw [this, φ.matrix_linear_eq_lem_9968, convex_measure_eq_zero_lem_754, convex_measure_eq_zero_lem_754]
    | insert j s _ ih =>
      intro A hA
      rw [convex_measure_eq_of_matrix_lem_64 (IsCoreArithmeticExistsPred526 K fun _ : Unit => j) A, convex_measure_eq_of_matrix_lem_64 (IsCoreArithmeticExistsPred526 K fun _ : Unit => j) (φ.app ι A), ← φ.core_arithmetic_eq_lem_4674, hφ,
        ← ih (A ⊓ _), φ.matrix_linear_eq_lem_1646, φ.matrix_fld_26, φ.matrix_linear_eq_lem_9968]
      intro x hx i hi
      by_cases hij : i = j
      · exact hij ▸ congrFun (submodule_iff_lem_2.1 (matrix_linear_iff_lem_450.1 hx.2)) ()
      · exact hA x hx.1 i (by simp [hi, hij])
  exact h Finset.univ A fun _ _ i hi => absurd (Finset.mem_univ i) hi

theorem matrix_linear_eq_lem_13568 {J : Type} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j : M.Sub ι) = (⨆ j, φ.app ι (A j) : N.Sub ι) := by
  classical
  have hdir : Directed (· ≤ ·) fun s : Finset J => (s.sup A : M.Sub ι) :=
    Monotone.directed_le fun _ _ h => Finset.sup_mono h
  have h := CoreArithmeticExtendNs4.convex_measure_eq_of_mono_lem_8 (L := M.Sub ι) (L' := N.Sub ι) (f := φ.app ι) (fun _ _ h => φ.mono h)
    (C := 1) (fun x y _ => by simp only [convex_measure_eq_lem_1920, convex_measure_eq_lem_4046 φ hφ, one_mul, le_refl]) hdir
  have e : ∀ {L : Type} [CompleteLattice L] (B : J → L), ⨆ j, B j = ⨆ s : Finset J, s.sup B := fun B => by
    simp only [Finset.sup_eq_iSup]
    exact iSup_eq_iSup_finset B
  rw [e A, h, e fun j => φ.app ι (A j)]
  exact iSup_congr fun s => map_finset_sup (φ.app ι) s A
end Hom

end MatrixLinearNs254
end ConvexMeasureNs2026
end PlacedTensorLiouville

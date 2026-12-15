module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart85
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs926
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι ι' κ J : Type}
  [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]

open Classical in
abbrev IsMatrixMatrixLePred2 (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)

omit [Fintype ι'] in
theorem core_arithmetic_eq_of_matrix_lem_502 (t : Matrix ι' ι R) (x : ι × κ → M.W) :
    arithmeticAction M.W (IsMatrixMatrixLePred2 κ t) x = fun p => arithmeticAction M.W t (fun i => x (i, p.2)) p.1 := by
  classical
  funext p
  simp [matrix_sum_iff_lem_12, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_ite_eq]

theorem core_arithmetic_eq_of_matrix_lem_324 (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (Sub.coreArithmeticDef_34 Y).map (IsMatrixMatrixLePred2 J t) = Sub.coreArithmeticDef_34 fun j => (Y j).map t := by
  ext x
  simp only [polynomial_rings_iff_lem_6, matrix_linear_iff_lem_6, core_arithmetic_eq_of_matrix_lem_502]
  refine ⟨fun ⟨y, hy, e⟩ j => ⟨_, hy j, e ▸ rfl⟩, fun h => ?_⟩
  choose y hy hyx using h
  exact ⟨fun p => y p.2 p.1, hy, funext fun p => congrFun (hyx p.2) p.1⟩

theorem core_arithmetic_eq_of_matrix_lem_84 (t : Matrix ι' ι R) (Y : J → M.Sub ι') :
    (Sub.coreArithmeticDef_34 Y).tensorLiouvilleDef_10 (IsMatrixMatrixLePred2 J t) = Sub.coreArithmeticDef_34 fun j => (Y j).tensorLiouvilleDef_10 t := by
  ext x
  simp only [matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_6, core_arithmetic_eq_of_matrix_lem_502]

theorem core_arithmetic_le_lem_6140 {A B : M.Sub κ} (h : B ≤ A) : B.polynomial_rings_eq_lem_4394 ι ≤ A.polynomial_rings_eq_lem_4394 ι :=
  Sub.matrix_le_lem_8 _ (Sub.matrix_linear_le_lem_38 fun _ => h)

theorem matrix_eq_lem_128 (U : M.Sub Unit) : U.pow (ι ⊕ κ) = (U.pow ι).convex_measure_eq_lem_4092 (U.pow κ) := by
  ext x
  simp only [submodule_iff_lem_6, matrix_linear_iff_lem_678, Sum.forall]

omit [Fintype ι] in
theorem core_arithmetic_eq_lem_6034 [DecidableEq ι] (e : ι ≃ κ) : IsCoreArithmeticExistsPred526 R e * IsCoreArithmeticExistsPred526 R e.symm = 1 := by
  rw [matrix_eq_lem_2946, Equiv.symm_comp_self, matrix_eq_lem_1206]

theorem core_arithmetic_eq_lem_15072 (e : ι ≃ κ) (A : M.Sub ι) : A.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e) = A.map (IsCoreArithmeticExistsPred526 R e.symm) := by
  classical
  exact (Sub.matrix_linear_eq_of_matrix_lem_1352 (by simpa using core_arithmetic_eq_lem_6034 (R := R) e.symm) (core_arithmetic_eq_lem_6034 e) A).symm

theorem core_arithmetic_iff_lem_240 (e : ι ≃ κ) (A : M.Sub ι) :
    (A.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e)).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e.symm) = A := by
  classical
  simp [Sub.submodule_matrix_abs_lt_lem, core_arithmetic_eq_lem_6034]

theorem core_arithmetic_iff_lem_262 (e : ι ≃ κ) {A B : M.Sub ι} : A.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e) ≤ B.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e) ↔ A ≤ B :=
  ⟨fun h => by simpa [core_arithmetic_iff_lem_240] using Sub.matrix_le_lem_8 (IsCoreArithmeticExistsPred526 R e.symm) h, Sub.matrix_le_lem_8 _⟩

def core_arithmetic_eq_lem_22754 (e : ι ≃ κ) : M.Sub ι ≃o M.Sub κ where
  toFun A := A.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e)
  invFun B := B.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e.symm)
  left_inv := fun A => core_arithmetic_iff_lem_240 e A
  right_inv := fun B => by simpa using core_arithmetic_iff_lem_240 e.symm B
  map_rel_iff' := core_arithmetic_iff_lem_262 e

theorem core_arithmetic_iff_lem_554 {e : ι ≃ κ} {A : M.Sub ι} {x} : x ∈ (core_arithmetic_eq_lem_22754 e A).1 ↔ (fun i => x (e i)) ∈ A.1 :=
  Sub.matrix_linear_iff_lem_450
theorem core_arithmetic_iff_lem_690 {e : ι ≃ κ} {A : M.Sub κ} {x} :
    x ∈ ((core_arithmetic_eq_lem_22754 e).symm A).1 ↔ (fun i => x (e.symm i)) ∈ A.1 :=
  Sub.matrix_linear_iff_lem_450

theorem core_arithmetic_eq_lem_5404 (N : CoreArithmeticNs3730.{u} R) (e : ι ≃ κ) (A B : N.toCoreArithmeticNs170.Sub ι) :
    N.rel (core_arithmetic_eq_lem_22754 e A) (core_arithmetic_eq_lem_22754 e B) = N.rel A B := by
  classical
  simpa [core_arithmetic_eq_lem_22754, core_arithmetic_eq_lem_15072] using N.core_arithmetic_eq_of_matrix_lem_112 (core_arithmetic_eq_lem_6034 e) A B

def up (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub (ι × Unit) := core_arithmetic_eq_lem_22754 (Equiv.prodPUnit ι).symm
theorem matrix_linear_iff_of_matrix_lem_58 {A : M.Sub ι} {x} : x ∈ (up ι A).1 ↔ (fun i => x (i, ())) ∈ A.1 := core_arithmetic_iff_lem_554
theorem core_arithmetic_eq_lem_15340 (A : M.Sub ι) : up ι A = Sub.coreArithmeticDef_34 fun _ : Unit => A := by
  ext x
  rw [matrix_linear_iff_of_matrix_lem_58, matrix_linear_iff_lem_6]
  exact ⟨fun h _ => h, fun h => h ()⟩
theorem core_arithmetic_le_lem_4890 (U : M.Sub Unit) : up ι (U.pow ι) = U.polynomial_rings_eq_lem_4394 ι := by
  ext x
  rw [matrix_linear_iff_of_matrix_lem_58, submodule_iff_lem_6, Sub.core_arithmetic_iff_of_matrix_lem_14]
theorem matrix_eq_lem_1210 (t : Matrix ι' ι R) (A : M.Sub ι) :
    up ι' (A.map t) = (up ι A).map (IsMatrixMatrixLePred2 Unit t) := by
  rw [core_arithmetic_eq_lem_15340, core_arithmetic_eq_lem_15340, core_arithmetic_eq_of_matrix_lem_324]
theorem core_arithmetic_eq_of_matrix_lem_592 (t : Matrix ι' ι R) (A : M.Sub ι') :
    up ι (A.tensorLiouvilleDef_10 t) = (up ι' A).tensorLiouvilleDef_10 (IsMatrixMatrixLePred2 Unit t) := by
  rw [core_arithmetic_eq_lem_15340, core_arithmetic_eq_lem_15340, core_arithmetic_eq_of_matrix_lem_84]
theorem core_arithmetic_eq_lem_6136 (N : CoreArithmeticNs3730.{u} R) (A B : N.toCoreArithmeticNs170.Sub ι) : N.rel (up ι A) (up ι B) = N.rel A B :=
  core_arithmetic_eq_lem_5404 N _ A B

def core_arithmetic_eq_lem_17920 (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) :=
  core_arithmetic_eq_lem_22754 ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) (Sub.coreArithmeticDef_34 Y)
theorem core_arithmetic_iff_lem_638 {Y : J → M.Sub ι} {x} : x ∈ (core_arithmetic_eq_lem_17920 Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 :=
  core_arithmetic_iff_lem_554.trans matrix_linear_iff_lem_6
theorem core_arithmetic_le_lem_6272 {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : core_arithmetic_eq_lem_17920 Y ≤ core_arithmetic_eq_lem_17920 Z :=
  (core_arithmetic_eq_lem_22754 _).monotone (Sub.matrix_linear_le_lem_38 h)
theorem sum_eq_lem_1372 (U : J → M.Sub Unit) : (core_arithmetic_eq_lem_17920 fun j => (U j).pow ι) = (Sub.coreArithmeticDef_34 U).polynomial_rings_eq_lem_4394 ι := by
  ext x
  simp only [core_arithmetic_iff_lem_638, Sub.core_arithmetic_iff_of_matrix_lem_14, submodule_iff_lem_6, matrix_linear_iff_lem_6]
  exact forall_comm
theorem matrix_sum_le_lem_6 (N : CoreArithmeticNs3730.{u} R) (Y Z : J → N.toCoreArithmeticNs170.Sub ι) :
    N.rel (core_arithmetic_eq_lem_17920 Y) (core_arithmetic_eq_lem_17920 Z) = ∑ j, N.rel (Y j) (Z j) := by
  rw [core_arithmetic_eq_lem_17920, core_arithmetic_eq_lem_17920, core_arithmetic_eq_lem_5404, CoreArithmeticNs3730.sum_eq_lem_2270]
theorem core_arithmetic_le_of_matrix_lem_66 (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (core_arithmetic_eq_lem_17920 Y).map (IsMatrixMatrixLePred2 (Unit × J) t) ≤ core_arithmetic_eq_lem_17920 fun j => (Y j).map t := by
  refine Sub.convex_measure_iff_lem.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := polynomial_rings_iff_lem_6.1 hy
  exact core_arithmetic_iff_lem_638.2 fun j => polynomial_rings_iff_lem_6.2 ⟨_, core_arithmetic_iff_lem_638.1 hx j, by rw [core_arithmetic_eq_of_matrix_lem_502]⟩

private theorem sum_le_of_matrix_lem_28 (t : Matrix ι' ι R) (U : M.Sub Unit) : (U.pow ι).map t ≤ U.pow ι' := by
  refine Sub.convex_measure_iff_lem.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := polynomial_rings_iff_lem_6.1 hy
  refine submodule_iff_lem_6.2 fun k => ?_
  have e : (fun _ : Unit => arithmeticAction M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [matrix_sum_iff_lem_12, Finset.sum_apply]
  exact e ▸ U.1.sum_mem fun i _ => U.1.smul_mem _ (submodule_iff_lem_6.1 hx i)

theorem core_arithmetic_le_of_matrix_lem_86 (t : Matrix ι' ι R) (S : M.Sub ι) (a b : M.Sub Unit) :
    (S ⊓ a.pow ι ⊔ b.pow ι).map t ≤ S.map t ⊓ a.pow ι' ⊔ b.pow ι' := by
  rw [Sub.core_arithmetic_prop_of_matrix_lem_2]
  exact sup_le_sup
    (le_inf (matrix_le_lem_6 _ inf_le_left) ((matrix_le_lem_6 _ inf_le_right).trans (sum_le_of_matrix_lem_28 t a)))
    (sum_le_of_matrix_lem_28 t b)

theorem core_arithmetic_eq_lem_7628 (S : M.Sub ι) (T : M.Sub κ) (a b : M.Sub Unit) : S.convex_measure_eq_lem_4092 T ⊓ a.pow _ ⊔ b.pow _ =
    (S ⊓ a.pow ι ⊔ b.pow ι).convex_measure_eq_lem_4092 (T ⊓ a.pow κ ⊔ b.pow κ) := by
  rw [matrix_eq_lem_128, matrix_eq_lem_128, matrix_linear_eq_lem_5138, ← matrix_linear_eq_lem_3912]

theorem core_arithmetic_eq_lem_3452 {N : ConvexMeasureNs826.{u} R} (S : N.Sub ι) {a b : N.Sub ι} (h : b ≤ a) :
    (N.rel (S ⊓ a ⊔ b) b).toReal = ConvexMeasureNs826.matrixLinearDef_900 (S ⊓ a) - ConvexMeasureNs826.matrixLinearDef_900 (S ⊓ b) := by
  have e : S ⊓ a ⊓ b = S ⊓ a ⊓ (S ⊓ b) := by rw [inf_inf_inf_comm, inf_idem, inf_assoc]
  rw [CoreArithmeticNs3730.matrix_linear_eq_lem_12718, CoreArithmeticNs3730.matrix_linear_le_lem_34 _ e, ConvexMeasureNs826.core_arithmetic_le_lem_3296 (inf_le_inf_left _ h)]

section MatrixLinearNs1734
variable {A B : M.Sub κ} {hBA : B ≤ A}
theorem matrix_linear_le_lem_418 (S : (CoreArithmeticNs170.cont_measurable_norm_eq_lem A B hBA).Sub ι) : matrixLinearDef_156 S ≤ A.polynomial_rings_eq_lem_4394 ι :=
  (matrix_linear_iff_lem_46.2 le_top).trans_eq matrix_linear_eq_lem_5642
theorem matrix_linear_le_lem_72 (S : (CoreArithmeticNs170.cont_measurable_norm_eq_lem A B hBA).Sub ι) : B.polynomial_rings_eq_lem_4394 ι ≤ matrixLinearDef_156 S :=
  matrix_eq_lem_2008.symm.trans_le (matrix_linear_iff_lem_46.2 bot_le)
theorem matrix_linear_eq_lem_5582 {X : M.Sub (ι × κ)} (h₁ : B.polynomial_rings_eq_lem_4394 ι ≤ X) (h₂ : X ≤ A.polynomial_rings_eq_lem_4394 ι) :
    matrixLinearDef_156 (matrixLinearDef_1050 hBA X) = X := by
  rw [inj_eq_lem_464, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem core_arithmetic_iff_lem_36 {S : (CoreArithmeticNs170.cont_measurable_norm_eq_lem A B hBA).Sub ι} {T : (CoreArithmeticNs170.cont_measurable_norm_eq_lem A B hBA).Sub ι'} {x} :
    x ∈ (matrixLinearDef_156 (S.convex_measure_eq_lem_4092 T)).1 ↔
      (fun p => x (.inl p.1, p.2)) ∈ (matrixLinearDef_156 S).1 ∧
        (fun p => x (.inr p.1, p.2)) ∈ (matrixLinearDef_156 T).1 := by
  refine ⟨fun ⟨h, hS⟩ => ?_, fun ⟨⟨h₁, h₁'⟩, ⟨h₂, h₂'⟩⟩ =>
    ⟨Sum.forall.2 ⟨h₁, h₂⟩, Sub.matrix_linear_iff_lem_678.2 ⟨h₁', h₂'⟩⟩⟩
  have hS' := Sub.matrix_linear_iff_lem_678.1 hS
  exact ⟨⟨fun i => h (.inl i), hS'.1⟩, ⟨fun i => h (.inr i), hS'.2⟩⟩
end MatrixLinearNs1734

theorem core_arithmetic_eq_lem_3990 {a b : M.Sub Unit} (h : b ≤ a) (S : M.Sub ι) :
    matrixLinearDef_156 (matrixLinearDef_1050 h (up ι S)) = up ι (S ⊓ a.pow ι ⊔ b.pow ι) := by
  rw [inj_eq_lem_464, OrderIso.map_sup, OrderIso.map_inf, core_arithmetic_le_lem_4890, core_arithmetic_le_lem_4890]

end PlacedTensorLiouville.CoreArithmeticNs926

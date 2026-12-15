module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticNs760Part2
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiMatrixLinearNs116Part2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16
import Proofs.CoreArithmetic.ConvexMeasureRealNs2RelAbsLe1920Part2
import Proofs.MatrixLinear.MatrixLinearElementsNsElementsMatrixLinearIffPart2

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3334
open CoreArithmeticNs170.Sub

section finrank_eq_lem_22
variable {M : CoreArithmeticNs170.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem core_arithmetic_le_of_matrix_lem_44 (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) (i : ι) :
    suppSumDef (fun m => q m i) (U i) ≤ det_ne_zero_of_lin_indep_lem q U :=
  ConvexMeasureRealNs2.core_arithmetic_le_of_matrix_lem_44 q U i

theorem matrix_linear_le_of_matrix_lem_88 {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {B : M.Sub μ}
    (h : ∀ i, suppSumDef (fun m => q m i) (U i) ≤ B) : det_ne_zero_of_lin_indep_lem q U ≤ B :=
  Finset.sup_le fun i _ => h i

theorem matrix_linear_iff_lem_1240 {v : μ → ℚ} {U : M.Sub Unit} {x} :
    x ∈ (suppSumDef v U).1 ↔ ∃ y, (fun _ => y) ∈ U.1 ∧ x = fun m => v m • y :=
  CoreArithmeticNs170.Sub.matrix_linear_iff_lem_1240

theorem matrix_linear_mem_of_matrix_lem_74 {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {x} :
    x ∈ (det_ne_zero_of_lin_indep_lem q U).1 ↔ ∃ y : ι → M.W, (∀ i, (fun _ => y i) ∈ (U i).1) ∧ x = arithmeticAction M.W q y := by
  classical
  constructor
  · intro hx
    have hle : det_ne_zero_of_lin_indep_lem q U ≤ (univ.inf fun i => (U i).tensorLiouvilleDef_10 (matrixDef_76 ℚ fun _ : Unit => i)).map q := by
      refine matrix_linear_le_of_matrix_lem_88 fun i => fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := matrix_linear_iff_lem_1240.1 hx
      refine ⟨Pi.single i y, core_arithmetic_iff_lem_1006.2 fun j _ => core_arithmetic_iff_lem_32.2 ?_, ?_⟩
      · by_cases h : j = i
        · subst h; simpa using hy
        · simp only [Pi.single_eq_of_ne h]; exact (U j).1.zero_mem
      · funext m; simp [matrix_sum_iff_lem_12, Pi.single_apply]
    obtain ⟨y, hy, rfl⟩ := hle hx
    exact ⟨y, fun i => core_arithmetic_iff_lem_32.1 (core_arithmetic_iff_lem_1006.1 hy i (mem_univ i)), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have : arithmeticAction M.W q y = ∑ i, fun m => q m i • y i := by
      funext m; simp [matrix_sum_iff_lem_12, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => core_arithmetic_le_of_matrix_lem_44 q U i (matrix_linear_iff_lem_1240.2 ⟨y i, hy i, rfl⟩)

theorem core_arithmetic_iff_of_matrix_lem_14 {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (polynomial_rings_eq_lem_4394 p K).1 ↔ ∀ k, (fun _ => arithmeticAction M.W p x k) ∈ (K k).1 := by
  simp only [LiouvilleMeasureExtraction.polynomial_rings_eq_lem_4394, core_arithmetic_iff_lem_1006, mem_univ, true_implies]
  rfl

theorem matrix_eq_lem_2984 [DecidableEq μ] (K : M.Sub Unit) :
    polynomial_rings_eq_lem_4394 (1 : Matrix μ μ ℚ) (fun _ => K) = pow μ K :=
  submodule_iff_lem_212 fun x => by simp only [CoreArithmeticNs3334.core_arithmetic_iff_of_matrix_lem_14, core_arithmetic_eq_lem_248, submodule_iff_lem_6]

theorem matrix_eq_lem_2734 [DecidableEq μ] (U : μ → M.Sub Unit) : det_ne_zero_of_lin_indep_lem (1 : Matrix μ μ ℚ) U = polynomial_rings_eq_lem_4394 1 U :=
  submodule_iff_lem_212 fun x => by simp [CoreArithmeticNs3334.matrix_linear_mem_of_matrix_lem_74, CoreArithmeticNs3334.core_arithmetic_iff_of_matrix_lem_14, core_arithmetic_eq_lem_248]

theorem matrix_linear_le_lem_1510 : pow μ (⊤ : M.Sub Unit) = ⊤ :=
  CoreArithmeticNs170.Sub.matrix_linear_le_lem_1510

theorem matrix_linear_le_lem_1692 {U V : M.Sub Unit} (h : U ≤ V) : pow μ U ≤ pow μ V :=
  ConvexMeasureRealNs2.matrix_linear_le_lem_1692 h

theorem matrix_le_lem_28 (v : μ → ℚ) (U : M.Sub Unit) : suppSumDef v U ≤ pow μ U :=
  ConvexMeasureRealNs2.matrix_le_lem_28 v U

theorem matrix_le_lem_26 (v : μ → ℚ) (U V : M.Sub Unit) : suppSumDef v (U ⊔ V) = suppSumDef v U ⊔ suppSumDef v V :=
  ConvexMeasureRealNs2.matrix_le_lem_26 v U V

theorem matrix_linear_le_of_matrix_lem_52 (q : Matrix μ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    det_ne_zero_of_lin_indep_lem q U ≤ pow μ A :=
  ConvexMeasureRealNs2.matrix_linear_le_of_matrix_lem_52 q h

theorem core_arithmetic_eq_of_matrix_lem_666 (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit)
    (U' : ι' → M.Sub Unit) :
    det_ne_zero_of_lin_indep_lem (Matrix.fromCols q q') (Sum.elim U U') = det_ne_zero_of_lin_indep_lem q U ⊔ det_ne_zero_of_lin_indep_lem q' U' :=
  ConvexMeasureRealNs2.core_arithmetic_eq_of_matrix_lem_666 q q' U U'

theorem core_arithmetic_eq_of_matrix_lem_318 (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit)
    (K' : κ' → M.Sub Unit) :
    polynomial_rings_eq_lem_4394 (Matrix.fromRows p p') (Sum.elim K K') = polynomial_rings_eq_lem_4394 p K ⊓ polynomial_rings_eq_lem_4394 p' K' :=
  submodule_iff_lem_212 fun x => by
    simp only [CoreArithmeticNs3334.core_arithmetic_iff_of_matrix_lem_14, matrix_eq_lem_2080, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16]

theorem matrix_eq_lem_208 [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : polynomial_rings_eq_lem_4394 p K = ⊤ := by
  rw [LiouvilleMeasureExtraction.polynomial_rings_eq_lem_4394, Finset.univ_eq_empty, Finset.inf_empty]

theorem matrix_linear_le_of_matrix_sum_lem (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) {U : ι → M.Sub Unit}
    {U' : ι' → M.Sub Unit} {K : M.Sub Unit}
    (h : ∀ i, ∃ (c : ι' → ℚ), (∀ m, q m i = ∑ j, q' m j * c j) ∧
      ∀ j, c j ≠ 0 → U i ≤ U' j ⊔ K) :
    det_ne_zero_of_lin_indep_lem q U ≤ det_ne_zero_of_lin_indep_lem q' U' ⊔ pow μ K := by
  refine matrix_linear_le_of_matrix_lem_88 fun i x hx => ?_
  obtain ⟨c, hq, hc⟩ := h i
  obtain ⟨y, hy, rfl⟩ := matrix_linear_iff_lem_1240.1 hx
  have e : (fun m => q m i • y) = ∑ j, c j • fun m => q' m j • y := by
    funext m
    simp only [hq m, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, smul_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases h0 : c j = 0
  · simp [h0]
  refine Submodule.smul_mem _ _ ?_
  refine ((CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (hc j h0)).trans ?_) (matrix_linear_iff_lem_1240.2 ⟨y, hy, rfl⟩)
  exact (CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2 _ _ _).le.trans (sup_le_sup (core_arithmetic_le_of_matrix_lem_44 q' U' j) (matrix_le_lem_28 _ K))

def left (κ : Type) [Fintype κ] (S : M.Sub ι) : M.Sub (ι × κ) :=
  univ.inf fun k : κ => S.tensorLiouvilleDef_10 (matrixDef_76 ℚ fun i => (i, k))
def right (ι : Type) [Fintype ι] (T : M.Sub κ) : M.Sub (ι × κ) :=
  univ.inf fun i : ι => T.tensorLiouvilleDef_10 (matrixDef_76 ℚ fun k => (i, k))

theorem matrix_linear_iff_lem_340 {S : M.Sub ι} {x} : x ∈ (left κ S).1 ↔ ∀ k, (fun i => x (i, k)) ∈ S.1 := by
  simp [left, core_arithmetic_iff_lem_1006, core_arithmetic_iff_lem_188]
theorem matrix_linear_iff_lem_716 {T : M.Sub κ} {x} : x ∈ (right ι T).1 ↔ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  simp [right, core_arithmetic_iff_lem_1006, core_arithmetic_iff_lem_188]

theorem matrix_eq_lem_142 (S : M.Sub ι) (T : M.Sub κ) : S.convexMeasureDef_624 T = left κ S ⊓ right ι T :=
  submodule_iff_lem_212 fun x => by simp only [MatrixLinearElementsNs.matrix_linear_iff_lem_1110, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16, matrix_linear_iff_lem_340, matrix_linear_iff_lem_716]

omit [Fintype μ] in
theorem matrix_eq_lem_1692 [DecidableEq κ] (t : Matrix μ ι ℚ) (x : ι × κ → M.W) (p : μ × κ) :
    arithmeticAction M.W (t ⊗ₖ (1 : Matrix κ κ ℚ)) x p = arithmeticAction M.W t (fun i => x (i, p.2)) p.1 := by
  simp [matrix_sum_iff_lem_12, Fintype.sum_prod_type, Matrix.one_apply]

omit [Fintype μ] in
theorem matrix_eq_lem_1618 [DecidableEq ι] (t : Matrix μ κ ℚ) (x : ι × κ → M.W) (p : ι × μ) :
    arithmeticAction M.W ((1 : Matrix ι ι ℚ) ⊗ₖ t) x p = arithmeticAction M.W t (fun k => x (p.1, k)) p.2 := by
  simp [matrix_sum_iff_lem_12, Fintype.sum_prod_type, Matrix.one_apply]

theorem matrix_eq_lem_2684 [DecidableEq μ'] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    left μ' (polynomial_rings_eq_lem_4394 p K) = polynomial_rings_eq_lem_4394 (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun k => K k.1 :=
  submodule_iff_lem_212 fun x => by
    simp only [matrix_linear_iff_lem_340, CoreArithmeticNs3334.core_arithmetic_iff_of_matrix_lem_14, matrix_eq_lem_1692, Prod.forall]
    exact forall_comm

theorem matrix_eq_lem_2374 [DecidableEq μ] (p : Matrix κ μ' ℚ) (K : κ → M.Sub Unit) :
    right μ (polynomial_rings_eq_lem_4394 p K) = polynomial_rings_eq_lem_4394 ((1 : Matrix μ μ ℚ) ⊗ₖ p) fun k => K k.2 :=
  submodule_iff_lem_212 fun x => by simp only [matrix_linear_iff_lem_716, CoreArithmeticNs3334.core_arithmetic_iff_of_matrix_lem_14, matrix_eq_lem_1618, Prod.forall]

theorem matrix_eq_lem_1382 [DecidableEq μ'] (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    left μ' (det_ne_zero_of_lin_indep_lem q U) = det_ne_zero_of_lin_indep_lem (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => U i.1 := by
  refine submodule_iff_lem_212 fun x => ?_
  simp only [matrix_linear_iff_lem_340, CoreArithmeticNs3334.matrix_linear_mem_of_matrix_lem_74]
  constructor
  · intro h
    choose y hy hx using h
    exact ⟨fun p => y p.2 p.1, fun p => hy p.2 p.1,
      funext fun p => by rw [matrix_eq_lem_1692]; exact congrFun (hx p.2) p.1⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (i, k), fun i => hy (i, k), funext fun m => matrix_eq_lem_1692 q y (m, k)⟩

theorem matrix_eq_lem_464 [DecidableEq μ] (q : Matrix μ' ι ℚ) (U : ι → M.Sub Unit) :
    right μ (det_ne_zero_of_lin_indep_lem q U) = det_ne_zero_of_lin_indep_lem ((1 : Matrix μ μ ℚ) ⊗ₖ q) fun i => U i.2 := by
  refine submodule_iff_lem_212 fun x => ?_
  simp only [matrix_linear_iff_lem_716, CoreArithmeticNs3334.matrix_linear_mem_of_matrix_lem_74]
  constructor
  · intro h
    choose y hy hx using h
    exact ⟨fun p => y p.1 p.2, fun p => hy p.1 p.2,
      funext fun p => by rw [matrix_eq_lem_1618]; exact congrFun (hx p.1) p.2⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨fun k => y (i, k), fun k => hy (i, k), funext fun m => matrix_eq_lem_1618 q y (i, m)⟩
end finrank_eq_lem_22

theorem MatrixLinearStruct252 {M : ConvexMeasureNs826.{0} ℚ} {B : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (h : MatrixLinearNs116 B ι S) : ∃ (κ : Type) (_ : Fintype κ) (U : κ → M.Sub Unit),
      (∀ k, U k ∈ B ∨ U k = ⊤ ∨ U k = ⊥) ∧ ((∃ q, S = det_ne_zero_of_lin_indep_lem q U) ∨ ∃ p, S = polynomial_rings_eq_lem_4394 p U) := by
  cases h with
  | sum v U hU =>
    exact ⟨_, inferInstance, U, fun k => (hU k).imp_right Or.inl,
      Or.inl ⟨v, (Finset.sup_univ_eq_iSup _).symm⟩⟩
  | ker v U hU =>
    refine ⟨_, inferInstance, Sum.elim U fun _ => ⊥, ?_, Or.inr ⟨Matrix.fromRows 1 v, ?_⟩⟩
    · rintro (i | k)
      · exact (hU i).imp_right Or.inl
      · exact Or.inr (Or.inr rfl)
    rw [core_arithmetic_eq_of_matrix_lem_318, ← matrix_eq_lem_2734, LiouvilleMeasureExtraction.det_ne_zero_of_lin_indep_lem, Finset.sup_univ_eq_iSup]
    congr 1
    · exact iSup_congr fun i => congrArg (suppSumDef · (U i)) (funext fun m => by
        simp [Matrix.one_apply, Pi.single_apply])
    · exact submodule_iff_lem_212 fun x => by
        simp [CoreArithmeticNs3334.core_arithmetic_iff_of_matrix_lem_14, matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, funext_iff]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3334

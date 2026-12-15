module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticNs760
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiMatrixLinearNs116
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3334
open CoreArithmeticNs170.Sub

section finrank_eq_lem_22
variable {M : CoreArithmeticNs170.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem core_arithmetic_le_of_matrix_lem_44 (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : suppSumDef (fun m => q m i) (U i) ≤ det_ne_zero_of_lin_indep_lem q U :=
  Finset.le_sup (f := fun i => suppSumDef (fun m => q m i) (U i)) (mem_univ i)

theorem matrix_linear_le_of_matrix_lem_88 {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {B : M.Sub μ}
    (h : ∀ i, suppSumDef (fun m => q m i) (U i) ≤ B) : det_ne_zero_of_lin_indep_lem q U ≤ B := Finset.sup_le fun i _ => h i

theorem matrix_linear_iff_lem_1240 {v : μ → ℚ} {U : M.Sub Unit} {x} :
    x ∈ (suppSumDef v U).1 ↔ ∃ y, (fun _ => y) ∈ U.1 ∧ x = fun m => v m • y := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y (), hy, funext fun m => Fintype.sum_unique fun i => v m • y i⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy, funext fun m => Fintype.sum_unique fun _ : Unit => v m • y⟩

theorem matrix_linear_mem_of_matrix_lem_74 {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {x} :
    x ∈ (det_ne_zero_of_lin_indep_lem q U).1 ↔ ∃ y : ι → M.W, (∀ i, (fun _ => y i) ∈ (U i).1) ∧ x = arithmeticAction M.W q y := by
  classical
  constructor
  · have h : det_ne_zero_of_lin_indep_lem q U ≤ (univ.inf fun i => (U i).tensorLiouvilleDef_10 (matrixDef_76 ℚ fun _ : Unit => i)).map q := by
      refine matrix_linear_le_of_matrix_lem_88 fun i x hx => ?_
      obtain ⟨y, hy, rfl⟩ := matrix_linear_iff_lem_1240.1 hx
      refine ⟨Pi.single i y, core_arithmetic_iff_lem_1006.2 fun j _ => ?_, ?_⟩
      · rw [matrix_linear_iff_of_matrix_lem, core_arithmetic_iff_lem_188]
        by_cases hj : j = i
        · subst hj; simpa using hy
        · rw [Pi.single_eq_of_ne hj]; exact (U j).1.zero_mem
      · funext m
        simp [matrix_sum_iff_lem_12, Pi.single_apply]
    intro hx
    obtain ⟨y, hy, rfl⟩ := h hx
    refine ⟨y, fun i => ?_, rfl⟩
    have := core_arithmetic_iff_lem_1006.1 hy i (mem_univ i)
    rwa [matrix_linear_iff_of_matrix_lem, core_arithmetic_iff_lem_188] at this
  · rintro ⟨y, hy, rfl⟩
    have : arithmeticAction M.W q y = ∑ i, fun m => q m i • y i := by funext m; simp [matrix_sum_iff_lem_12]
    rw [this]
    exact (det_ne_zero_of_lin_indep_lem q U).1.sum_mem fun i _ => core_arithmetic_le_of_matrix_lem_44 q U i (matrix_linear_iff_lem_1240.2 ⟨_, hy i, rfl⟩)

theorem core_arithmetic_iff_of_matrix_lem_14 {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (polynomial_rings_eq_lem_4394 p K).1 ↔ ∀ k, (fun _ => arithmeticAction M.W p x k) ∈ (K k).1 := by
  simp only [polynomial_rings_eq_lem_4394, core_arithmetic_iff_lem_1006, mem_univ, forall_true_left]
  rfl

theorem matrix_eq_lem_2984 [DecidableEq μ] (K : M.Sub Unit) : polynomial_rings_eq_lem_4394 (1 : Matrix μ μ ℚ) (fun _ => K) = pow μ K :=
  submodule_iff_lem_212 fun x => by simp only [core_arithmetic_iff_of_matrix_lem_14, core_arithmetic_eq_lem_248, submodule_iff_lem_6]

theorem matrix_eq_lem_2734 [DecidableEq μ] (U : μ → M.Sub Unit) : det_ne_zero_of_lin_indep_lem (1 : Matrix μ μ ℚ) U = polynomial_rings_eq_lem_4394 1 U :=
  submodule_iff_lem_212 fun x => by
    simp only [core_arithmetic_iff_of_matrix_lem_14, matrix_linear_mem_of_matrix_lem_74, core_arithmetic_eq_lem_248]
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem matrix_linear_le_lem_1510 : pow μ (⊤ : M.Sub Unit) = ⊤ := submodule_iff_lem_212 fun x => by simp only [submodule_iff_lem_6, submodule_iff_lem_4, implies_true]

theorem matrix_linear_le_lem_1692 {U V : M.Sub Unit} (h : U ≤ V) : pow μ U ≤ pow μ V :=
  fun _ hx => submodule_iff_lem_6.2 fun i => h (submodule_iff_lem_6.1 hx i)

theorem matrix_le_lem_28 (v : μ → ℚ) (U : M.Sub Unit) : suppSumDef v U ≤ pow μ U := by
  have h := sum_le_of_matrix_lem_28 (fun i (_ : Unit) => v i) U
  rwa [matrix_mem_lem_262] at h

theorem matrix_le_lem_26 (v : μ → ℚ) (U V : M.Sub Unit) : suppSumDef v (U ⊔ V) = suppSumDef v U ⊔ suppSumDef v V := CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2 _ U V

theorem matrix_linear_le_of_matrix_lem_52 (q : Matrix μ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    det_ne_zero_of_lin_indep_lem q U ≤ pow μ A := matrix_linear_le_of_matrix_lem_88 fun i => (matrix_le_lem_28 _ _).trans (matrix_linear_le_lem_1692 (h i))

theorem core_arithmetic_eq_of_matrix_lem_666 (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    det_ne_zero_of_lin_indep_lem (Matrix.fromCols q q') (Sum.elim U U') = det_ne_zero_of_lin_indep_lem q U ⊔ det_ne_zero_of_lin_indep_lem q' U' := by
  refine le_antisymm (matrix_linear_le_of_matrix_lem_88 ?_) (sup_le (matrix_linear_le_of_matrix_lem_88 fun i => ?_) (matrix_linear_le_of_matrix_lem_88 fun i => ?_))
  · rintro (i | i)
    exacts [(core_arithmetic_le_of_matrix_lem_44 q U i).trans le_sup_left, (core_arithmetic_le_of_matrix_lem_44 q' U' i).trans le_sup_right]
  · exact core_arithmetic_le_of_matrix_lem_44 (Matrix.fromCols q q') (Sum.elim U U') (.inl i)
  · exact core_arithmetic_le_of_matrix_lem_44 (Matrix.fromCols q q') (Sum.elim U U') (.inr i)

theorem core_arithmetic_eq_of_matrix_lem_318 (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    polynomial_rings_eq_lem_4394 (Matrix.fromRows p p') (Sum.elim K K') = polynomial_rings_eq_lem_4394 p K ⊓ polynomial_rings_eq_lem_4394 p' K' :=
  submodule_iff_lem_212 fun x => by simp only [core_arithmetic_iff_of_matrix_lem_14, matrix_linear_iff_lem_16, matrix_eq_lem_2080, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem matrix_eq_lem_208 [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : polynomial_rings_eq_lem_4394 p K = ⊤ :=
  submodule_iff_lem_212 fun x => by simp only [core_arithmetic_iff_of_matrix_lem_14, submodule_iff_lem_4, IsEmpty.forall_iff]

theorem matrix_linear_le_of_matrix_sum_lem (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) {U : ι → M.Sub Unit} {U' : ι' → M.Sub Unit}
    {K : M.Sub Unit} (h : ∀ i, ∃ (c : ι' → ℚ), (∀ m, q m i = ∑ j, q' m j * c j) ∧ ∀ j, c j ≠ 0 → U i ≤ U' j ⊔ K) :
    det_ne_zero_of_lin_indep_lem q U ≤ det_ne_zero_of_lin_indep_lem q' U' ⊔ pow μ K := by
  classical
  refine matrix_linear_le_of_matrix_lem_88 fun i x hx => ?_
  obtain ⟨c, hc, hU⟩ := h i
  obtain ⟨y, hy, rfl⟩ := matrix_linear_iff_lem_1240.1 hx
  have : (fun m => q m i • y) = ∑ j, c j • fun m => q' m j • y := by
    funext m; simp [hc, Finset.sum_smul, smul_smul, mul_comm]
  rw [this]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : c j = 0
  · rw [hj, zero_smul]; exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ ?_
  have h₁ : suppSumDef (fun m => q' m j) (U i) ≤ det_ne_zero_of_lin_indep_lem q' U' ⊔ pow μ K :=
    (matrix_le_lem_6 _ (hU j hj)).trans ((CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2 _ _ _).le.trans (sup_le_sup (core_arithmetic_le_of_matrix_lem_44 q' U' j) (matrix_le_lem_28 _ K)))
  exact h₁ (matrix_linear_iff_lem_1240.2 ⟨y, hy, rfl⟩)

def left (κ : Type) [Fintype κ] (S : M.Sub ι) : M.Sub (ι × κ) :=
  univ.inf fun k : κ => S.tensorLiouvilleDef_10 (matrixDef_76 ℚ fun i => (i, k))
def right (ι : Type) [Fintype ι] (T : M.Sub κ) : M.Sub (ι × κ) :=
  univ.inf fun i : ι => T.tensorLiouvilleDef_10 (matrixDef_76 ℚ fun k => (i, k))

theorem matrix_linear_iff_lem_340 {S : M.Sub ι} {x} : x ∈ (left κ S).1 ↔ ∀ k, (fun i => x (i, k)) ∈ S.1 := by
  simp only [left, core_arithmetic_iff_lem_1006, mem_univ, forall_true_left, matrix_linear_iff_of_matrix_lem, core_arithmetic_iff_lem_188]
theorem matrix_linear_iff_lem_716 {T : M.Sub κ} {x} : x ∈ (right ι T).1 ↔ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  simp only [right, core_arithmetic_iff_lem_1006, mem_univ, forall_true_left, matrix_linear_iff_of_matrix_lem, core_arithmetic_iff_lem_188]

theorem matrix_eq_lem_142 (S : M.Sub ι) (T : M.Sub κ) : S.convexMeasureDef_624 T = left κ S ⊓ right ι T := by
  refine submodule_iff_lem_212 fun x => ?_
  rw [matrix_linear_iff_lem_16, matrix_linear_iff_lem_340, matrix_linear_iff_lem_716]
  refine and_congr matrix_linear_iff_lem_6 (matrix_linear_iff_of_matrix_lem.trans (matrix_linear_iff_lem_6.trans (forall_congr' fun i => Iff.of_eq ?_)))
  congr 1
  funext k
  exact congrFun (matrix_linear_eq_of_matrix_lem_370 Prod.swap _ (by simp) (fun p q h => ite_eq_right fun e => h (by rw [e]; rfl)) x) (k, i)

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
  submodule_iff_lem_212 fun x => by simp only [matrix_linear_iff_lem_340, core_arithmetic_iff_of_matrix_lem_14, matrix_eq_lem_1692, Prod.forall]; exact forall_comm

theorem matrix_eq_lem_2374 [DecidableEq μ] (p : Matrix κ μ' ℚ) (K : κ → M.Sub Unit) :
    right μ (polynomial_rings_eq_lem_4394 p K) = polynomial_rings_eq_lem_4394 ((1 : Matrix μ μ ℚ) ⊗ₖ p) fun k => K k.2 :=
  submodule_iff_lem_212 fun x => by simp only [matrix_linear_iff_lem_716, core_arithmetic_iff_of_matrix_lem_14, matrix_eq_lem_1618, Prod.forall]

theorem matrix_eq_lem_1382 [DecidableEq μ'] (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    left μ' (det_ne_zero_of_lin_indep_lem q U) = det_ne_zero_of_lin_indep_lem (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => U i.1 := by
  refine submodule_iff_lem_212 fun x => ?_
  simp only [matrix_linear_iff_lem_340, matrix_linear_mem_of_matrix_lem_74]
  constructor
  · intro h
    choose y hy e using h
    exact ⟨fun i => y i.2 i.1, fun i => hy i.2 i.1, funext fun p => by rw [matrix_eq_lem_1692, ← e]⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (i, k), fun i => hy (i, k), funext fun i => matrix_eq_lem_1692 q y (i, k)⟩

theorem matrix_eq_lem_464 [DecidableEq μ] (q : Matrix μ' ι ℚ) (U : ι → M.Sub Unit) :
    right μ (det_ne_zero_of_lin_indep_lem q U) = det_ne_zero_of_lin_indep_lem ((1 : Matrix μ μ ℚ) ⊗ₖ q) fun i => U i.2 := by
  refine submodule_iff_lem_212 fun x => ?_
  simp only [matrix_linear_iff_lem_716, matrix_linear_mem_of_matrix_lem_74]
  constructor
  · intro h
    choose y hy e using h
    exact ⟨fun i => y i.1 i.2, fun i => hy i.1 i.2, funext fun p => by rw [matrix_eq_lem_1618, ← e]⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (k, i), fun i => hy (k, i), funext fun i => matrix_eq_lem_1618 q y (k, i)⟩
end finrank_eq_lem_22

theorem MatrixLinearStruct252 {M : ConvexMeasureNs826.{0} ℚ} {B : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (h : MatrixLinearNs116 B ι S) : ∃ (κ : Type) (_ : Fintype κ) (U : κ → M.Sub Unit), (∀ k, U k ∈ B ∨ U k = ⊤ ∨ U k = ⊥) ∧
      ((∃ q, S = det_ne_zero_of_lin_indep_lem q U) ∨ ∃ p, S = polynomial_rings_eq_lem_4394 p U) := by
  induction h with
  | @sum κ _ _ v U hU =>
    exact ⟨κ, inferInstance, U, fun k => (hU k).imp_right .inl, .inl ⟨v, (Finset.sup_univ_eq_iSup _).symm⟩⟩
  | @ker κ _ _ _ v U hU =>
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim U fun _ => ⊥, ?_, .inr ⟨Matrix.fromRows 1 v, ?_⟩⟩
    · rintro (i | k)
      exacts [(hU i).imp_right .inl, .inr (.inr rfl)]
    · rw [core_arithmetic_eq_of_matrix_lem_318, ← matrix_eq_lem_2734]
      congr 1
      · rw [← Finset.sup_univ_eq_iSup, det_ne_zero_of_lin_indep_lem]
        congr 1
        funext i
        congr 1
        funext m
        simp [Matrix.one_apply, Pi.single_apply]
      · exact submodule_iff_lem_212 fun x => by simp only [core_arithmetic_iff_of_matrix_lem_14, matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, funext_iff, Pi.zero_apply, forall_const]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3334

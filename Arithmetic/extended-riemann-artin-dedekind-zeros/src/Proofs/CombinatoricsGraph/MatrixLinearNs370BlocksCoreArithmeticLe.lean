module
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleBlocksMatrixLinearIff

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
namespace PolynomialRingsNs356
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 CoreArithmeticNs170.Sub ConvexMeasureNs826
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

def IsCoreArithmeticLePred112 (A : M.Sub ι) : ℝ := matrixLinearDef_900 (⊤ : M.Sub ι) - matrixLinearDef_900 A

theorem matrix_le_lem_176 {A B : M.Sub ι} (h : A ≤ B) : IsCoreArithmeticLePred112 B ≤ IsCoreArithmeticLePred112 A :=
  sub_le_sub_left (ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone h) _

theorem core_arithmetic_prop_of_matrix_lem_84 (t : Matrix κ ι K) (B : M.Sub κ) :
    IsCoreArithmeticLePred112 (M := M) (B.tensorLiouvilleDef_10 t) = IsCoreArithmeticLePred112 B - IsCoreArithmeticLePred112 (M := M) (map t ⊤ ⊔ B) := by
  have h := congrArg ENNReal.toReal (M.rel_map t ⊤ B)
  rw [ConvexMeasureNs826.core_arithmetic_eq_lem_10086, ConvexMeasureNs826.core_arithmetic_eq_lem_10086] at h
  simp only [ConvexMeasureNs2062.rel, convex_measure_eq_lem_1920, inf_of_le_right (le_sup_right : B ≤ map t ⊤ ⊔ B), top_inf_eq] at h
  simp only [IsCoreArithmeticLePred112]
  linarith

private theorem combinatorics_graph_le_of_matrix_lem_2 (J : Matrix κ' κ K) (combinatorics_graph_eq_lem_462 : map J (⊤ : M.Sub κ) = ⊤) (C : M.Sub κ) :
    IsCoreArithmeticLePred112 (C.map J) ≤ IsCoreArithmeticLePred112 C := by
  have h1 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 J (⊤ : M.Sub κ)
  have h2 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 J C
  have h3 := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (inf_le_inf_right (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 J (⊥ : M.Sub κ')) (le_top (a := C)))
  rw [combinatorics_graph_eq_lem_462] at h1
  simp only [IsCoreArithmeticLePred112]
  linarith

theorem core_arithmetic_prop_of_matrix_lem_106 {t : Matrix κ ι K} {t' : Matrix κ' ι' K} {J : Matrix κ' κ K} {B : M.Sub κ} {B' : M.Sub κ'}
    (combinatorics_graph_eq_lem_462 : map J (⊤ : M.Sub κ) = ⊤) (ht : map J (map t (⊤ : M.Sub ι)) ≤ map t' ⊤) (hB : B.map J ≤ B') :
    IsCoreArithmeticLePred112 B' - IsCoreArithmeticLePred112 (M := M) (B'.tensorLiouvilleDef_10 t') ≤ IsCoreArithmeticLePred112 B - IsCoreArithmeticLePred112 (M := M) (B.tensorLiouvilleDef_10 t) := by
  have hC : map J (map t ⊤ ⊔ B) ≤ map t' ⊤ ⊔ B' := by
    rw [CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2]
    exact sup_le_sup ht hB
  have := (matrix_le_lem_176 hC).trans (combinatorics_graph_le_of_matrix_lem_2 J combinatorics_graph_eq_lem_462 _)
  rw [core_arithmetic_prop_of_matrix_lem_84 t B, core_arithmetic_prop_of_matrix_lem_84 t' B']
  linarith

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] {f : ∀ j, τ j → ι}

theorem sum_eq_of_bij_lem_2 (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2) (A : ∀ j, M.Sub (τ j)) :
    IsCoreArithmeticLePred112 (MatrixLinearNs254.IsMatrixLinearIffPred68 f A) = ∑ j, IsCoreArithmeticLePred112 (A j) := by
  have htop : MatrixLinearNs254.IsMatrixLinearIffPred68 f (fun j => (⊤ : M.Sub (τ j))) = ⊤ := by
    simp only [MatrixLinearNs254.IsMatrixLinearIffPred68, CoreArithmeticNs170.Sub.matrix_mem_lem, iInf_top]
  have h := MatrixLinearNs254.sum_mem_lem_1420 hf fun j => (⊤ : M.Sub (τ j))
  rw [htop] at h
  simp only [IsCoreArithmeticLePred112, Finset.sum_sub_distrib, h, MatrixLinearNs254.sum_mem_lem_1420 hf A]

theorem sum_eq_lem_1942 (A : J → M.Sub ι) : IsCoreArithmeticLePred112 (M := M) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 A) = ∑ j, IsCoreArithmeticLePred112 (A j) := by
  simp only [IsCoreArithmeticLePred112, ConvexMeasureNs826.card_sum_eq_lem_26, Finset.sum_sub_distrib, ConvexMeasureNs826.card_eq_lem_38, Fintype.card_prod, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  push_cast
  ring
end Blocks

theorem sum_le_of_matrix_inj_lem {L X V τ : Type} [Fintype L] [Fintype X] [Fintype V] [Fintype τ] [DecidableEq X] [DecidableEq τ]
    (E : L → M.Sub ι) (ℓ : X → V → L) (hℓ : ∀ x, Function.Injective (ℓ x)) (J : X → Matrix τ ι K)
    (S : X → Matrix ι τ K) (hS : ∀ x y, J x * S y = if x = y then 1 else 0) (B : X → V → M.Sub τ)
    (hB : ∀ x v, (E (ℓ x v)).map (J x) ≤ B x v) :
    ∑ x, (∑ v, IsCoreArithmeticLePred112 (B x v) - IsCoreArithmeticLePred112 (⨅ v, B x v)) ≤ ∑ l, IsCoreArithmeticLePred112 (E l) - IsCoreArithmeticLePred112 (⨅ l, E l) := by
  classical
  let J' : Matrix ((τ × V) × X) (ι × L) K :=
    Matrix.of fun q p => if p.2 = ℓ q.2 q.1.2 then J q.2 q.1.1 p.1 else 0
  let S' : Matrix (ι × L) ((τ × V) × X) K :=
    Matrix.of fun p q => if p.2 = ℓ q.2 q.1.2 then S q.2 p.1 q.1.1 else 0
  have hJ' : ∀ z s v x,
      arithmeticAction M.W J' z ((s, v), x) = arithmeticAction M.W (J x) (fun i => z (i, ℓ x v)) s := by
    intro z s v x
    simp only [matrix_sum_iff_lem_12, J', Matrix.of_apply, Fintype.sum_prod_type, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have h_step_hyp_21432 : J' * S' = 1 := by
    ext ⟨⟨s, v⟩, x⟩ ⟨⟨s', v'⟩, x'⟩
    simp only [J', S', Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, mul_ite, zero_mul,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [← Matrix.mul_apply, hS, Matrix.one_apply]
    by_cases hx : x = x'
    · subst hx
      simp only [ite_true, (hℓ x).eq_iff, Matrix.one_apply, Prod.mk.injEq, and_true]
      split_ifs <;> simp_all
    · simp [hx]
  have combinatorics_graph_eq_lem_462 : map J' (⊤ : M.Sub (ι × L)) = ⊤ :=
    top_unique (CoreArithmeticNs170.Sub.convex_measure_iff_lem.2 fun y _ => ⟨arithmeticAction M.W S' y, trivial, by rw [core_arithmetic_eq_lem_6568, h_step_hyp_21432, core_arithmetic_eq_lem_248]⟩)
  have ht : map J' (map (IsCoreArithmeticExistsPred526 K Prod.fst) (⊤ : M.Sub ι)) ≤ map (IsCoreArithmeticExistsPred526 K fun q : (τ × V) × X => (q.1.1, q.2)) ⊤ := by
    rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
    refine ⟨fun p => arithmeticAction M.W (J p.2) w p.1, trivial, funext fun ⟨⟨s, v⟩, x⟩ => ?_⟩
    simp only [matrix_linear_eq_lem_7196, hJ', Function.comp_apply]
  have hB' : (CoreArithmeticNs170.Sub.coreArithmeticDef_34 E).map J' ≤ CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun x => CoreArithmeticNs170.Sub.coreArithmeticDef_34 (B x) := by
    rintro _ ⟨z, hz, rfl⟩
    refine CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.2 fun x => CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.2 fun v => ?_
    have := CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (hB x v) ⟨_, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.1 hz (ℓ x v), rfl⟩
    simpa only [hJ'] using this
  have h1 : (CoreArithmeticNs170.Sub.coreArithmeticDef_34 E).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 K Prod.fst) = ⨅ l, E l := CoreArithmeticNs170.Sub.ext fun z => by
    simp only [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6, MatrixLinearNs254.matrix_linear_iff_lem_2, Function.comp_apply]
  have h2 : (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun x => CoreArithmeticNs170.Sub.coreArithmeticDef_34 (B x)).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 K fun q : (τ × V) × X => (q.1.1, q.2)) =
      CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun x => ⨅ v, B x v := CoreArithmeticNs170.Sub.ext fun z => by
    simp only [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6, MatrixLinearNs254.matrix_linear_iff_lem_2, Function.comp_apply]
  have key := core_arithmetic_prop_of_matrix_lem_106 combinatorics_graph_eq_lem_462 ht hB'
  rw [h1, h2] at key
  simp only [sum_eq_lem_1942] at key
  rw [Finset.sum_sub_distrib]
  linarith

end PolynomialRingsNs356
end PlacedTensorLiouville.MatrixLinearNs370

module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleBlocksMatrixLinearIff

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
namespace PolynomialRingsNs356
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 CoreArithmeticNs170.Sub ConvexMeasureNs826
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

def IsCoreArithmeticLePred112 (A : M.Sub ι) : ℝ := matrixLinearDef_900 (⊤ : M.Sub ι) - matrixLinearDef_900 A

theorem matrix_le_lem_176 {A B : M.Sub ι} (h : A ≤ B) : IsCoreArithmeticLePred112 B ≤ IsCoreArithmeticLePred112 A := sub_le_sub_left (tendsto_mono_exists_lem_2.monotone h) _

theorem core_arithmetic_prop_of_matrix_lem_84 (t : Matrix κ ι K) (B : M.Sub κ) :
    IsCoreArithmeticLePred112 (M := M) (B.tensorLiouvilleDef_10 t) = IsCoreArithmeticLePred112 B - IsCoreArithmeticLePred112 (M := M) (map t ⊤ ⊔ B) := by
  have h₁ := convex_measure_eq_of_matrix_lem_64 t (⊤ : M.Sub ι)
  have h₂ := convex_measure_eq_of_matrix_lem_64 (M := M) t (B.tensorLiouvilleDef_10 t)
  have h₃ := convex_measure_eq_lem_6674 (M := M) (map t ⊤) B
  rw [top_inf_eq] at h₁
  rw [matrix_linear_eq_lem_28, inf_eq_right.2 (matrix_le_lem_8 t bot_le)] at h₂
  simp only [IsCoreArithmeticLePred112]
  linarith

theorem core_arithmetic_prop_of_matrix_lem_106 {t : Matrix κ ι K} {t' : Matrix κ' ι' K} {J : Matrix κ' κ K} {B : M.Sub κ} {B' : M.Sub κ'}
    (combinatorics_graph_eq_lem_462 : map J (⊤ : M.Sub κ) = ⊤) (ht : map J (map t (⊤ : M.Sub ι)) ≤ map t' ⊤) (hB : B.map J ≤ B') :
    IsCoreArithmeticLePred112 B' - IsCoreArithmeticLePred112 (M := M) (B'.tensorLiouvilleDef_10 t') ≤ IsCoreArithmeticLePred112 B - IsCoreArithmeticLePred112 (M := M) (B.tensorLiouvilleDef_10 t) := by
  have h₁ := core_arithmetic_prop_of_matrix_lem_84 (M := M) J (map t' ⊤ ⊔ B')
  have h₂ : IsCoreArithmeticLePred112 (M := M) (tensorLiouvilleDef_10 J (map t' ⊤ ⊔ B')) ≤ IsCoreArithmeticLePred112 (M := M) (map t ⊤ ⊔ B) :=
    matrix_le_lem_176 (matrix_iff_lem_18.1 (by rw [CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2]; exact sup_le_sup ht hB))
  rw [combinatorics_graph_eq_lem_462, top_sup_eq, IsCoreArithmeticLePred112.eq_1 ⊤, sub_self, sub_zero] at h₁
  rw [core_arithmetic_prop_of_matrix_lem_84, core_arithmetic_prop_of_matrix_lem_84 t]
  linarith

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] {f : ∀ j, τ j → ι}

theorem sum_eq_of_bij_lem_2 (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2) (A : ∀ j, M.Sub (τ j)) :
    IsCoreArithmeticLePred112 (MatrixLinearNs254.IsMatrixLinearIffPred68 f A) = ∑ j, IsCoreArithmeticLePred112 (A j) := by
  have top : MatrixLinearNs254.IsMatrixLinearIffPred68 f (fun j => (⊤ : M.Sub (τ j))) = ⊤ :=
    top_unique fun _ _ => (MatrixLinearNs254.matrix_linear_iff_lem_550 f).2 fun _ => submodule_iff_lem_4 _
  simp only [IsCoreArithmeticLePred112, Finset.sum_sub_distrib]
  rw [← top, MatrixLinearNs254.sum_mem_lem_1420 hf, MatrixLinearNs254.sum_mem_lem_1420 hf]

theorem sum_eq_lem_1942 (A : J → M.Sub ι) : IsCoreArithmeticLePred112 (M := M) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 A) = ∑ j, IsCoreArithmeticLePred112 (A j) := by
  have e : CoreArithmeticNs170.Sub.coreArithmeticDef_34 A = MatrixLinearNs254.IsMatrixLinearIffPred68 (fun j i => (i, j)) A :=
    submodule_iff_lem_212 fun _ => matrix_linear_iff_lem_6.trans (MatrixLinearNs254.matrix_linear_iff_lem_550 _).symm
  rw [e]
  exact sum_eq_of_bij_lem_2 ((Equiv.sigmaEquivProd J ι).trans (Equiv.prodComm J ι)).bijective A
end Blocks

theorem sum_le_of_matrix_inj_lem {L X V τ : Type} [Fintype L] [Fintype X] [Fintype V] [Fintype τ] [DecidableEq X] [DecidableEq τ]
    (E : L → M.Sub ι) (ℓ : X → V → L) (hℓ : ∀ x, Function.Injective (ℓ x)) (J : X → Matrix τ ι K)
    (S : X → Matrix ι τ K) (hS : ∀ x y, J x * S y = if x = y then 1 else 0) (B : X → V → M.Sub τ)
    (hB : ∀ x v, (E (ℓ x v)).map (J x) ≤ B x v) :
    ∑ x, (∑ v, IsCoreArithmeticLePred112 (B x v) - IsCoreArithmeticLePred112 (⨅ v, B x v)) ≤ ∑ l, IsCoreArithmeticLePred112 (E l) - IsCoreArithmeticLePred112 (⨅ l, E l) := by
  classical
  let 𝒥 : Matrix (τ × X × V) (ι × L) K := .of fun k m => if m.2 = ℓ k.2.1 k.2.2 then J k.2.1 k.1 m.1 else 0
  have h_step_hyp_23950 (F : ι × L → M.W) (φ : X × V) :
      (fun j => arithmeticAction M.W 𝒥 F (j, φ)) = arithmeticAction M.W (J φ.1) fun i => F (i, ℓ φ.1 φ.2) := by
    funext j
    simp [𝒥, matrix_sum_iff_lem_12, Fintype.sum_prod_type]
  have key := core_arithmetic_prop_of_matrix_lem_106 (M := M) (t := IsCoreArithmeticExistsPred526 K (Prod.fst : ι × L → ι))
    (t' := IsCoreArithmeticExistsPred526 K fun k : τ × X × V => (k.1, k.2.1)) (J := 𝒥) (B := CoreArithmeticNs170.Sub.coreArithmeticDef_34 E)
    (B' := CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun φ : X × V => B φ.1 φ.2) ?_ ?_ ?_
  · have e : tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 K (Prod.fst : ι × L → ι)) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 E) = (⨅ l, E l : M.Sub ι) :=
      submodule_iff_lem_212 fun F => matrix_linear_iff_lem_450.trans (matrix_linear_iff_lem_6.trans (MatrixLinearNs254.matrix_linear_iff_lem_2 (x := F)).symm)
    have e' : tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 K fun k : τ × X × V => (k.1, k.2.1)) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun φ : X × V => B φ.1 φ.2) =
        CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun x => (⨅ v, B x v : M.Sub τ) := submodule_iff_lem_212 fun _ => by
      simp only [matrix_linear_iff_lem_450, matrix_linear_iff_lem_6, MatrixLinearNs254.matrix_linear_iff_lem_2, Prod.forall]
      rfl
    rwa [e, e', sum_eq_lem_1942, sum_eq_lem_1942, sum_eq_lem_1942, Fintype.sum_prod_type, ← Finset.sum_sub_distrib] at key
  · refine core_arithmetic_eq_of_matrix_lem_8 (s := .of fun m k => if m.2 = ℓ k.2.1 k.2.2 then S k.2.1 m.1 k.1 else 0) ?_
    ext ⟨j, x, v⟩ ⟨j', x', v'⟩
    have h := congrFun (congrFun (hS x x') j) j'
    rw [Matrix.mul_apply] at h
    simp only [𝒥, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, h]
    by_cases hx : x = x'
    · subst hx
      simp [(hℓ x).eq_iff, Matrix.one_apply, and_comm, ite_and, @eq_comm _ v']
    · simp [hx]
  · rintro _ ⟨_, ⟨F, -, rfl⟩, rfl⟩
    refine matrix_linear_iff_lem_948.2 ⟨fun k => arithmeticAction M.W (J k.2) F k.1, submodule_iff_lem_4 _, funext fun k => ?_⟩
    rw [matrix_linear_eq_lem_7196]
    exact (congrFun (h_step_hyp_23950 (F ∘ Prod.fst) k.2) k.1).symm
  · rintro _ ⟨F, hF, rfl⟩
    exact matrix_linear_iff_lem_6.2 fun φ => h_step_hyp_23950 F φ ▸ hB φ.1 φ.2 ⟨_, matrix_linear_iff_lem_6.1 hF _, rfl⟩

end PolynomialRingsNs356
end PlacedTensorLiouville.MatrixLinearNs370

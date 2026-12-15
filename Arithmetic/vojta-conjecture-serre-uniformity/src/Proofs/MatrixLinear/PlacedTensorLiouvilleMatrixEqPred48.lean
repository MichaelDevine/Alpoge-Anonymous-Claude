module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearIff
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart4

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2026
namespace MatrixLinearNs254
open CoreArithmeticNs170.Sub ConvexMeasureNs826
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (𝔟 : MatrixLinearNs1896 M)
  {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (q : Fin k → ℕ)

def IsMatrixEqPred48 (e : ℕ) : Matrix (Σ v, Fin (q v)) (Fin e) K := fun i j => matrixMatrixDef_86 (g i.1) (q i.1) e i.2 j

abbrev IsSumEqPred56 (Λ : ∀ v, M.Sub (Fin (q v))) : M.Sub (Σ v, Fin (q v)) := IsMatrixLinearIffPred68 (fun v => Sigma.mk v) Λ

theorem sum_eq_lem_1384 (Λ : ∀ v, M.Sub (Fin (q v))) : matrixLinearDef_900 (IsSumEqPred56 q Λ) = ∑ v, matrixLinearDef_900 (Λ v) :=
  sum_mem_lem_1420 Function.bijective_id Λ

theorem matrix_linear_eq_lem_3494 (Λ : ∀ v, M.Sub (Fin (q v))) (e : ℕ) :
    (IsSumEqPred56 q Λ).tensorLiouvilleDef_10 (IsMatrixEqPred48 g q e) = ⨅ v, (Λ v).tensorLiouvilleDef_10 (matrixMatrixDef_86 (g v) (q v) e) :=
  submodule_iff_lem_212 fun _ => (matrix_linear_iff_of_matrix_lem.trans (matrix_linear_iff_lem_550 _)).trans (Iff.symm matrix_linear_iff_lem_2)

variable {g} (hg : ∀ v, (g v).det ≠ 0)
include hg

theorem sum_prod_le_lem_20 (e : ℕ) : (𝔟.b e).map (IsMatrixEqPred48 g q e) ≤ IsSumEqPred56 q fun v => 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (g v) (q v) :=
  matrix_linear_le_of_matrix_lem_20 _ fun v => (matrix_linear_eq_lem_3108 (hg v) (q v) _).trans_le
    (le_iSup (fun e => ((𝔟.b e).tensorLiouvilleDef_10 (matrixDef_736 (g v) e)).map (trunc K (q v) e)) e)

theorem abs_sum_prod_lt_lem : CoreArithmeticNs426 𝔟.b (∏ v, matrixMatrixDef_274 (g v) 0 ^ q v) (∑ v, q v) :=
  CoreArithmeticNs426.sum_prod_mem_of_mvpoly_poly_lem _ fun v => (CoreArithmeticNs426.matrix_linear_prop_of_mvpoly_poly_lem_16 𝔟.sat fun h => hg v <| by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₀, h₁]).pow (q v)

theorem abs_prod_ne_zero_lem : ∏ v, matrixMatrixDef_274 (g v) 0 ^ q v ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h => hg v <| by
    have h₀ := congrArg (coeff · 1) h
    have h₁ := congrArg (coeff · 0) h
    simp only [matrixMatrixDef_274, coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at h₀ h₁
    simp_all [Matrix.det_fin_two]

variable (IsMatrixLePred24 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0)
include IsMatrixLePred24

theorem matrix_linear_prop_lem_818 (e : ℕ) (T : M.Sub (Σ v, Fin (q v))) :
    matrixLinearDef_900 (M := M) (𝔟.b (e + ∑ v, q v) ⊓ T.tensorLiouvilleDef_10 (IsMatrixEqPred48 g q _)) - matrixLinearDef_900 (𝔟.b e) =
      matrixLinearDef_900 (M := M) ((𝔟.b (e + ∑ v, q v)).map (IsMatrixEqPred48 g q _) ⊓ T) := by
  have h_exists_hyp_278 := abs_sum_prod_lt_lem 𝔟 q hg
  have det_exists_lem_30 : tensorLiouvilleDef_10 (IsMatrixEqPred48 g q (e + ∑ v, q v)) (⊥ : M.Sub _) = _ := (matrix_sum_prop_of_det_lem g hg IsMatrixLePred24 q e).2
  have htop : (T.tensorLiouvilleDef_10 (IsMatrixEqPred48 g q (e + ∑ v, q v))).tensorLiouvilleDef_10 (matrixCoeffDef_6 (∏ v, matrixMatrixDef_274 (g v) 0 ^ q v) e _) = ⊤ :=
    top_unique (matrix_iff_lem_18.1 (det_exists_lem_30.ge.trans (matrix_le_lem_8 _ bot_le)))
  rw [matrix_linear_eq_of_matrix_lem_210 (matrix_linear_prop_of_nat_deg_lem_2 (abs_prod_ne_zero_lem q hg) e _ h_exists_hyp_278.deg) det_exists_lem_30, submodule_matrix_eq_lem_14, matrix_eq_lem_32, htop,
    inf_top_eq, h_exists_hyp_278.comap_eq e _ rfl, add_sub_cancel_right]

theorem tendsto_eq_of_matrix_det_lem (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => matrixLinearDef_900 (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).tensorLiouvilleDef_10 (matrixMatrixDef_86 (g v) (q v) _)) -
      matrixLinearDef_900 (𝔟.b e)) atTop (𝓝 (∑ v, matrixLinearDef_900 (M := M) (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (g v) (q v) ⊓ Λ v))) := by
  set T := IsSumEqPred56 q fun v => 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (g v) (q v) with hT
  set I : ℕ → M.Sub (Σ v, Fin (q v)) := fun e => (𝔟.b (e + ∑ v, q v)).map (IsMatrixEqPred48 g q _) with hI
  have hle : ∀ e, I e ≤ T := fun e => sum_prod_le_lem_20 𝔟 q hg _
  have hlim : Tendsto (fun e => matrixLinearDef_900 (I e)) atTop (𝓝 (matrixLinearDef_900 T)) := by
    have h := tendsto_abs_eq_lem 𝔟 (∑ v, q v)
    simp only [hT, sum_eq_lem_1384, convex_measure_eq_lem_3672 _ (hg _), ← Finset.sum_mul, ← Nat.cast_sum]
    refine h.congr fun e => ?_
    simpa using matrix_linear_prop_lem_818 𝔟 q hg IsMatrixLePred24 e ⊤
  simp only [← matrix_linear_eq_lem_3494, matrix_linear_prop_lem_818 𝔟 q hg IsMatrixLePred24]
  rw [← sum_eq_lem_1384, show (IsSumEqPred56 q fun v => 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (g v) (q v) ⊓ Λ v) = T ⊓ IsSumEqPred56 q Λ from
    (matrix_linear_eq_lem_4768 _ _ _).symm]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : Tendsto (fun e => matrixLinearDef_900 (M := M) (T ⊓ IsSumEqPred56 q Λ) - (matrixLinearDef_900 T - matrixLinearDef_900 (I e))) atTop
      (𝓝 (matrixLinearDef_900 (M := M) (T ⊓ IsSumEqPred56 q Λ))) := by
    simpa using (hlim.const_sub (matrixLinearDef_900 T)).const_sub (matrixLinearDef_900 (M := M) (T ⊓ IsSumEqPred56 q Λ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le polynomial_rings_le_of_mvpoly_poly_lem_152 tendsto_const_nhds (fun e => ?_) fun e =>
    core_arithmetic_le_lem_1328 (inf_le_inf_right _ (hle e))
  have h := ConvexMeasureNs2062.core_arithmetic_le_lem_1416 (L := M.Sub _) (IsSumEqPred56 q Λ) (hle e)
  rw [inf_comm _ T, inf_comm _ (I e)] at h
  exact sub_le_comm.1 h

end MatrixLinearNs254
end ConvexMeasureNs2026
end PlacedTensorLiouville

module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearIffPart5
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart14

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
  sum_mem_lem_1420 (f := fun v => Sigma.mk v) ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩ Λ

theorem matrix_linear_eq_lem_3494 (Λ : ∀ v, M.Sub (Fin (q v))) (e : ℕ) :
    (IsSumEqPred56 q Λ).tensorLiouvilleDef_10 (IsMatrixEqPred48 g q e) = ⨅ v, (Λ v).tensorLiouvilleDef_10 (matrixMatrixDef_86 (g v) (q v) e) := by
  rw [IsSumEqPred56, IsMatrixLinearIffPred68, ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_6]
  refine iInf_congr fun v => ?_
  rw [CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem]
  congr 1
  ext i j
  simp [IsCoreArithmeticExistsPred526, IsMatrixEqPred48, Matrix.mul_apply]

variable {g} (hg : ∀ v, (g v).det ≠ 0)
include hg

theorem sum_prod_le_lem_20 (e : ℕ) : (𝔟.b e).map (IsMatrixEqPred48 g q e) ≤ IsSumEqPred56 q fun v => 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (g v) (q v) := by
  refine matrix_linear_le_of_matrix_lem_20 _ fun v => ?_
  change (𝔟.b e).map (matrixMatrixDef_86 (g v) (q v) e) ≤ _
  rw [matrix_linear_eq_lem_3108 (hg v)]
  exact le_iSup (fun e => ((𝔟.b e).tensorLiouvilleDef_10 (matrixDef_736 (g v) e)).map (trunc K (q v) e)) e

private theorem matrix_det_ne_zero_lem_4 (v : Fin k) : (g v 0 0, g v 0 1) ≠ 0 :=
  fun h => hg v (by simp_all [Prod.ext_iff, Matrix.det_fin_two])

theorem abs_sum_prod_lt_lem : CoreArithmeticNs426 𝔟.b (∏ v, matrixMatrixDef_274 (g v) 0 ^ q v) (∑ v, q v) :=
  CoreArithmeticNs426.sum_prod_mem_of_mvpoly_poly_lem _ fun v => CoreArithmeticNs426.pow (CoreArithmeticNs426.matrix_linear_prop_of_mvpoly_poly_lem_16 𝔟.sat (matrix_det_ne_zero_lem_4 hg v)) (q v)

theorem abs_prod_ne_zero_lem : ∏ v, matrixMatrixDef_274 (g v) 0 ^ q v ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h => matrix_det_ne_zero_lem_4 hg v <| by
    simpa [matrixMatrixDef_274, Prod.ext_iff] using And.intro (congrArg (coeff · 1) h) (congrArg (coeff · 0) h)

variable (IsMatrixLePred24 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0)
include IsMatrixLePred24

theorem matrix_linear_prop_lem_818 (e : ℕ) (T : M.Sub (Σ v, Fin (q v))) :
    matrixLinearDef_900 (M := M) (𝔟.b (e + ∑ v, q v) ⊓ T.tensorLiouvilleDef_10 (IsMatrixEqPred48 g q _)) - matrixLinearDef_900 (𝔟.b e) =
      matrixLinearDef_900 (M := M) ((𝔟.b (e + ∑ v, q v)).map (IsMatrixEqPred48 g q _) ⊓ T) := by
  have hP := abs_sum_prod_lt_lem 𝔟 q hg
  have det_exists_lem_30 : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (M := M.toCoreArithmeticNs170) (IsMatrixEqPred48 g q (e + ∑ v, q v)) ⊥ =
      CoreArithmeticNs170.Sub.map (matrixCoeffDef_6 (∏ v, matrixMatrixDef_274 (g v) 0 ^ q v) e _) ⊤ := (matrix_sum_prop_of_det_lem g hg IsMatrixLePred24 q e).2
  have hlen := matrix_linear_eq_of_matrix_lem_210 (matrix_linear_prop_of_nat_deg_lem_2 (abs_prod_ne_zero_lem q hg) e _ hP.deg) det_exists_lem_30
    (𝔟.b (e + ∑ v, q v) ⊓ T.tensorLiouvilleDef_10 (IsMatrixEqPred48 g q _))
  have htop : (T.tensorLiouvilleDef_10 (IsMatrixEqPred48 g q (e + ∑ v, q v))).tensorLiouvilleDef_10 (matrixCoeffDef_6 (∏ v, matrixMatrixDef_274 (g v) 0 ^ q v) e _) = ⊤ :=
    top_unique (CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 (det_exists_lem_30 ▸ CoreArithmeticNs170.Sub.matrix_le_lem_8 _ bot_le))
  rw [CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14, CoreArithmeticNs170.Sub.matrix_eq_lem_32, htop, inf_top_eq, hP.comap_eq e _ rfl] at hlen
  linarith

theorem tendsto_eq_of_matrix_det_lem (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => matrixLinearDef_900 (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).tensorLiouvilleDef_10 (matrixMatrixDef_86 (g v) (q v) _)) -
      matrixLinearDef_900 (𝔟.b e)) atTop (𝓝 (∑ v, matrixLinearDef_900 (M := M) (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (g v) (q v) ⊓ Λ v))) := by
  set S := IsSumEqPred56 q fun v => 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (g v) (q v)
  set A := fun e => (𝔟.b (e + ∑ v, q v)).map (IsMatrixEqPred48 g q _)
  have hA : ∀ e, matrixLinearDef_900 (A e) = matrixLinearDef_900 (𝔟.b (e + ∑ v, q v)) - matrixLinearDef_900 (𝔟.b e) := fun e => by
    simpa [A] using (matrix_linear_prop_lem_818 𝔟 q hg IsMatrixLePred24 e ⊤).symm
  have hS : matrixLinearDef_900 S = ((∑ v, q v : ℕ) : ℝ) * 𝔟.artinGaloisDef_56 := by simp [S, sum_eq_lem_1384, convex_measure_eq_lem_3672 𝔟 (hg _), Finset.sum_mul]
  have h1 : Tendsto (fun e => matrixLinearDef_900 S - matrixLinearDef_900 (A e)) atTop (𝓝 0) := by
    simp_rw [hA, hS, ← sub_self (((∑ v, q v : ℕ) : ℝ) * 𝔟.artinGaloisDef_56)]
    exact tendsto_const_nhds.sub (tendsto_abs_eq_lem 𝔟 _)
  have hlim : ∑ v, matrixLinearDef_900 (M := M) (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (g v) (q v) ⊓ Λ v) = matrixLinearDef_900 (S ⊓ IsSumEqPred56 q Λ) := by
    rw [← sum_eq_lem_1384]
    exact (congrArg matrixLinearDef_900 (matrix_linear_eq_lem_4768 _ _ _)).symm
  simp_rw [← matrix_linear_eq_lem_3494, matrix_linear_prop_lem_818 𝔟 q hg IsMatrixLePred24, hlim]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun e => matrixLinearDef_900 (S ⊓ IsSumEqPred56 q Λ) - (matrixLinearDef_900 S - matrixLinearDef_900 (A e)))
    (by simpa using tendsto_const_nhds.sub h1) tendsto_const_nhds (fun e => ?_) (fun e => ?_)
  · have : matrixLinearDef_900 (S ⊓ IsSumEqPred56 q Λ) - matrixLinearDef_900 (A e ⊓ IsSumEqPred56 q Λ) ≤ matrixLinearDef_900 S - matrixLinearDef_900 (A e) := by
      simpa only [ConvexMeasureNs826.convex_measure_eq_lem_1920, inf_comm (IsSumEqPred56 q Λ)] using
        ConvexMeasureNs2062.core_arithmetic_le_lem_1416 (IsSumEqPred56 q Λ) (sum_prod_le_lem_20 𝔟 q hg (e + ∑ v, q v))
    linarith
  · exact tendsto_mono_exists_lem_2.monotone (inf_le_inf_right _ (sum_prod_le_lem_20 𝔟 q hg (e + ∑ v, q v)))

end MatrixLinearNs254
end ConvexMeasureNs2026
end PlacedTensorLiouville

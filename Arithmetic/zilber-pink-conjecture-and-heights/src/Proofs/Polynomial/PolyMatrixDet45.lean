module
public import Proofs.Polynomial.PolyMatrixDetIff7
import Proofs.General.AuxLeLemmas180

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_10033
namespace AuxNs777
open AuxStruct26.Sub aux_sym_3844
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (𝔟 : AuxNs4727 M)
  {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (q : Fin k → ℕ)

def matrixDef_236 (e : ℕ) : Matrix (Σ v, Fin (q v)) (Fin e) K := fun i j => matrixDef_76 (g i.1) (q i.1) e i.2 j

abbrev auxDef_13574 (Λ : ∀ v, M.Sub (Fin (q v))) : M.Sub (Σ v, Fin (q v)) := iInfDef_4 (fun v => Sigma.mk v) Λ

theorem sum_eq_lem_476 (Λ : ∀ v, M.Sub (Fin (q v))) : aux_sym_6360 (auxDef_13574 q Λ) = ∑ v, aux_sym_6360 (Λ v) :=
  sum_eq_lem_615 (f := fun v => Sigma.mk v) ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩ Λ

theorem i_inf_eq_lem_7 (Λ : ∀ v, M.Sub (Fin (q v))) (e : ℕ) :
    (auxDef_13574 q Λ).aux_sym_254 (matrixDef_236 g q e) = ⨅ v, (Λ v).aux_sym_254 (matrixDef_76 (g v) (q v) e) := by
  rw [auxDef_13574, iInfDef_4, aux_sym_3844.i_inf_eq_lem]
  refine iInf_congr fun v => ?_
  rw [AuxStruct26.Sub.aux_eq_lem_255]
  congr 1
  ext i j
  simp [aux_sym_10991, matrixDef_236, Matrix.mul_apply]

variable {g} (hg : ∀ v, (g v).det ≠ 0)
include hg

theorem aux_le_lem_4780 (e : ℕ) : (𝔟.b e).map (matrixDef_236 g q e) ≤ auxDef_13574 q fun v => 𝔟.aux_sym_3864 (g v) (q v) := by
  refine le_of_matrix_lem_88 _ fun v => ?_
  change (𝔟.b e).map (matrixDef_76 (g v) (q v) e) ≤ _
  rw [aux_eq_lem_3824 (hg v)]
  exact le_iSup (fun e => ((𝔟.b e).aux_sym_254 (matrixDef_277 (g v) e)).map (trunc K (q v) e)) e

private theorem aux_ne_zero_lem_67 (v : Fin k) : (g v 0 0, g v 0 1) ≠ 0 :=
  fun h => hg v (by simp_all [Prod.ext_iff, Matrix.det_fin_two])

theorem sum_prod_lem_16 : AuxNs809 𝔟.b (∏ v, polyMatrixDef_9 (g v) 0 ^ q v) (∑ v, q v) :=
  AuxNs809.aux_decl_100 _ fun v => AuxNs809.pow (AuxNs809.aux_sym_378 𝔟.sat (aux_ne_zero_lem_67 hg v)) (q v)

theorem prod_ne_zero_lem : ∏ v, polyMatrixDef_9 (g v) 0 ^ q v ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h => aux_ne_zero_lem_67 hg v <| by
    simpa [polyMatrixDef_9, Prod.ext_iff] using And.intro (congrArg (coeff · 1) h) (congrArg (coeff · 0) h)

variable (aux_sym_6434 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0)
include aux_sym_6434

theorem sum_lem_89 (e : ℕ) (T : M.Sub (Σ v, Fin (q v))) :
    aux_sym_6360 (M := M) (𝔟.b (e + ∑ v, q v) ⊓ T.aux_sym_254 (matrixDef_236 g q _)) - aux_sym_6360 (𝔟.b e) =
      aux_sym_6360 (M := M) ((𝔟.b (e + ∑ v, q v)).map (matrixDef_236 g q _) ⊓ T) := by
  have hP := sum_prod_lem_16 𝔟 q hg
  have aux_sym_5181 : AuxStruct26.Sub.aux_sym_254 (M := M.toAuxStruct26) (matrixDef_236 g q (e + ∑ v, q v)) ⊥ =
      AuxStruct26.Sub.map (polyMatrixCoeffDef_3 (∏ v, polyMatrixDef_9 (g v) 0 ^ q v) e _) ⊤ := (matrix_sum_of_det_lem g hg aux_sym_6434 q e).2
  have hlen := eq_of_matrix_lem_145 (eq_of_poly_lem_5 (prod_ne_zero_lem q hg) e _ hP.deg) aux_sym_5181
    (𝔟.b (e + ∑ v, q v) ⊓ T.aux_sym_254 (matrixDef_236 g q _))
  have htop : (T.aux_sym_254 (matrixDef_236 g q (e + ∑ v, q v))).aux_sym_254 (polyMatrixCoeffDef_3 (∏ v, polyMatrixDef_9 (g v) 0 ^ q v) e _) = ⊤ :=
    top_unique (AuxStruct26.Sub.iff_of_matrix_lem_7.1 (aux_sym_5181 ▸ AuxStruct26.Sub.aux_lem_427 _ bot_le))
  rw [AuxStruct26.Sub.eq_of_matrix_lem_378, AuxStruct26.Sub.eq_of_matrix_lem_9, htop, inf_top_eq, hP.comap_eq e _ rfl] at hlen
  linarith

theorem tendsto_nhds_lem_122 (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => aux_sym_6360 (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).aux_sym_254 (matrixDef_76 (g v) (q v) _)) -
      aux_sym_6360 (𝔟.b e)) atTop (𝓝 (∑ v, aux_sym_6360 (M := M) (𝔟.aux_sym_3864 (g v) (q v) ⊓ Λ v))) := by
  set S := auxDef_13574 q fun v => 𝔟.aux_sym_3864 (g v) (q v)
  set A := fun e => (𝔟.b (e + ∑ v, q v)).map (matrixDef_236 g q _)
  have hA : ∀ e, aux_sym_6360 (A e) = aux_sym_6360 (𝔟.b (e + ∑ v, q v)) - aux_sym_6360 (𝔟.b e) := fun e => by
    simpa [A] using (sum_lem_89 𝔟 q hg aux_sym_6434 e ⊤).symm
  have hS : aux_sym_6360 S = ((∑ v, q v : ℕ) : ℝ) * 𝔟.aux_sym_332 := by simp [S, sum_eq_lem_476, aux_eq_lem_8157 𝔟 (hg _), Finset.sum_mul]
  have h1 : Tendsto (fun e => aux_sym_6360 S - aux_sym_6360 (A e)) atTop (𝓝 0) := by
    simp_rw [hA, hS, ← sub_self (((∑ v, q v : ℕ) : ℝ) * 𝔟.aux_sym_332)]
    exact tendsto_const_nhds.sub (tendsto_nhds_lem_13 𝔟 _)
  have hlim : ∑ v, aux_sym_6360 (M := M) (𝔟.aux_sym_3864 (g v) (q v) ⊓ Λ v) = aux_sym_6360 (S ⊓ auxDef_13574 q Λ) := by
    rw [← sum_eq_lem_476]
    exact (congrArg aux_sym_6360 (aux_eq_lem_5632 _ _ _)).symm
  simp_rw [← i_inf_eq_lem_7, sum_lem_89 𝔟 q hg aux_sym_6434, hlim]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun e => aux_sym_6360 (S ⊓ auxDef_13574 q Λ) - (aux_sym_6360 S - aux_sym_6360 (A e)))
    (by simpa using tendsto_const_nhds.sub h1) tendsto_const_nhds (fun e => ?_) (fun e => ?_)
  · have : aux_sym_6360 (S ⊓ auxDef_13574 q Λ) - aux_sym_6360 (A e ⊓ auxDef_13574 q Λ) ≤ aux_sym_6360 S - aux_sym_6360 (A e) := by
      simpa only [aux_sym_3844.aux_eq_lem_4150, inf_comm (auxDef_13574 q Λ)] using
        AuxStruct315.aux_le_lem_2061 (auxDef_13574 q Λ) (aux_le_lem_4780 𝔟 q hg (e + ∑ v, q v))
    linarith
  · exact aux_sym_4351.monotone (inf_le_inf_right _ (aux_le_lem_4780 𝔟 q hg (e + ∑ v, q v)))

end AuxNs777
end aux_sym_10033
end aux_sym_4249

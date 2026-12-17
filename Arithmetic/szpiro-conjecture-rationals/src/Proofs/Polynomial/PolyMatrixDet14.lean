module

public import Proofs.Polynomial.PolyMatrixDetIff2
import Proofs.General.AuxLeLemmas25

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
  sum_eq_lem_615 Function.bijective_id Λ

theorem i_inf_eq_lem_7 (Λ : ∀ v, M.Sub (Fin (q v))) (e : ℕ) :
    (auxDef_13574 q Λ).aux_sym_254 (matrixDef_236 g q e) = ⨅ v, (Λ v).aux_sym_254 (matrixDef_76 (g v) (q v) e) :=
  aux_eq_lem_16641 fun _ => (iff_of_matrix_lem.trans (aux_iff_lem_922 _)).trans (Iff.symm i_inf_iff_lem)

variable {g} (hg : ∀ v, (g v).det ≠ 0)
include hg

theorem aux_le_lem_4780 (e : ℕ) : (𝔟.b e).map (matrixDef_236 g q e) ≤ auxDef_13574 q fun v => 𝔟.aux_sym_3864 (g v) (q v) :=
  le_of_matrix_lem_88 _ fun v => (aux_eq_lem_3824 (hg v) (q v) _).trans_le
    (le_iSup (fun e => ((𝔟.b e).aux_sym_254 (matrixDef_277 (g v) e)).map (trunc K (q v) e)) e)

theorem sum_prod_lem_16 : AuxNs809 𝔟.b (∏ v, polyMatrixDef_9 (g v) 0 ^ q v) (∑ v, q v) :=
  AuxNs809.aux_decl_100 _ fun v => (AuxNs809.aux_sym_378 𝔟.sat fun h => hg v <| by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₀, h₁]).pow (q v)

theorem prod_ne_zero_lem : ∏ v, polyMatrixDef_9 (g v) 0 ^ q v ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h => hg v <| by
    have h₀ := congrArg (coeff · 1) h
    have h₁ := congrArg (coeff · 0) h
    simp only [polyMatrixDef_9, coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at h₀ h₁
    simp_all [Matrix.det_fin_two]

variable (aux_sym_6434 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0)
include aux_sym_6434

theorem sum_lem_89 (e : ℕ) (T : M.Sub (Σ v, Fin (q v))) :
    aux_sym_6360 (M := M) (𝔟.b (e + ∑ v, q v) ⊓ T.aux_sym_254 (matrixDef_236 g q _)) - aux_sym_6360 (𝔟.b e) =
      aux_sym_6360 (M := M) ((𝔟.b (e + ∑ v, q v)).map (matrixDef_236 g q _) ⊓ T) := by
  have h_step_32556 := sum_prod_lem_16 𝔟 q hg
  have aux_sym_5181 : aux_sym_254 (matrixDef_236 g q (e + ∑ v, q v)) (⊥ : M.Sub _) = _ := (matrix_sum_of_det_lem g hg aux_sym_6434 q e).2
  have htop : (T.aux_sym_254 (matrixDef_236 g q (e + ∑ v, q v))).aux_sym_254 (polyMatrixCoeffDef_3 (∏ v, polyMatrixDef_9 (g v) 0 ^ q v) e _) = ⊤ :=
    top_unique (iff_of_matrix_lem_7.1 (aux_sym_5181.ge.trans (aux_lem_427 _ bot_le)))
  rw [eq_of_matrix_lem_145 (eq_of_poly_lem_5 (prod_ne_zero_lem q hg) e _ h_step_32556.deg) aux_sym_5181, eq_of_matrix_lem_378, eq_of_matrix_lem_9, htop,
    inf_top_eq, h_step_32556.comap_eq e _ rfl, add_sub_cancel_right]

theorem tendsto_nhds_lem_122 (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => aux_sym_6360 (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).aux_sym_254 (matrixDef_76 (g v) (q v) _)) -
      aux_sym_6360 (𝔟.b e)) atTop (𝓝 (∑ v, aux_sym_6360 (M := M) (𝔟.aux_sym_3864 (g v) (q v) ⊓ Λ v))) := by
  set T := auxDef_13574 q fun v => 𝔟.aux_sym_3864 (g v) (q v) with hT
  set I : ℕ → M.Sub (Σ v, Fin (q v)) := fun e => (𝔟.b (e + ∑ v, q v)).map (matrixDef_236 g q _) with hI
  have hle : ∀ e, I e ≤ T := fun e => aux_le_lem_4780 𝔟 q hg _
  have hlim : Tendsto (fun e => aux_sym_6360 (I e)) atTop (𝓝 (aux_sym_6360 T)) := by
    have h := tendsto_nhds_lem_13 𝔟 (∑ v, q v)
    simp only [hT, sum_eq_lem_476, aux_eq_lem_8157 _ (hg _), ← Finset.sum_mul, ← Nat.cast_sum]
    refine h.congr fun e => ?_
    simpa using sum_lem_89 𝔟 q hg aux_sym_6434 e ⊤
  simp only [← i_inf_eq_lem_7, sum_lem_89 𝔟 q hg aux_sym_6434]
  rw [← sum_eq_lem_476, show (auxDef_13574 q fun v => 𝔟.aux_sym_3864 (g v) (q v) ⊓ Λ v) = T ⊓ auxDef_13574 q Λ from
    (aux_eq_lem_5632 _ _ _).symm]
  have aux_sym_8976 : Tendsto (fun e => aux_sym_6360 (M := M) (T ⊓ auxDef_13574 q Λ) - (aux_sym_6360 T - aux_sym_6360 (I e))) atTop
      (𝓝 (aux_sym_6360 (M := M) (T ⊓ auxDef_13574 q Λ))) := by
    simpa using (hlim.const_sub (aux_sym_6360 T)).const_sub (aux_sym_6360 (M := M) (T ⊓ auxDef_13574 q Λ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le aux_sym_8976 tendsto_const_nhds (fun e => ?_) fun e =>
    aux_le_lem_1915 (inf_le_inf_right _ (hle e))
  have h := AuxStruct315.aux_le_lem_2061 (L := M.Sub _) (auxDef_13574 q Λ) (hle e)
  rw [inf_comm _ T, inf_comm _ (I e)] at h
  exact sub_le_comm.1 h

end AuxNs777
end aux_sym_10033
end aux_sym_4249

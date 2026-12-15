module
public import Proofs.ArtinGalois.MatrixLinearNs1396DiscrFinrankStruct

@[expose] public section

namespace Arithmetic2.CurveReduction.MatrixLinearNs1396

open NumberField

variable {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E] [Module K E]

private theorem WittSubspaceNs750.core_arithmetic_eq_zero_lem_6 (N : WittSubspaceNs750 K E) (w : InfinitePlace K) :
    N.toFun w 0 = 0 := by
  simpa using N.smul w 0 0

private theorem WittSubspaceNs750.tensor_liouville_le_lem_6 (N : WittSubspaceNs750 K E) (w : InfinitePlace K) (s : E) :
    0 ≤ N.toFun w s := by
  have h := N.add_le w s ((-1 : K) • s)
  rw [N.smul, show s + (-1 : K) • s = 0 by simp, WittSubspaceNs750.core_arithmetic_eq_zero_lem_6] at h
  have hw : w (-1 : K) = 1 := by
    rw [← InfinitePlace.norm_embedding_eq, map_neg, map_one, norm_neg, norm_one]
  rw [hw, one_mul] at h
  linarith

theorem witt_subspace_eq_lem_1778 : InfPlaceSubmoduleStruct := by
  intro K _ _ E _ _ _ _ N M Q f lam hQ hf hfl artin_galois_exists_of_submodule_matrix_lem s hs polynomial_rings_eq_of_mvpoly_poly_lem_1140 t
  obtain ⟨q, polynomial_rings_eq_lem_774, h_step_hyp_4534, α, hα⟩ := hQ t
  have h_step_hyp_48178 : (q : 𝓞 K) • s - α • f ∈ M := M.sub_mem (M.smul_mem _ hs) (M.smul_mem _ hf)
  have hxK : (q : 𝓞 K) • s - α • f = (q : K) • s - (α : K) • f := by
    rw [← algebraMap_smul K (q : 𝓞 K) s, ← algebraMap_smul K α f, map_natCast]
  have hx0 : (q : 𝓞 K) • s - α • f ≠ 0 := by
    intro h0
    rw [hxK, sub_eq_zero] at h0
    have hq : (q : K) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    refine polynomial_rings_eq_of_mvpoly_poly_lem_1140 (Submodule.mem_span_singleton.mpr ⟨(q : K)⁻¹ * α, ?_⟩)
    rw [mul_smul, ← h0, smul_smul, inv_mul_cancel₀ hq, one_smul]
  obtain ⟨w, hw⟩ := artin_galois_exists_of_submodule_matrix_lem _ h_step_hyp_48178 hx0
  refine ⟨w, ?_⟩
  have hsplit : (q : 𝓞 K) • s - α • f =
      (q : K) • (s - t w • f) + ((q : K) * t w - α) • f := by
    rw [hxK, smul_sub, sub_smul, smul_smul]
    abel
  have h_le_hyp_12102 : (q : ℝ) ≤ Q := by exact_mod_cast h_step_hyp_4534
  have hbound : N.toFun w ((q : 𝓞 K) • s - α • f) ≤
      q * N.toFun w (s - t w • f) + 1 / 4 * lam := by
    rw [hsplit]
    refine (N.add_le _ _ _).trans ?_
    rw [N.smul, N.smul, InfinitePlace.map_natCast]
    gcongr
    · exact WittSubspaceNs750.tensor_liouville_le_lem_6 N w f
    · exact hα w
    · exact hfl w
  have hd := WittSubspaceNs750.tensor_liouville_le_lem_6 N w (s - t w • f)
  nlinarith

end Arithmetic2.CurveReduction.MatrixLinearNs1396

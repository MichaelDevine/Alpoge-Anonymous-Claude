import Proofs.CoreArithmetic.CoreArithmeticUnitPart46

noncomputable section

namespace Arithmetic2.Parshin.Val

open scoped NNReal

theorem core_arithmetic_eq_lem_5190 : IsArtinGaloisEqPred1582 := by
  intro schemes_curves_eq_lem_3492 k K _ _ _ _ _ w₀ φ
  obtain ⟨W, hW⟩ := schemes_curves_eq_lem_3492 K (AlgebraicClosure K) w₀
  have : Nonempty (K →ₐ[k] AlgebraicClosure K) := ⟨IsScalarTower.toAlgHom k K (AlgebraicClosure K)⟩
  obtain ⟨σ₀, -, h_step_hyp_41162⟩ := Finset.exists_max_image Finset.univ
    (fun σ : K →ₐ[k] AlgebraicClosure K => W (σ φ)) Finset.univ_nonempty
  refine ⟨W.comap σ₀.toRingHom, fun a => ?_, fun i => ?_⟩
  · rw [Valuation.comap_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes, ← hW,
      ← IsScalarTower.algebraMap_apply]
  · rw [← hW, ← IsScalarTower.algebraMap_apply, trace_eq_sum_embeddings (E := AlgebraicClosure K)]
    refine Valuation.map_sum_le _ fun σ _ => ?_
    rw [map_pow, map_pow, Valuation.comap_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    exact pow_le_pow_left' (h_step_hyp_41162 σ (Finset.mem_univ _)) i

end Arithmetic2.Parshin.Val

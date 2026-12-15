import Proofs.WittSubspace.MatrixLinearNs2646PolynomialRingsNs1832
import Proofs.MatrixLinear.WittSubspaceNs66MatrixLinearEq

noncomputable section
namespace Arithmetic2.Variants.PointBounds.MatrixLinearNs2646
open Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.WittSubspaceNs66.MatrixLinearNs1162
open Fintype (card)

theorem matrix_linear_eq_lem_4838 : IsWittSubspaceEqPred414 := by
  intro h_sum_hyp_218 F γ σ E _ _ _ _ _ _ _ _ _ s r 𝒮 c y z t₀ h_step_hyp_47282 Ω hz h_step_hyp_61992 h_submodule_mem_hyp_2 h_mem_hyp_2074
  classical
  obtain ⟨β, hβ⟩ := h_sum_hyp_218 F E γ (Algebra.adjoin F (y : Set E)) Ω h_step_hyp_61992 h_submodule_mem_hyp_2
  set c' : γ → E := algebraMap F E ∘ c
  let matrix_linear_eq_zero_of_norm_lem_2 : Ω × Fin (card σ) → γ → E := fun p k => algebraMap F E (Algebra.trace F E ((p.1 : E) * z p.2 k))
  let f : Ω × Fin (card σ) → σ → E := fun p i => 𝒮.polynomialRingsDef_630 c' t₀ h_step_hyp_47282 (Sum.elim (matrix_linear_eq_zero_of_norm_lem_2 p) 0) (.inl i)
  have h_step_hyp_49996 : ∀ b, (fun i => 𝒮.polynomialRingsDef_630 c' t₀ h_step_hyp_47282 (Sum.elim (z b) 0) (.inl i)) ∈
      Submodule.span E (Set.range f) := by
    intro b
    have hzb : z b = ∑ ω : Ω, β ω • matrix_linear_eq_zero_of_norm_lem_2 (ω, b) := by
      rw [hβ (z b) fun k => Algebra.subset_adjoin (hz b k)]
      exact (Finset.sum_coe_sort Ω fun ω => β ω • fun k => algebraMap F E (Algebra.trace F E (ω * z b k))).symm
    have hsum : (fun i => 𝒮.polynomialRingsDef_630 c' t₀ h_step_hyp_47282 (Sum.elim (z b) 0) (.inl i)) = ∑ ω : Ω, β ω • f (ω, b) := by
      funext i
      rw [hzb, sum_eq_lem_1832]
      simp [f, Finset.sum_apply]
    rw [hsum]
    exact Submodule.sum_mem _ fun ω _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(ω, b), rfl⟩)
  obtain ⟨h_fin_place_finite_hyp_4, h_step_hyp_53922⟩ := submodule_eq_of_finrank_lem_6 (S := E) (m := card σ) (by simp) f
  refine ⟨fun b => (h_fin_place_finite_hyp_4 b).map fun p => ((p.1 : E), p.2), ?_, ?_⟩
  · intro b p hp
    obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact q.1.2
  · rw [matrix_exists_lem_172] at h_mem_hyp_2074 ⊢
    intro v
    refine SetLike.le_def.1 (sup_le_sup_left ?_ _) (h_mem_hyp_2074 v)
    refine (Submodule.span_le.2 ?_).trans (h_step_hyp_53922.symm.trans ?_).le
    · rintro _ ⟨b, rfl⟩
      exact h_step_hyp_49996 b
    · congr 2
      funext b i
      dsimp only
      cases h_fin_place_finite_hyp_4 b with
      | none =>
        simp only [Option.map_none, Option.elim_none, map_zero, Pi.zero_apply]
        exact (sum_eq_zero_lem_120 𝒮 c' t₀ h_step_hyp_47282 _).symm
      | some p => rfl

end Arithmetic2.Variants.PointBounds.MatrixLinearNs2646

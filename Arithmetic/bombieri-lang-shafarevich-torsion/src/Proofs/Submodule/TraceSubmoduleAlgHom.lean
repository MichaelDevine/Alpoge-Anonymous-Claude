import Proofs.NumberField.NumberFieldPlaceMvpoly53
import Proofs.MvPolynomial.MvpolyPolyMatrixEq14

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs6212
open aux_sym_5167.V.AuxNs391 aux_sym_5167.V.AuxNs391.MvpolyPolyNs38
open Fintype (card)

theorem aux_lem_11574 : auxDef_3576 := by
  intro h_step_35907 F γ σ E _ _ _ _ _ _ _ _ _ s r 𝒮 c y z t₀ h_step_41793 Ω hz h_step_54887 h_step_3524 h_step_26873
  classical
  obtain ⟨β, hβ⟩ := h_step_35907 F E γ (Algebra.adjoin F (y : Set E)) Ω h_step_54887 h_step_3524
  set c' : γ → E := algebraMap F E ∘ c
  let aux_sym_6746 : Ω × Fin (card σ) → γ → E := fun p k => algebraMap F E (Algebra.trace F E ((p.1 : E) * z p.2 k))
  let f : Ω × Fin (card σ) → σ → E := fun p i => 𝒮.auxDef_7086 c' t₀ h_step_41793 (Sum.elim (aux_sym_6746 p) 0) (.inl i)
  have h_step_44231 : ∀ b, (fun i => 𝒮.auxDef_7086 c' t₀ h_step_41793 (Sum.elim (z b) 0) (.inl i)) ∈
      Submodule.span E (Set.range f) := by
    intro b
    have hzb : z b = ∑ ω : Ω, β ω • aux_sym_6746 (ω, b) := by
      rw [hβ (z b) fun k => Algebra.subset_adjoin (hz b k)]
      exact (Finset.sum_coe_sort Ω fun ω => β ω • fun k => algebraMap F E (Algebra.trace F E (ω * z b k))).symm
    have hsum : (fun i => 𝒮.auxDef_7086 c' t₀ h_step_41793 (Sum.elim (z b) 0) (.inl i)) = ∑ ω : Ω, β ω • f (ω, b) := by
      funext i
      rw [hzb, sum_lem_183]
      simp [f, Finset.sum_apply]
    rw [hsum]
    exact Submodule.sum_mem _ fun ω _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(ω, b), rfl⟩)
  obtain ⟨h_step_3170, h_step_47726⟩ := submodule_option_eq_of_finrank_lem (S := E) (m := card σ) (by simp) f
  refine ⟨fun b => (h_step_3170 b).map fun p => ((p.1 : E), p.2), ?_, ?_⟩
  · intro b p hp
    obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact q.1.2
  · rw [aux_iff_lem_1177] at h_step_26873 ⊢
    intro v
    refine SetLike.le_def.1 (sup_le_sup_left ?_ _) (h_step_26873 v)
    refine (Submodule.span_le.2 ?_).trans (h_step_47726.symm.trans ?_).le
    · rintro _ ⟨b, rfl⟩
      exact h_step_44231 b
    · congr 2
      funext b i
      dsimp only
      cases h_step_3170 b with
      | none =>
        simp only [Option.map_none, Option.elim_none, map_zero, Pi.zero_apply]
        exact (aux_eq_zero_lem_963 𝒮 c' t₀ h_step_41793 _).symm
      | some p => rfl

end aux_sym_5167.AuxNs105.AuxNs395.AuxNs6212

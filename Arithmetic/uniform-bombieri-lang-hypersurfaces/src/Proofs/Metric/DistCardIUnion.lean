import Proofs.General.AuxLemmas941

open Metric Set

namespace aux_sym_5167.aux_sym_7962.aux_sym_279

theorem aux_lem_1072 : continuousCompactDistDef := by
  intro n E _ p Q hp hQ
  have key : ∀ x : E, ∃ (e : OpenPartialHomeomorph E (AuxNs5459.AuxStruct22 n)) (r : ℝ),
      x ∈ e.source ∧ p = e ∧ 0 < r ∧ closedBall (p x) (2 * r) ⊆ e.target := by
    intro x
    obtain ⟨e, hx, rfl⟩ := hp x
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_target (e x) (e.map_source hx)
    refine ⟨e, ε / 3, hx, rfl, by positivity, ?_⟩
    exact (closedBall_subset_ball (by linarith)).trans hball
  choose e r hxe hpe hr hsub using key
  let W : E → Set E := fun x => (e x).source ∩ p ⁻¹' ball (p x) (r x)
  have h_step_51250 : ∀ x, IsOpen (W x) := fun x =>
    (e x).open_source.inter (hp.continuous.isOpen_preimage _ isOpen_ball)
  have hQW : Q ⊆ ⋃ x, W x := fun x _ =>
    mem_iUnion.2 ⟨x, hxe x, mem_preimage.2 (mem_ball_self (hr x))⟩
  obtain ⟨t, ht⟩ := hQ.elim_finite_subcover W h_step_51250 hQW
  let g : Fin t.card → E := fun γ => (t.equivFin.symm γ : E)
  refine ⟨t.card, fun γ => p (g γ), fun γ => r (g γ), fun γ => (e (g γ)).symm,
    fun γ => ⟨hr _, (e (g γ)).continuousOn_symm.mono (hsub _), fun ζ hζ => ?_⟩, fun x hx => ?_⟩
  · rw [hpe (g γ)]
    exact (e (g γ)).right_inv (hsub _ hζ)
  · obtain ⟨y, aux_sym_5826, hxy⟩ := mem_iUnion₂.1 (ht hx)
    refine ⟨t.equivFin ⟨y, aux_sym_5826⟩, ?_, ?_⟩
    · simpa only [g, Equiv.symm_apply_apply] using mem_preimage.1 hxy.2
    · simp only [g, Equiv.symm_apply_apply]
      rw [hpe y]
      exact (e y).left_inv hxy.1

end aux_sym_5167.aux_sym_7962.aux_sym_279

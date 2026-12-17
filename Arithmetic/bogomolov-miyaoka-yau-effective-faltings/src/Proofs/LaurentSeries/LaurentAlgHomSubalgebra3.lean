import Proofs.General.AuxLemmas744

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109

open scoped LaurentSeries

private theorem of_laurent_alg_hom_lem_13 {F E : Type} [Field F] [Field E] [Algebra F E] {g n : ℕ}
    {A : Subalgebra F F⸨X⸩} {χ : Fin n → A →ₐ[F] F} {v : AbsoluteValue E ℝ} {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (h : IsMarkedDisc2 g χ v ι μ) : AuxNs2932 g v ι μ := by
  refine ⟨h.1, h.2.1, fun k hk => ?_⟩
  obtain ⟨c, f, hf, ho, hl, aux_sym_6589, -⟩ := h.2.2 k hk
  exact ⟨f, hf ▸ (Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨c, rfl⟩), ho, hl, aux_sym_6589⟩

theorem aux_lem_30440 : auxDef_6833 := by
  intro g r ε B h F _ _ hr A S hA h_step_23599
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, hfin, hsum⟩ :=
    h F hr A Fin.elim0 S hA (fun i => i.elim0) fun w hw => by
      obtain ⟨ι, μ, O, B', hd, hO, hB, hs, aux_sym_4595⟩ := h_step_23599 w hw
      exact ⟨ι, μ, O, B', hd, hO, hB, hs, aux_sym_4595, fun i => i.elim0⟩
  exact ⟨E, inferInstance, inferInstance, inferInstance, μ, ν,
    fun v => (hμ v).imp fun _ => of_laurent_alg_hom_lem_13,
    fun v => (hν v).imp fun _ => of_laurent_alg_hom_lem_13, hfin, hsum⟩

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109

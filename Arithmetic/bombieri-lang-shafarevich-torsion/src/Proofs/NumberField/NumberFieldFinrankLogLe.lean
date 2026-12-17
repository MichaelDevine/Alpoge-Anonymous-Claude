import Proofs.NumberField.NumberFieldMatrixFinrank29

namespace AuxNs4304.AuxNs98

open AuxNs4536 NumberField Height

private theorem aux_sym_189 {K : aux_decl_563} [NumberField K] {A : AuxNs6036 K} {m} {X : A.AuxNs6103 m} {P q}
    (h : X.numberFieldTendstoNhdsDef P q) : 0 ≤ q :=
  have key (Q) : 0 ≤ X.aux_decl_136 Q := Real.sInf_nonneg fun _ ⟨_, _, e⟩ =>
    e ▸ div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  ge_of_tendsto' h fun _ => div_nonneg (add_nonneg (key _) (key _)) (by positivity)

private theorem aux_lem_20794 {g C C' : ℕ} {x : ℝ} {Ω : AuxNs1421 g} (h : numberFieldFinrankRingHomDef_10 Ω C (C * x)) (hC : C ≤ C') (hx : 0 ≤ x) :
    numberFieldFinrankRingHomDef_10 Ω C' (C' * x) := by
  obtain ⟨L, _, i, y, κ, a, b, c⟩ := h
  exact ⟨L, ‹_›, i, y, κ, a, b.trans hC, c.trans (by gcongr)⟩

theorem aux_lem_448 : auxDef_185 := fun c c' le => by
  refine ⟨fun h K _ A m X P q hq => ?_, fun h K _ A m X P q hq g₀ o => ?_, fun h K _ A m X P q hq g₀ o σ Λ hΛ => ?_,
    fun h K _ A m X P q hq g₀ o σ Λ hΛ => ?_⟩
  all_goals
    have q₀ := aux_sym_189 hq
    have hC := le A.aux_decl_432 (Module.finrank ℚ K)
  · exact (h K A m X P q hq).imp (.imp fun _ k => ⟨k.1, k.2.1.trans hC, k.2.2⟩) fun k => k.trans (by gcongr)
  · exact (h K A m X P q hq g₀ o).imp fun _ k => ⟨k.1, k.2.trans (by gcongr)⟩
  · obtain ⟨g, hg, Ω, k, k₀, hk, a, b⟩ := h K A m X P q hq g₀ o σ Λ hΛ
    exact ⟨g, hg, Ω, k, k₀, hk.trans hC, a, aux_lem_20794 b hC q₀⟩
  · have x₀ : 0 ≤ q + Real.log |(discr K : ℝ)| := add_nonneg q₀ (by
      rw [Real.log_abs]
      exact Real.log_intCast_nonneg _)
    obtain ⟨a, b⟩ := h K A m X P q hq g₀ o σ Λ hΛ
    exact ⟨a.imp fun _ k => ⟨k.1, aux_lem_20794 k.2 hC x₀⟩, fun Ω k => aux_lem_20794 (b Ω k) hC x₀⟩

end AuxNs4304.AuxNs98

import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open AbelianSetting NumberField Height

private theorem tensor_liouville_le_lem_6 {K : Ground} [NumberField K] {A : AbelianVariety K} {m} {X : A.WittSubspaceNs1084 m} {P q}
    (h : X.IsTendstoEqPred22 P q) : 0 ≤ q :=
  have key (Q) : 0 ≤ X.height_2 Q := Real.sInf_nonneg fun _ ⟨_, _, e⟩ =>
    e ▸ div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  ge_of_tendsto' h fun _ => div_nonneg (add_nonneg (key _) (key _)) (by positivity)

private theorem abelian_heights_prop_lem_460 {g C C' : ℕ} {x : ℝ} {Ω : Siegel g} (h : IsLogHeightFinrankExistsPred6 Ω C (C * x)) (hC : C ≤ C') (hx : 0 ≤ x) :
    IsLogHeightFinrankExistsPred6 Ω C' (C' * x) := by
  obtain ⟨L, _, i, y, κ, a, b, c⟩ := h
  exact ⟨L, ‹_›, i, y, κ, a, b.trans hC, c.trans (by gcongr)⟩

theorem abelian_heights_eq_lem_22 : IsAbelianHeightsLePred2 := fun c c' le => by
  refine ⟨fun h K _ A m X P q hq => ?_, fun h K _ A m X P q hq g₀ o => ?_, fun h K _ A m X P q hq g₀ o σ Λ hΛ => ?_,
    fun h K _ A m X P q hq g₀ o σ Λ hΛ => ?_⟩
  all_goals
    have q₀ := tensor_liouville_le_lem_6 hq
    have hC := le A.primeSpectrumDef_2 (Module.finrank ℚ K)
  · exact (h K A m X P q hq).imp (.imp fun _ k => ⟨k.1, k.2.1.trans hC, k.2.2⟩) fun k => k.trans (by gcongr)
  · exact (h K A m X P q hq g₀ o).imp fun _ k => ⟨k.1, k.2.trans (by gcongr)⟩
  · obtain ⟨g, hg, Ω, k, k₀, hk, a, b⟩ := h K A m X P q hq g₀ o σ Λ hΛ
    exact ⟨g, hg, Ω, k, k₀, hk.trans hC, a, abelian_heights_prop_lem_460 b hC q₀⟩
  · have x₀ : 0 ≤ q + Real.log |(discr K : ℝ)| := add_nonneg q₀ (by
      rw [Real.log_abs]
      exact Real.log_intCast_nonneg _)
    obtain ⟨a, b⟩ := h K A m X P q hq g₀ o σ Λ hΛ
    exact ⟨a.imp fun _ k => ⟨k.1, abelian_heights_prop_lem_460 k.2 hC x₀⟩, fun Ω k => abelian_heights_prop_lem_460 (b Ω k) hC x₀⟩

end CoreArithmeticNs2522.AbelianHeightsNs4

import Proofs.NumberField.NumberFieldPlaceMvpoly33

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs4486
open MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391
open aux_sym_5167.AuxNs108 (aux_sym_6738 aux_decl_136 matrixCardDef_9 AuxNs285)
open aux_sym_4157 (ht)
open Fintype (card)
open aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs5910 aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs5910.AuxNs35

private theorem aux_lem_15958 {τ τ' K : Type} [CommRing K] {g : ℕ} {w : τ → K} (f : τ' → τ) {v : K}
    (h : AuxNs6360 g (w ∘ f) v) : AuxNs6360 g w v := by
  obtain ⟨p, q, hp, hq, aux_sym_8036, heq⟩ := h
  refine ⟨rename f p, rename f q, AuxNs3435.aux_sym_10023 hp f, AuxNs3435.aux_sym_10023 hq f, ?_, ?_⟩
  · rwa [aeval_rename]
  · rwa [aeval_rename, aeval_rename]

theorem aux_lem_20192 (h₁ : cardDef_40) (h₂ : AuxNs3342) : numberFieldPlaceMvpolyDef_22 := by
  intro a G G' aux_sym_5024 F γ σ _ _ _ _ _ r g 𝓛 c₀ x V A ha h_step_31185 ρ hρ 𝒮 c t ϑ Λ₀ Λ htx h_step_40194 h_step_46987 hΛ hc hreg h_step_40667 hq h_step_44368
    z' hz' h_step_26873 h_step_5283
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hsize := aux_lem_23 aux_sym_5024 g (card γ) (card σ) r 𝓛.s h_step_40194.1 hs ha
  refine ⟨γ ⊕ (Fin (card σ) × γ), inferInstance, Sum.elim c fun p => z' p.1 p.2, card σ,
    fun b l => x l * 𝒮.auxDef_7086 c t ϑ (Sum.elim (z' b) 0) l, ?_, ?_, le_rfl, ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact hsize.2
  · rintro (k | ⟨b, k⟩)
    · exact hc k
    · exact (hz' b k).trans hΛ
  · intro b l
    set w : (γ ⊕ Fin (card σ) × γ) ⊕ (σ ⊕ Fin r) → F := Sum.elim (Sum.elim c fun p => z' p.1 p.2) x with hw
    have hφ : w ∘ Sum.elim (fun k => .inl (.inl k)) (fun j => .inr (.inl (𝓛.e j))) = Sum.elim c t := by
      funext k
      rcases k with k | j
      · rfl
      · simp [hw, htx]
    have aux_sym_4395 : AuxNs6360 (G g) w ϑ := by
      refine aux_lem_15958 (Sum.map Sum.inl id) ?_
      convert hq using 2
      funext k
      rcases k with k | j <;> rfl
    have hm := h₁ F γ σ _ 𝓛.s r 𝒮 c t ϑ (z' b) l w (G g) _ hφ (fun k => .inl (.inr (b, k))) rfl (.inr l)
      h_step_40194.2.1 h_step_40194.2.2.1 (h_step_40194.2.2.2.1 l) aux_sym_4395 hreg
    exact aux_sym_3880 hsize.1 hm
  · refine h₂ F γ σ r 𝓛 c₀ x V A h_step_31185 ρ hρ 𝒮 c t ϑ htx h_step_40667 h_step_44368 z' Λ (h_step_46987.trans hΛ) h_step_26873 fun b => ?_
    refine ⟨(h_step_5283 b).1, fun I v hI aux_sym_6589 l => ⟨((h_step_5283 b).2 I v hI aux_sym_6589 l).1, fun w hw => ?_⟩⟩
    exact (((h_step_5283 b).2 I v hI aux_sym_6589 l).2 w hw).trans (Real.exp_le_exp.mpr hΛ)

end aux_sym_5167.AuxNs105.AuxNs395.AuxNs4486

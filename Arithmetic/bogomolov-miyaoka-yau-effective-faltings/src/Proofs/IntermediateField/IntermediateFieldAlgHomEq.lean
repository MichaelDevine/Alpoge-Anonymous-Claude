import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7
import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom5

noncomputable section

namespace aux_sym_5167.AuxNs4562

open aux_sym_5167.V.aux_sym_956

theorem aux_eq_lem_12755 {L E : Type} [Field L] [Field E] [Algebra L E] {p p' : ℕ}
    (h : HasTrdeg2 L E p) (h' : HasTrdeg2 L E p') : p = p' := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨s', hs'⟩ := h'
  have := hs.cardinalMk_eq hs'
  simpa using this

theorem of_intermediate_field_lem_61 {L K : Type} [Field L] [Field K] [Algebra L K]
    {E : IntermediateField L K} {p : ℕ} {τ : Fin p → E}
    (h : AlgebraicIndependent L fun a => (τ a : K)) : AlgebraicIndependent L τ :=
  (AlgHom.algebraicIndependent_iff E.val Subtype.val_injective).mp h

theorem iff_of_intermediate_field_lem (hD : AuxNs134) (h_step_30675 : derivationAlgHomDef_35) (h_step_26610 : auxDef_6585)
    (h_step_50180 : intermediateFieldDef_7) (h_step_39657 : intermediateFieldDef_81) (aux_sym_9408 : intermediateFieldDef_43) (h_step_45446 : auxDef_13646)
    {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K) (Δ : AuxNs4000 X)
    (n : ℕ) (hΔ : auxDef_6863 Δ n) (E : IntermediateField L K) (p : ℕ) (hE : Nonempty (AuxNs400 L E))
    (hp : HasTrdeg2 L E p) : intermediateFieldDef_35 Δ E ↔ ∃ (m : ℕ) (τ : Fin p → E)
      (f : Fin (p + 1) → E), auxDef_14018 Δ n m (fun i => (τ i : K)) fun i => (f i : K) := by
  constructor
  · rintro ⟨-, p', h_step_30657, hp', h_step_34892⟩
    obtain rfl := aux_eq_lem_12755 hp hp'
    obtain ⟨Y, hY, h_step_27539⟩ := h_step_26610 L K X E hΔ.2.1 hE
    obtain ⟨m, ω, hω, aux_sym_7039⟩ := h_step_34892 Y hY
    obtain ⟨τ, hτ⟩ := hp
    have aux_sym_5406 := ((hD L E p).2.1 τ hτ).2 m
    choose f hf using fun i => aux_sym_5406 (ω i)
    have h_step_51069 : (fun i => aux_decl_196 L m τ (f i)) = ω := funext fun i => (hf i).symm
    refine ⟨m, τ, f, h_step_30657, (h_step_50180 L K E p m τ f hτ.1).1 (h_step_51069 ▸ hω), fun i b q hq => ?_⟩
    obtain ⟨z, ι, hz⟩ := hΔ.2.2.2 b q hq
    have hi : ennrealNnrealDef Y (intermediateFieldEnnrealNnrealDef X (ennrealNnrealISupDef Δ) E) (aux_decl_196 L m τ (f i)) := by
      rw [← hf i]; exact aux_sym_7039 i
    exact ⟨z, ι, hz, h_step_39657 L K X Δ n p m E Y τ (f i) b q z ι hΔ h_step_27539 hτ hi hq hz⟩
  · rintro ⟨m, τ, f, hf⟩
    have h_step_23817 := (h_step_45446 L K X Δ n p m _ _ hΔ).1 hf
    have hind : AlgebraicIndependent L τ :=
      of_intermediate_field_lem_61 (h_step_30675 L K X Δ p m _ _ h_step_23817).1
    exact ⟨hE, p, hf.1, hp, fun Y _ => ⟨m, fun i => aux_decl_196 L m τ (f i),
      (h_step_50180 L K E p m τ f hind).2 hf.2.1, aux_sym_9408 L K X Δ p m E Y τ f hp h_step_23817⟩⟩

theorem aux_lem_18930 : auxDef_8626 := by
  intro hD h_step_30675 h_step_26610 h_step_50180 h_step_39657 aux_sym_9408 h_step_55474 h_step_45446 L K _ _ _ _ X Δ n hΔ
  have two := iff_of_intermediate_field_lem hD h_step_30675 h_step_26610 h_step_50180 h_step_39657 aux_sym_9408 h_step_45446 X Δ n hΔ
  refine ⟨⟨fun hs => ?_, fun hno => ?_⟩, two⟩
  · rintro ⟨p, m, τ, f, hf⟩
    have h_step_23817 := (h_step_45446 L K X Δ n p m τ f hΔ).1 hf
    obtain ⟨E, τ₀, f₀, hE, hc, h_step_13602, hτ, hf₀⟩ := h_step_55474 L K X Δ p m τ f h_step_23817
    have e1 : (fun i => (τ₀ i : K)) = τ := funext hτ
    have e2 : (fun i => (f₀ i : K)) = f := funext hf₀
    refine hs E hc ((two E p hE ⟨τ₀, h_step_13602⟩).2 ⟨m, τ₀, f₀, ?_⟩)
    rw [e1, e2]
    exact hf
  · intro E _ hE
    obtain ⟨h_step_42058, p, -, hp, -⟩ := id hE
    obtain ⟨m, τ, f, h⟩ := (two E p h_step_42058 hp).1 hE
    exact hno ⟨p, m, _, _, h⟩

end aux_sym_5167.AuxNs4562

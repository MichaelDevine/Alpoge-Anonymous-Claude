import Proofs.NumberField.NumberFieldPlaceMvpoly33

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs4486
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391
open Fintype (card)

namespace AuxNs2017

theorem of_alg_hom_lem_25 {F Ω ι : Type} [Field F] [Field Ω] [Algebra F Ω] {e : ℕ} {t : ι → F}
    (h : aux_sym_6190 e (algebraMap F Ω ∘ t)) : aux_sym_6190 e t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, (algebraMap F Ω).injective ?_⟩
  rw [map_zero, ← aeval_algebraMap_apply]
  exact hz

theorem iff_of_mvpoly_lem_27 {γ β ι κ Ω : Type} [Field Ω] (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ ⊕ β → Ω) :
    AuxNs333.mvpolyAevalDef_79 (fun i => rename (Sum.map Sum.inl id) (Y i)) c ↔ AuxNs333.mvpolyAevalDef_79 Y (c ∘ Sum.inl) := by
  unfold AuxNs333.mvpolyAevalDef_79
  simp only [aeval_rename, Sum.elim_comp_map, Function.comp_id]

end AuxNs2017

open AuxNs2017 in
theorem aux_lem_26448 : AuxNs2017 := by
  intro hT a G G' aux_sym_5024 h_step_18235 h_step_20369 F γ σ ι κ _ _ _ _ _ _ _ s r g e 𝒮 ρ c ϑ x Y ha h_step_40194 aux_sym_1515 hreg h_step_40667 hι h_step_5484 hW
  have hG : ∀ b, b + 2 ≤ G b := aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs5910.aux_le_lem_2123 aux_sym_5024.1
  have h2 : G (G g) ≤ G (G (G g)) := (Nat.le_add_right _ 2).trans (hG _)
  obtain ⟨κ', _, V', h_step_7843, hV'⟩ := h_step_20369 γ σ s r (G g) 𝒮 ρ e ha h_step_40194
  have h_step_23577 : card (γ ⊕ Bool) ≤ G (G (G g)) := by
    have := h_step_40194.1
    simp only [Fintype.card_sum, Fintype.card_bool]
    have := hG (G g)
    omega
  have hT' := hT σ (γ ⊕ Bool) ι κ κ' (G (G (G g))) (G (G (G g))) V'
    (fun i => rename (Sum.map Sum.inl id) (Y i)) h_step_23577 hι
    (fun i => AuxNs3435.aux_sym_6714 h2 (h_step_7843 i))
    (fun i => AuxNs3435.aux_sym_10023 (h_step_5484 i) _) (by
      intro Ω _ _ _ t' c' hind hV
      have hc' : (Sum.elim (c' ∘ Sum.inl) fun b => cond b (c' (.inr true)) (c' (.inr false))) = c' := by
        funext k
        rcases k with k | b
        · rfl
        · cases b <;> rfl
      obtain ⟨hvalid, h_step_30317, aux_sym_8282⟩ := (hV' Ω t' (c' ∘ Sum.inl) (c' (.inr true))).1
        ⟨c' (.inr false), by rw [hc']; exact hV⟩
      obtain ⟨z, q, t₀, h_step_41793, hw⟩ := h_step_18235 γ σ Ω s r (G g) 𝒮 ρ e (c' ∘ Sum.inl) (t' ∘ e) (c' (.inr true))
        ha h_step_40194 hvalid h_step_30317 (by rw [aux_sym_8282]; exact hind)
      exact (iff_of_mvpoly_lem_27 Y c').2 (hW Ω (c' ∘ Sum.inl) z q t₀ h_step_41793 hw))
  obtain ⟨y₀, hy₀⟩ := (hV' F (x ∘ Sum.inl) c ϑ).2 ⟨aux_sym_1515, hreg, by
    show 𝒮.aux_sym_271 c (fun i => x (.inl (e i))) ϑ ∘ Sum.inl = x ∘ Sum.inl
    rw [h_step_40667]⟩
  suffices h : ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra F Ω],
      aux_sym_6190 (2 ^ G' g) (x ∘ Sum.inl) ∨ AuxNs333.mvpolyAevalDef_79 Y (algebraMap F Ω ∘ c) from
    h (AlgebraicClosure F)
  intro Ω _ _ _ _
  have aux_sym_6647 : ∀ i, aeval (Sum.elim (algebraMap F Ω ∘ (x ∘ Sum.inl))
      (algebraMap F Ω ∘ Sum.elim c fun b => cond b ϑ y₀)) (V' i) = 0 := by
    intro i
    rw [← Sum.comp_elim, aeval_algebraMap_apply, hy₀ i, map_zero]
  rcases hT' Ω _ _ aux_sym_6647 with h_step_36500 | h_step_2799
  · have hF := of_alg_hom_lem_25 h_step_36500
    have hle := aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs5910.aux_le_lem_10141 aux_sym_5024 g
    exact Or.inl (aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs5910.aux_lem_7501 hle hF)
  · have hY := (iff_of_mvpoly_lem_27 Y _).1 h_step_2799
    rw [Function.comp_assoc, Sum.elim_comp_inl] at hY
    exact Or.inr hY

end aux_sym_5167.AuxNs105.AuxNs395.AuxNs4486

import Proofs.Derivation.DerivationMatrixDet30

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical

theorem aux_sym_4768 : AuxNs1490 := by
  intro hb hc hw he k A B ι _ _ _ Y n aux_sym_10849 Γ π D e r q T T₀ T₁ T₂ α α₀ α₁ α₂ N τ hg h h₀ h₁ h₂ hT hα hτ
  obtain ⟨s, hs, aux_sym_398⟩ := he k A B ι Y n aux_sym_10849 Γ π D e r q T α N τ hg h hα hτ
  obtain ⟨D', N', b⟩ := h.aux_sym_2265
  obtain ⟨D₀, N₀, b₀⟩ := h₀.aux_sym_2265
  obtain ⟨D₁, N₁, b₁⟩ := h₁.aux_sym_2265
  obtain ⟨D₂, N₂, b₂⟩ := h₂.aux_sym_2265
  have up : ∀ {U E n'}, Y.AuxNs3906 U E n' → E ⊆ D' ∪ D₀ ∪ D₁ ∪ D₂ → n' ≤ N' + N₀ + N₁ + N₂ →
      Y.AuxNs3906 U (D' ∪ D₀ ∪ D₁ ∪ D₂) (N' + N₀ + N₁ + N₂) := fun u h1 h2 => ((hb k A B Y).2.2 _ _ _ u).1 _ _ h1 h2
  have c := up b (fun x hx => by simp [hx]) (by omega)
  have c₀ := up b₀ (fun x hx => by simp [hx]) (by omega)
  have c₁ := up b₁ (fun x hx => by simp [hx]) (by omega)
  have c₂ := up b₂ (fun x hx => by simp [hx]) (by omega)
  have e1 := (hc k A B Y s T T _ _ hs c c).1
  have e2 := (hc k A B Y s _ _ _ _ hs (((hb k A B Y).2.2 _ _ _ c₀).2.1 _ c₂)
    (((hb k A B Y).2.2 _ _ _ c).2.1 _ c₁)).1
  have aux_sym_7858 := hw k A B Y s n _ _ _ _ hs h₀ h₂
  have aux_sym_755 := hw k A B Y s n _ _ _ _ hs h h₁
  rw [← hT, e1] at e2
  push_cast at aux_sym_398 ⊢
  linear_combination 6 * e2 + aux_sym_7858 + aux_sym_755 - 6 * aux_sym_398

end aux_sym_5167.AuxNs6291.AuxNs253

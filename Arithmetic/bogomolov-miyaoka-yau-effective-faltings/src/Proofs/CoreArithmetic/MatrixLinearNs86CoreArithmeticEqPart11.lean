import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearStruct368

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical

theorem core_arithmetic_eq_lem_10720 : CombinatoricsGraphValNs := by
  intro hb hc hw he k A B ι _ _ _ Y n CombinatoricsGraphNs1088 Γ π D e r q T T₀ T₁ T₂ α α₀ α₁ α₂ N τ hg h h₀ h₁ h₂ hT hα hτ
  obtain ⟨s, hs, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := he k A B ι Y n CombinatoricsGraphNs1088 Γ π D e r q T α N τ hg h hα hτ
  obtain ⟨D', N', b⟩ := h.zmod_eq_of_measurable_lem_2
  obtain ⟨D₀, N₀, b₀⟩ := h₀.zmod_eq_of_measurable_lem_2
  obtain ⟨D₁, N₁, b₁⟩ := h₁.zmod_eq_of_measurable_lem_2
  obtain ⟨D₂, N₂, b₂⟩ := h₂.zmod_eq_of_measurable_lem_2
  have up : ∀ {U E n'}, Y.CoreArithmeticNs2290 U E n' → E ⊆ D' ∪ D₀ ∪ D₁ ∪ D₂ → n' ≤ N' + N₀ + N₁ + N₂ →
      Y.CoreArithmeticNs2290 U (D' ∪ D₀ ∪ D₁ ∪ D₂) (N' + N₀ + N₁ + N₂) := fun u h1 h2 => ((hb k A B Y).2.2 _ _ _ u).1 _ _ h1 h2
  have c := up b (fun x hx => by simp [hx]) (by omega)
  have c₀ := up b₀ (fun x hx => by simp [hx]) (by omega)
  have c₁ := up b₁ (fun x hx => by simp [hx]) (by omega)
  have c₂ := up b₂ (fun x hx => by simp [hx]) (by omega)
  have e1 := (hc k A B Y s T T _ _ hs c c).1
  have e2 := (hc k A B Y s _ _ _ _ hs (((hb k A B Y).2.2 _ _ _ c₀).2.1 _ c₂)
    (((hb k A B Y).2.2 _ _ _ c).2.1 _ c₁)).1
  have matrix_linear_eq_lem_9940 := hw k A B Y s n _ _ _ _ hs h₀ h₂
  have matrix_linear_eq_lem_662 := hw k A B Y s n _ _ _ _ hs h h₁
  rw [← hT, e1] at e2
  push_cast at matrix_linear_eq_of_mvpoly_poly_lem_12 ⊢
  linear_combination 6 * e2 + matrix_linear_eq_lem_9940 + matrix_linear_eq_lem_662 - 6 * matrix_linear_eq_of_mvpoly_poly_lem_12

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

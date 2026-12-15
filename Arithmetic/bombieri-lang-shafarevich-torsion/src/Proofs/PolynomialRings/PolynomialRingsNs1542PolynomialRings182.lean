import Proofs.WittSubspace.PolynomialRingsNs1542WittSubspaceEq

noncomputable section
namespace Arithmetic2.Variants.PointBounds.PolynomialRingsNs1542
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open Fintype (card)

namespace PolynomialRingsNs638

theorem polynomial_rings_prop_lem_182 {F Ω ι : Type} [Field F] [Field Ω] [Algebra F Ω] {e : ℕ} {t : ι → F}
    (h : Exceptional e (algebraMap F Ω ∘ t)) : Exceptional e t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, (algebraMap F Ω).injective ?_⟩
  rw [map_zero, ← aeval_algebraMap_apply]
  exact hz

theorem polynomial_rings_iff_of_mvpoly_poly_lem_100 {γ β ι κ Ω : Type} [Field Ω] (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ ⊕ β → Ω) :
    PolynomialRingsNs86.IsMvpolyPolyExistsPred234 (fun i => rename (Sum.map Sum.inl id) (Y i)) c ↔ PolynomialRingsNs86.IsMvpolyPolyExistsPred234 Y (c ∘ Sum.inl) := by
  unfold PolynomialRingsNs86.IsMvpolyPolyExistsPred234
  simp only [aeval_rename, Sum.elim_comp_map, Function.comp_id]

end PolynomialRingsNs638

open PolynomialRingsNs638 in
theorem polynomial_rings_le_lem_1552 : PolynomialRingsNs638 := by
  intro hT a G G' core_arithmetic_exists_lem_630 h_eq_hyp_3202 h_le_hyp_5670 F γ σ ι κ _ _ _ _ _ _ _ s r g e 𝒮 ρ c ϑ x Y ha h_step_hyp_45532 zmodDef_48 hreg h_step_hyp_46074 hι h_le_hyp_1480 hW
  have hG : ∀ b, b + 2 ≤ G b := Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.AbelianHeightsNs502.witt_subspace_le_lem_236 core_arithmetic_exists_lem_630.1
  have h2 : G (G g) ≤ G (G (G g)) := (Nat.le_add_right _ 2).trans (hG _)
  obtain ⟨κ', _, V', h_step_hyp_8916, hV'⟩ := h_le_hyp_5670 γ σ s r (G g) 𝒮 ρ e ha h_step_hyp_45532
  have h_step_hyp_26646 : card (γ ⊕ Bool) ≤ G (G (G g)) := by
    have := h_step_hyp_45532.1
    simp only [Fintype.card_sum, Fintype.card_bool]
    have := hG (G g)
    omega
  have hT' := hT σ (γ ⊕ Bool) ι κ κ' (G (G (G g))) (G (G (G g))) V'
    (fun i => rename (Sum.map Sum.inl id) (Y i)) h_step_hyp_26646 hι
    (fun i => CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 h2 (h_step_hyp_8916 i))
    (fun i => CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 (h_le_hyp_1480 i) _) (by
      intro Ω _ _ _ t' c' hind hV
      have hc' : (Sum.elim (c' ∘ Sum.inl) fun b => cond b (c' (.inr true)) (c' (.inr false))) = c' := by
        funext k
        rcases k with k | b
        · rfl
        · cases b <;> rfl
      obtain ⟨hvalid, h_step_hyp_34394, matrix_linear_eq_lem_10524⟩ := (hV' Ω t' (c' ∘ Sum.inl) (c' (.inr true))).1
        ⟨c' (.inr false), by rw [hc']; exact hV⟩
      obtain ⟨z, q, t₀, h_step_hyp_47282, hw⟩ := h_eq_hyp_3202 γ σ Ω s r (G g) 𝒮 ρ e (c' ∘ Sum.inl) (t' ∘ e) (c' (.inr true))
        ha h_step_hyp_45532 hvalid h_step_hyp_34394 (by rw [matrix_linear_eq_lem_10524]; exact hind)
      exact (polynomial_rings_iff_of_mvpoly_poly_lem_100 Y c').2 (hW Ω (c' ∘ Sum.inl) z q t₀ h_step_hyp_47282 hw))
  obtain ⟨y₀, hy₀⟩ := (hV' F (x ∘ Sum.inl) c ϑ).2 ⟨zmodDef_48, hreg, by
    show 𝒮.artinGaloisDef_50 c (fun i => x (.inl (e i))) ϑ ∘ Sum.inl = x ∘ Sum.inl
    rw [h_step_hyp_46074]⟩
  suffices h : ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra F Ω],
      Exceptional (2 ^ G' g) (x ∘ Sum.inl) ∨ PolynomialRingsNs86.IsMvpolyPolyExistsPred234 Y (algebraMap F Ω ∘ c) from
    h (AlgebraicClosure F)
  intro Ω _ _ _ _
  have witt_subspace_eq_zero_lem_174 : ∀ i, aeval (Sum.elim (algebraMap F Ω ∘ (x ∘ Sum.inl))
      (algebraMap F Ω ∘ Sum.elim c fun b => cond b ϑ y₀)) (V' i) = 0 := by
    intro i
    rw [← Sum.comp_elim, aeval_algebraMap_apply, hy₀ i, map_zero]
  rcases hT' Ω _ _ witt_subspace_eq_zero_lem_174 with h_step_hyp_41356 | h_exists_hyp_20
  · have hF := polynomial_rings_prop_lem_182 h_step_hyp_41356
    have hle := Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.AbelianHeightsNs502.abelian_heights_le_lem_1128 core_arithmetic_exists_lem_630 g
    exact Or.inl (Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.AbelianHeightsNs502.abelian_heights_prop_lem_178 hle hF)
  · have hY := (polynomial_rings_iff_of_mvpoly_poly_lem_100 Y _).1 h_exists_hyp_20
    rw [Function.comp_assoc, Sum.elim_comp_inl] at hY
    exact Or.inr hY

end Arithmetic2.Variants.PointBounds.PolynomialRingsNs1542

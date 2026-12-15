import Proofs.WittSubspace.PolynomialRingsNs1542WittSubspaceEq

noncomputable section
namespace Arithmetic2.Variants.PointBounds.PolynomialRingsNs1542
open MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.RelativeForm (ArtinGaloisNs1958 height_2 MatrixMatrixStruct2 PolynomialRingsNs74)
open AbcStatement (ht)
open Fintype (card)
open Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.AbelianHeightsNs502 Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.AbelianHeightsNs502.PolynomialRingsNs12

private theorem polynomial_rings_prop_lem_996 {τ τ' K : Type} [CommRing K] {g : ℕ} {w : τ → K} (f : τ' → τ) {v : K}
    (h : QuotOfSize g (w ∘ f) v) : QuotOfSize g w v := by
  obtain ⟨p, q, hp, hq, coeff_ne_zero_of_val_lem, heq⟩ := h
  refine ⟨rename f p, rename f q, CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 hp f, CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 hq f, ?_, ?_⟩
  · rwa [aeval_rename]
  · rwa [aeval_rename, aeval_rename]

theorem polynomial_rings_le_lem_1200 (h₁ : IsWittSubspaceEqPred458) (h₂ : WittSubspaceNs554) : IsMvpolyPolyMatrixLePred4 := by
  intro a G G' core_arithmetic_exists_lem_630 F γ σ _ _ _ _ _ r g 𝓛 c₀ x V A ha h_le_hyp_8720 ρ hρ 𝒮 c t ϑ Λ₀ Λ htx h_step_hyp_45532 h_le_hyp_13046 hΛ hc hreg h_step_hyp_46074 hq h_step_hyp_50130
    z' hz' h_mem_hyp_2074 h_step_hyp_6050
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hsize := matrix_linear_le_lem_2 core_arithmetic_exists_lem_630 g (card γ) (card σ) r 𝓛.s h_step_hyp_45532.1 hs ha
  refine ⟨γ ⊕ (Fin (card σ) × γ), inferInstance, Sum.elim c fun p => z' p.1 p.2, card σ,
    fun b l => x l * 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (z' b) 0) l, ?_, ?_, le_rfl, ?_, ?_⟩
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
    have val_fld_2606 : QuotOfSize (G g) w ϑ := by
      refine polynomial_rings_prop_lem_996 (Sum.map Sum.inl id) ?_
      convert hq using 2
      funext k
      rcases k with k | j <;> rfl
    have hm := h₁ F γ σ _ 𝓛.s r 𝒮 c t ϑ (z' b) l w (G g) _ hφ (fun k => .inl (.inr (b, k))) rfl (.inr l)
      h_step_hyp_45532.2.1 h_step_hyp_45532.2.2.1 (h_step_hyp_45532.2.2.2.1 l) val_fld_2606 hreg
    exact artin_galois_prop_lem_1126 hsize.1 hm
  · refine h₂ F γ σ r 𝓛 c₀ x V A h_le_hyp_8720 ρ hρ 𝒮 c t ϑ htx h_step_hyp_46074 h_step_hyp_50130 z' Λ (h_le_hyp_13046.trans hΛ) h_mem_hyp_2074 fun b => ?_
    refine ⟨(h_step_hyp_6050 b).1, fun I v hI core_arithmetic_eq_lem_15176 l => ⟨((h_step_hyp_6050 b).2 I v hI core_arithmetic_eq_lem_15176 l).1, fun w hw => ?_⟩⟩
    exact (((h_step_hyp_6050 b).2 I v hI core_arithmetic_eq_lem_15176 l).2 w hw).trans (Real.exp_le_exp.mpr hΛ)

end Arithmetic2.Variants.PointBounds.PolynomialRingsNs1542

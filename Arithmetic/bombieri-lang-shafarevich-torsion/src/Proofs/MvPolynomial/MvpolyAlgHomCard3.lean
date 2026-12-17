import Proofs.NumberField.NumberFieldPlaceMvpoly5
import Proofs.MvPolynomial.MvpolyPolyMatrixEq20

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs3566
open Fintype (card)

theorem aux_lem_1566 : algHomCardDef_2 := by
  intro K γ σ _ _ _ _ _ s r 𝒮 c t ϑ ξ z ⟨hT, aux_sym_2099, hreg, _⟩ ⟨E, _, _, t₀, h_step_41793, h_step_5172, h_step_37728⟩
  set aux_sym_5078 : γ ⊕ (Fin (card σ) × γ) → ℚ := Sum.elim c fun p => (z p.1 p.2 : ℚ) with h_step_36346
  have aux_sym_5060 : ∀ (F : Type) [Field F] [CharZero F], algebraMap ℚ F ∘ aux_sym_5078 =
      Sum.elim (algebraMap ℚ F ∘ c) fun p : Fin (card σ) × γ => (z p.1 p.2 : F) := by
    intro F _ _
    rw [h_step_36346, Sum.comp_elim]
    congr 1
    funext p
    simp
  obtain ⟨J, aux_sym_5952⟩ := (aux_iff_lem_1177 𝒮 h_step_5172 _).1 h_step_37728
  have hE : mvpolyPolyEvalDef_14 (algebraMap ℚ E ∘ aux_sym_5078) t₀ h_step_41793 (aux_sym_10784 𝒮 J) ≠ 0 := by
    rw [aux_sym_5060 E]
    exact (det_eq_lem_12 𝒮 _ (fun b k => (z b k : E)) t₀ h_step_41793 J).trans_ne aux_sym_5952
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have h_step_49586 : mvpolyPolyEvalDef_14 (algebraMap ℚ K ∘ aux_sym_5078) t ϑ W' = 0 := by
    rw [aux_sym_5060 K, eq_of_mvpoly_poly_lem_43]
    exact hreg.1
  have h_step_45272 : AuxNs6735.mvpolyPolyCoeffDef (algebraMap ℚ K ∘ aux_sym_5078) t ϑ W' := by
    rw [aux_sym_5060 K]
    exact of_mvpoly_poly_lem_66 z 𝒮.monic aux_sym_2099
  have h_step_25124 : mvpolyPolyEvalDef_14 (algebraMap ℚ E ∘ aux_sym_5078) t₀ h_step_41793 W' = 0 := by
    rw [aux_sym_5060 E, eq_of_mvpoly_poly_lem_43]
    exact h_step_5172.1
  have hK := alg_hom_ne_zero_of_mvpoly_poly_lem_2 aux_sym_5078 (aux_sym_10784 𝒮 J) (𝒮.monic.map _) hT h_step_49586 h_step_45272 h_step_25124 hE
  rw [aux_sym_5060 K] at hK
  exact (aux_iff_lem_1177 𝒮 hreg _).2 ⟨J, (det_eq_lem_12 𝒮 _ (fun b k => (z b k : K)) t ϑ J).symm.trans_ne hK⟩

end aux_sym_5167.V.AuxNs1303

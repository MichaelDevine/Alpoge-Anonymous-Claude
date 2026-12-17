import Proofs.NumberField.NumberFieldMvpolyPoly15
import Proofs.MvPolynomial.MvpolyPolyMatrixEq20

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
open MvPolynomial NumberField aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.V.AuxNs391.AuxNs4013
open aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs3566
open Fintype (card)

theorem aux_lem_16111 : auxDef_9053 := by
  intro h_step_13826 a G hG hnorm F γ σ _ _ _ _ _ s r g 𝒮 ρ c t ϑ H K _ _ T Θ hcard hsize hH hc hreg hT aux_sym_5102 aux_sym_2099 E _ _ z
    t₀ h_step_41793 h hz h_step_5172 h_step_37728
  set d : Fin (card σ) × γ → F := fun p => z p.1 p.2
  set cF : γ ⊕ (Fin (card σ) × γ) → F := Sum.elim c d with hcF
  have aux_sym_5060 : ∀ (S : Type) [CommRing S] [Algebra F S], algebraMap F S ∘ cF =
      Sum.elim (algebraMap F S ∘ c) fun p : Fin (card σ) × γ => algebraMap F S (z p.1 p.2) := by
    intro S _ _
    rw [hcF, Sum.comp_elim]
    rfl
  obtain ⟨J, aux_sym_5952⟩ := (aux_iff_lem_1177 𝒮 h_step_5172 _).1 h_step_37728
  have hE : mvpolyPolyEvalDef_14 (algebraMap F E ∘ cF) t₀ h_step_41793 (aux_sym_10784 𝒮 J) ≠ 0 := by
    rw [aux_sym_5060 E]
    exact (det_eq_lem_12 𝒮 _ (fun b k => algebraMap F E (z b k)) t₀ h_step_41793 J).trans_ne aux_sym_5952
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have h_step_49586 : mvpolyPolyEvalDef_14 (algebraMap F K ∘ cF) T Θ W' = 0 := by
    rw [aux_sym_5060 K, eq_of_mvpoly_poly_lem_43]
    exact aux_sym_5102
  have h_step_45272 : AuxNs6735.mvpolyPolyCoeffDef (algebraMap F K ∘ cF) T Θ W' := aux_sym_2099 _ d
  have h_step_25124 : mvpolyPolyEvalDef_14 (algebraMap F E ∘ cF) t₀ h_step_41793 W' = 0 := by
    rw [aux_sym_5060 E, eq_of_mvpoly_poly_lem_43]
    exact h_step_5172.1
  have hK : mvpolyPolyEvalDef_14 (algebraMap F K ∘ cF) T Θ (aux_sym_10784 𝒮 J) ≠ 0 := fun h0 =>
    hE (h_step_13826 F _ (Fin s) K E cF T Θ W' (aux_sym_10784 𝒮 J) hT (𝒮.monic.map _) h_step_45272 h_step_49586 h0 t₀ h_step_41793 h_step_25124)
  have h_step_19720 := aux_le_lem_7571 (g := g) (show card σ ≤ a by omega)
  have h_step_2695 := hG.2 g
  have hγ := hsize.1
  have h_step_10068 : card (γ ⊕ (Fin (card σ) × γ)) ≤ G g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul_left (card σ) hγ
    omega
  have h_step_39649 : AuxNs4315 (G g) W' := of_mvpoly_poly_lem_7 (by nlinarith) (of_mvpoly_poly_lem_100 _ hsize.2.1)
  have hfb : AuxNs4315 (G g) (aux_sym_10784 𝒮 J) := of_mvpoly_poly_lem_7 (by omega) (card_of_mvpoly_lem 𝒮 hsize J)
  have h_step_47210 : 1 ≤ H + |h| := by linarith [abs_nonneg h]
  have hc' : ∀ k, ht (cF k) ≤ H + |h| := by
    rintro (k | p)
    · exact (hc k).trans (by linarith [abs_nonneg h])
    · exact (hz p.1 p.2).trans (by linarith [le_abs_self h])
  have h_step_25255 : mvpolyPolyEvalDef_14 cF t ϑ W' = 0 := by
    rw [hcF, eq_of_mvpoly_poly_lem_43]
    exact hreg.1
  rcases hnorm F _ s (G g) W' (aux_sym_10784 𝒮 J) cF (H + |h|) K T Θ t ϑ h_step_10068 (𝒮.monic.map _) h_step_39649 hfb h_step_47210 hc' hT h_step_49586
    h_step_45272 hK h_step_25255 with hrel | aux_sym_8036
  · left
    rwa [← Function.iterate_succ_apply G 3 g] at hrel
  · right
    exact (aux_iff_lem_1177 𝒮 hreg _).2 ⟨J, (det_eq_lem_12 𝒮 c z t ϑ J).symm.trans_ne aux_sym_8036⟩

end aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676

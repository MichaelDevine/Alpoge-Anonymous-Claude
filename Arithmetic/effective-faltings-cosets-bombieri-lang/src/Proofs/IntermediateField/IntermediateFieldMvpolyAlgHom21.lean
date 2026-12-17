module
public import Proofs.MvPolynomial.MvpolyPolyRingHomExists
public import Proofs.IntermediateField.IntermediateFieldMvpolyLocalization6
public import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal25
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly95

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs4688 AuxNs3590

theorem aux_lem_20730 : AuxNs4688 := by
  intro G G' aux_sym_5952 hT h_step_15831 S g θ hS K₀ _ _ _ _ Z h_step_41578 ζ T₀ aux_sym_5944 h_step_18853 L _ _ _ _ δ o b T hδ
  classical
  have hG : aux_sym_8606 G := aux_sym_5952.1
  have hba : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (Set.range fun t : T => b t)) (b l) :=
    fun l => aux_sym_6781 hδ.2.2.1 (hδ.2.2.2 l)
  obtain ⟨Ω, _, _, _, _, _, i₀, i₁, aux_sym_10735, t, hxh, hxo, h_step_7928, h_step_48369, h_step_55072, hcard, h_step_41242, hva, hyi⟩ :=
    intermediate_field_alg_hom_le_lem S Z h_step_41578 ζ T₀ aux_sym_5944.1 aux_sym_5944.2.1 aux_sym_5944.2.2.1 aux_sym_5944.2.2.2 h_step_18853 δ o b T hδ.1 hδ.2.1 hδ.2.2.1
  obtain ⟨C, _, _, _, _, _, _, _, κ, aux_sym_5653, R, hκ, h_step_43452, hRb, h_step_24145, hR, hka, h_step_12524⟩ :=
    aux_lem_31119 S hG hT h_step_15831 hS Z h_step_41578 ζ T₀ aux_sym_5944 δ o b T hδ i₀ i₁ aux_sym_10735 t hxh hxo h_step_7928 h_step_48369 h_step_55072 h_step_41242 hva hyi
  have hxi : AlgebraicIndependent S.E fun s : T₀ => aux_sym_10735 s := h_step_41242.comp Sum.inl Sum.inl_injective
  have h_step_24792 : (T₀ \ t).card + T.card ≤ T₀.card := by
    rw [Finset.card_sdiff_of_subset h_step_55072]
    have := Finset.card_le_card h_step_55072
    omega
  have hgen : ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
      (X : S.G.AuxStruct13 M), (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
        S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).AuxNs3351 S.E X := by
    intro M _ _ _ _ X
    have h1 := (AuxStruct13.mvpoly_aeval_iff_lem_9 (E := S.E) hxh aux_sym_5944.2.1 hxo aux_sym_5944.1.2.1).2 h_step_48369
    exact h1.trans (aux_lem_4060 S h_step_18853 M X)
  have hle : G^[40] g ≤ G' g := (AuxNs156.lift (i := 0) aux_sym_5952).le le_rfl (by norm_num)
  refine ⟨R, C, inferInstance, inferInstance, inferInstance, κ,
    fun l => ⟨⟨(hRb l).1.trans hle, fun k => ((hRb l).2 k).mono hle⟩, h_step_24145 l⟩, ?_⟩
  intro M _ _ _ _ X x hX h_step_8473
  refine ⟨fun η y hκη h_step_47612 hη hyo l => ?_, fun hM hlead => ?_⟩
  · have aux_sym_2720 := alg_hom_of_intermediate_field_finset_lem S δ b T hδ.2.1 hba _ h_step_41578 aux_sym_10735 hxh hxo T₀ hxi κ aux_sym_5653 hκ h_step_43452 t hka h_step_24792
      h_step_12524 M X x hX h_step_8473 η y hκη h_step_47612 hη hyo
    obtain ⟨Q, hQ⟩ : ∃ Q, optionEquivLeft ℤ (Fin (S.r + 1)) Q = R l := ⟨_, AlgEquiv.apply_symm_apply _ _⟩
    let f : Option (Fin (S.r + 1)) → Fin (S.r + 1) ⊕ Fin (S.r + 1) := fun o => o.elim (Sum.inr l) Sum.inl
    have aux_sym_398 : ∀ {K : Type} [CommRing K] (v w : Fin (S.r + 1) → K),
        (R l).eval₂ (aeval v).toRingHom (w l) = aeval (Sum.elim v w) (rename f Q) := by
      intro K _ v w
      have e : (fun o : Option (Fin (S.r + 1)) => o.elim (w l) v) = Sum.elim v w ∘ f := by
        funext o
        cases o <;> rfl
      rw [← hQ, aeval_eval_of_mvpoly_lem_8, aeval_rename, e]
    have h0 := aux_sym_2720 (MvPolynomial.map (algebraMap ℤ S.E) (rename f Q))
      (by rw [aeval_map_algebraMap, ← aux_sym_398]; exact hR l)
    rw [aeval_map_algebraMap, ← aux_sym_398] at h0
    exact h0
  · exact eq_of_mvpoly_poly_lem_19 S δ _ h_step_41578 aux_sym_10735 hxh hxo aux_sym_5944.1.1 hgen κ aux_sym_5653 hκ h_step_43452 R hR h_step_12524 M X x hX h_step_8473 hlead

end AuxNs3019.AuxNs3294

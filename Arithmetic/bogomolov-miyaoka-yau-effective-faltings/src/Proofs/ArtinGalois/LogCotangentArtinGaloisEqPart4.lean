module
public import Proofs.PolynomialRings.ArtinGaloisNs2158ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs2158ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs2158PolynomialRings248
public import Proofs.ArtinGalois.ArtinGaloisNs2158ArtinGalois1388

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic2.V.EffectiveForm ArtinGaloisNs2158 PolynomialRingsNs1216

theorem artin_galois_eq_lem_6512 : ArtinGaloisNs2158 := by
  intro G G' matrix_eq_zero_lem_168 hT h_eq_hyp_2758 S g θ hS K₀ _ _ _ _ Z h_eq_hyp_7248 ζ T₀ IsConvexMeasureExistsPred82 h_step_hyp_21332 L _ _ _ _ δ o b T hδ
  classical
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  have hba : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (Set.range fun t : T => b t)) (b l) :=
    fun l => artin_galois_prop_lem_1890 hδ.2.2.1 (hδ.2.2.2 l)
  obtain ⟨Ω, _, _, _, _, _, i₀, i₁, wittSubspaceDef_1026, t, hxh, hxo, h_step_hyp_9010, h_step_hyp_54612, h_subset_hyp_256, hcard, h_eq_hyp_7176, hva, hyi⟩ :=
    artin_galois_prop_lem_2792 S Z h_eq_hyp_7248 ζ T₀ IsConvexMeasureExistsPred82.1 IsConvexMeasureExistsPred82.2.1 IsConvexMeasureExistsPred82.2.2.1 IsConvexMeasureExistsPred82.2.2.2 h_step_hyp_21332 δ o b T hδ.1 hδ.2.1 hδ.2.2.1
  obtain ⟨C, _, _, _, _, _, _, _, κ, IsNormNormLePred, R, hκ, h_step_hyp_49120, hRb, h_step_hyp_27298, hR, hka, h_step_hyp_14206⟩ :=
    polynomial_rings_exists_lem_798 S hG hT h_eq_hyp_2758 hS Z h_eq_hyp_7248 ζ T₀ IsConvexMeasureExistsPred82 δ o b T hδ i₀ i₁ wittSubspaceDef_1026 t hxh hxo h_step_hyp_9010 h_step_hyp_54612 h_subset_hyp_256 h_eq_hyp_7176 hva hyi
  have hxi : AlgebraicIndependent S.E fun s : T₀ => wittSubspaceDef_1026 s := h_eq_hyp_7176.comp Sum.inl Sum.inl_injective
  have h_card_le_hyp_198 : (T₀ \ t).card + T.card ≤ T₀.card := by
    rw [Finset.card_sdiff_of_subset h_subset_hyp_256]
    have := Finset.card_le_card h_subset_hyp_256
    omega
  have hgen : ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
      (X : S.G.CoreArithmeticNs62 M), (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
        S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).Specialises S.E X := by
    intro M _ _ _ _ X
    have h1 := (CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 (E := S.E) hxh IsConvexMeasureExistsPred82.2.1 hxo IsConvexMeasureExistsPred82.1.2.1).2 h_step_hyp_54612
    exact h1.trans (polynomial_rings_prop_lem_248 S h_step_hyp_21332 M X)
  have hle : G^[40] g ≤ G' g := (CoreArithmeticNs78.lift (i := 0) matrix_eq_zero_lem_168).le le_rfl (by norm_num)
  refine ⟨R, C, inferInstance, inferInstance, inferInstance, κ,
    fun l => ⟨⟨(hRb l).1.trans hle, fun k => ((hRb l).2 k).mono hle⟩, h_step_hyp_27298 l⟩, ?_⟩
  intro M _ _ _ _ X x hX h_step_hyp_9638
  refine ⟨fun η y hκη h_step_hyp_53792 hη hyo l => ?_, fun hM hlead => ?_⟩
  · have mvpoly_poly_submodule_exists_lem_6 := artin_galois_prop_lem_2188 S δ b T hδ.2.1 hba _ h_eq_hyp_7248 wittSubspaceDef_1026 hxh hxo T₀ hxi κ IsNormNormLePred hκ h_step_hyp_49120 t hka h_card_le_hyp_198
      h_step_hyp_14206 M X x hX h_step_hyp_9638 η y hκη h_step_hyp_53792 hη hyo
    obtain ⟨Q, hQ⟩ : ∃ Q, optionEquivLeft ℤ (Fin (S.r + 1)) Q = R l := ⟨_, AlgEquiv.apply_symm_apply _ _⟩
    let f : Option (Fin (S.r + 1)) → Fin (S.r + 1) ⊕ Fin (S.r + 1) := fun o => o.elim (Sum.inr l) Sum.inl
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ {K : Type} [CommRing K] (v w : Fin (S.r + 1) → K),
        (R l).eval₂ (aeval v).toRingHom (w l) = aeval (Sum.elim v w) (rename f Q) := by
      intro K _ v w
      have e : (fun o : Option (Fin (S.r + 1)) => o.elim (w l) v) = Sum.elim v w ∘ f := by
        funext o
        cases o <;> rfl
      rw [← hQ, polynomial_rings_eq_of_mvpoly_poly_lem_666, aeval_rename, e]
    have h0 := mvpoly_poly_submodule_exists_lem_6 (MvPolynomial.map (algebraMap ℤ S.E) (rename f Q))
      (by rw [aeval_map_algebraMap, ← matrix_linear_eq_of_mvpoly_poly_lem_12]; exact hR l)
    rw [aeval_map_algebraMap, ← matrix_linear_eq_of_mvpoly_poly_lem_12] at h0
    exact h0
  · exact polynomial_rings_prop_of_poly_lem_10 S δ _ h_eq_hyp_7248 wittSubspaceDef_1026 hxh hxo IsConvexMeasureExistsPred82.1.1 hgen κ IsNormNormLePred hκ h_step_hyp_49120 R hR h_step_hyp_14206 M X x hX h_step_hyp_9638 hlead

end Corollaries.LogCotangent

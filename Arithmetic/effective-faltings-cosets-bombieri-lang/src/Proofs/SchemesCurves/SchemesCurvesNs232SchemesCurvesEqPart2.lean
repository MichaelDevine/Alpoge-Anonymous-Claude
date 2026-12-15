import Proofs.SchemesCurves.SchemesCurvesNs232MvpolyPolyExists

namespace AbelianSetting.SchemesCurvesNs232

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial Corollaries.LogCotangent

theorem schemes_curves_eq_lem_808 : IsSchemesCurvesEqPred66 := by
  intro ext embeds h_step_hyp_54650 artin_galois_iff_of_mvpoly_poly_lem_72 K _ G
  obtain ⟨r, n, ρ, T, X, ψ, hρ, h_step_hyp_260, hψ⟩ := ext K G
  obtain ⟨r', n', ρ', T', φ, o, e, ω, h, h_le_hyp_10960, hφ, h0, hΛ, h_step_hyp_9872⟩ := embeds K r (Fin n) ρ hρ T h_step_hyp_260 G.t X
  obtain ⟨H, span, closed, hH⟩ := h_step_hyp_54650 K r' (Fin n') ρ' h_le_hyp_10960 T' o e h0 ω h hΛ h_step_hyp_9872
  let ψ' : ∀ (R : Type) [CommRing R] [Algebra K R],
      T'.ArtinGaloisNs1088 R ≃+ Additive (Over.mk (specMap (algebraMap K R)) ⟶ G.X) := fun R _ _ => (φ R).symm.trans (ψ R)
  have hψ' : ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T'.ArtinGaloisNs1088 R),
      (ψ' S (T'.map f P)).toMul.left = specMap (f : R →+* S) ≫ (ψ' R P).toMul.left := by
    intro R S _ _ _ _ f P
    obtain ⟨Q, rfl⟩ := (φ R).surjective P
    simp only [ψ', AddEquiv.trans_apply]
    rw [← hφ, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    exact hψ R S f Q
  obtain ⟨⟨c, hc, h_step_hyp_46074⟩, h_eq_hyp_4572⟩ := artin_galois_iff_of_mvpoly_poly_lem_72 K G r' (Fin n') ρ' T' ψ' hψ'
  obtain ⟨eL, h_mem_hyp_3708⟩ := hH Algebraic2
  refine ⟨r', n', c, ρ', ω, H, (ψ' Algebraic2).symm.trans eL, h_le_hyp_10960, span, closed,
    fun o => (hΛ o).trans (hc o).symm, fun P y => ?_, fun X hX => ?_⟩
  · rw [AddEquiv.trans_apply, h_mem_hyp_3708, h_step_hyp_46074, AddEquiv.apply_symm_apply]
    rfl
  · obtain ⟨n'', σ, h_le_hyp_13238, hσ⟩ := h_eq_hyp_4572 X hX
    refine ⟨n'', σ, h_le_hyp_13238, fun P => ?_⟩
    have hQ := (h_mem_hyp_3708 ((ψ' Algebraic2).symm (.ofMul P)) _).1
      ⟨(eL ((ψ' Algebraic2).symm (.ofMul P))).1.rep_nonzero, (eL ((ψ' Algebraic2).symm (.ofMul P))).1.mk_rep⟩
    have key := hσ _ _ hQ
    rw [AddEquiv.apply_symm_apply] at key
    exact key

end AbelianSetting.SchemesCurvesNs232

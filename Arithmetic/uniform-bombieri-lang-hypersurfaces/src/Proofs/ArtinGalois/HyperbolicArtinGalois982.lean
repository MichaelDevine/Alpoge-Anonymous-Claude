import Proofs.ArtinGalois.HyperbolicMvpolyPolyAbs
import Proofs.PolynomialRings.HyperbolicPolynomialRingsMvpoly

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic

namespace ArtinGaloisNs242

theorem artin_galois_prop_lem_982 (k F : Type) [Field k] [CharZero k] [Field F] [CharZero F]
    [Algebra k F] [FiniteDimensional k F] (hk : (⊤ : IntermediateField ℚ k).FG) :
    (⊤ : IntermediateField ℚ F).FG := by
  rw [IntermediateField.fg_top_iff] at hk ⊢
  exact Algebra.EssFiniteType.comp ℚ k F

theorem Chain2.mono {N : ℕ} {S T : Set (Space2 N)} (hST : S ⊆ T) {L : ℝ} {p q : Space2 N}
    (h : Chain2 S L p q) : Chain2 T L p q := by
  induction h with
  | refl p c hc => exact Chain2.refl p c hc
  | step L p X a c hX h_mem_hyp_1612 ha hc _ ih =>
    exact Chain2.step L p X a c hX (fun z hz => hST (h_mem_hyp_1612 z hz)) ha hc ih

end ArtinGaloisNs242

open PolynomialRingsNs146 ArtinGaloisNs242

theorem abs_eq_lem_80 : IsArtinGaloisEqPred678 := by
  intro h_step_hyp_30772 hC hHG k _ _ _ N G hk h_step_hyp_59874 hG F _ _ _
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨V, hM, n, Q, hn, matrix_linear_mem_lem_1702, hQP, hQ⟩ := hC F M _ hinf
  subst hM
  have key : ∀ (g : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ g ∈ V.ideal) := by
    intro g e hg
    have h := (hQ g e hg).1
    rwa [polynomial_rings_eq_of_mvpoly_poly_lem_506] at h
  let φ : F →ₐ[k] ℂ := IsAlgClosed.lift
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have h_mem_hyp_686 : ∀ g ∈ G, map (algebraMap k F) g ∈ V.ideal := by
    intro g hg
    obtain ⟨e, he⟩ := h_step_hyp_59874 g hg
    refine (key _ e (he.map _)).1 fun x hx => ?_
    rw [aeval_map_algebraMap]
    exact hQP hx g hg
  have h_step_hyp_62672 : NoEntireCurve {y : Space2 (V.M + 1) | V.IsWittSubspacePropPred52 y} := by
    intro f hf h_cont_hyp_40
    refine hG f hf fun z => ⟨(h_cont_hyp_40 z).1, fun g hg => ?_⟩
    have h := (h_cont_hyp_40 z).2 _ (h_mem_hyp_686 g hg)
    rwa [aeval_map_algebraMap] at h
  have h_step_hyp_14776 := hHG F V n hn matrix_linear_mem_lem_1702 h_step_hyp_62672
  have hF : (⊤ : IntermediateField ℚ F).FG := artin_galois_prop_lem_982 k F hk
  obtain ⟨G', e, h_step_hyp_9788, h_step_hyp_28258, hfin⟩ := h_step_hyp_30772 F V n hn hF h_step_hyp_14776
  have h_prod_hyp_16 := hfin F (IntermediateField.fg_top F F)
  have witt_subspace_eq_zero_lem_174 : {x ∈ Q | aeval x.rep G' = 0}.Infinite := by
    intro hfz
    refine (hQ G' e h_step_hyp_9788).2.2 ((hfz.union h_prod_hyp_16).subset fun x hx => ?_)
    by_cases h : aeval x.rep G' = 0
    · exact Or.inl ⟨hx, h⟩
    · refine Or.inr ⟨polynomial_rings_prop_of_mvpoly_poly_lem_132 V x.rep_nonzero fun g e' hg hgV => ?_, h⟩
      exact (key g e' hg).2 hgV x hx
  exact h_step_hyp_28258 ((key G' e h_step_hyp_9788).1 ((hQ G' e h_step_hyp_9788).2.1 witt_subspace_eq_zero_lem_174))

theorem abs_eq_lem_590 : IsArtinGaloisEqPred1710 := by
  intro h_step_hyp_30772 hC h_step_hyp_13306 k _ _ _ N G H hk h_step_hyp_59874 hG F _ _ _
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨V, hM, n, Q, hn, matrix_linear_mem_lem_1702, hQP, hQ⟩ := hC F M _ hinf
  subst hM
  have key : ∀ (g : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ g ∈ V.ideal) := by
    intro g e hg
    have h := (hQ g e hg).1
    rwa [polynomial_rings_eq_of_mvpoly_poly_lem_506] at h
  let φ : F →ₐ[k] ℂ := IsAlgClosed.lift
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have h_mem_hyp_686 : ∀ g ∈ G, map (algebraMap k F) g ∈ V.ideal := by
    intro g hg
    obtain ⟨e, he⟩ := h_step_hyp_59874 g (Or.inl hg)
    refine (key _ e (he.map _)).1 fun x hx => ?_
    rw [aeval_map_algebraMap]
    exact (hQP hx).1 g hg
  obtain ⟨x₀, hx₀⟩ := (hQ 0 0 (isHomogeneous_zero _ _ _)).2.2.nonempty
  obtain ⟨h, hH, h_step_hyp_48532⟩ := (hQP hx₀).2
  obtain ⟨e, he⟩ := h_step_hyp_59874 h (Or.inr hH)
  have h_le_hyp_3440 : map (algebraMap k F) h ∉ V.ideal := fun hm => h_step_hyp_48532 (by
    rw [← aeval_map_algebraMap F]
    exact (key _ e (he.map _)).2 hm x₀ hx₀)
  have hsub : {y : Space2 (V.M + 1) | V.IsWittSubspacePropPred52 y} ⊆ {y | y ≠ 0 ∧ ∀ g ∈ G, aeval y g = 0} := by
    intro y hy
    refine ⟨hy.1, fun g hg => ?_⟩
    have h := hy.2 _ (h_mem_hyp_686 g hg)
    rwa [aeval_map_algebraMap] at h
  have absDef_164 : IsPolynomialRingsExistsPred476 {y : Space2 (V.M + 1) | V.IsWittSubspacePropPred52 y}
      {y | aeval y (map (algebraMap k F) h) = 0} := by
    intro p hp q hq hch
    rcases hG p (hsub hp) q (hsub hq) fun ε hε => (hch ε hε).imp fun L hL =>
        ⟨hL.1, ArtinGaloisNs242.Chain2.mono hsub hL.2⟩ with hc | ⟨h_not_hyp_16, h_ne_zero_hyp_1828⟩
    · exact Or.inl hc
    · refine Or.inr ⟨?_, ?_⟩
      · change aeval p (map (algebraMap k F) h) = 0
        rw [aeval_map_algebraMap]
        exact h_not_hyp_16 h hH
      · change aeval q (map (algebraMap k F) h) = 0
        rw [aeval_map_algebraMap]
        exact h_ne_zero_hyp_1828 h hH
  have h_step_hyp_14776 := h_step_hyp_13306 F V n e _ hn matrix_linear_mem_lem_1702 (he.map _) h_le_hyp_3440 absDef_164
  have hF : (⊤ : IntermediateField ℚ F).FG := artin_galois_prop_lem_982 k F hk
  obtain ⟨G', e, h_step_hyp_9788, h_step_hyp_28258, hfin⟩ := h_step_hyp_30772 F V n hn hF h_step_hyp_14776
  have h_prod_hyp_16 := hfin F (IntermediateField.fg_top F F)
  have witt_subspace_eq_zero_lem_174 : {x ∈ Q | aeval x.rep G' = 0}.Infinite := by
    intro hfz
    refine (hQ G' e h_step_hyp_9788).2.2 ((hfz.union h_prod_hyp_16).subset fun x hx => ?_)
    by_cases h : aeval x.rep G' = 0
    · exact Or.inl ⟨hx, h⟩
    · refine Or.inr ⟨polynomial_rings_prop_of_mvpoly_poly_lem_132 V x.rep_nonzero fun g e' hg hgV => ?_, h⟩
      exact (key g e' hg).2 hgV x hx
  exact h_step_hyp_28258 ((key G' e h_step_hyp_9788).1 ((hQ G' e h_step_hyp_9788).2.1 witt_subspace_eq_zero_lem_174))

end Arithmetic2.Hyperbolic

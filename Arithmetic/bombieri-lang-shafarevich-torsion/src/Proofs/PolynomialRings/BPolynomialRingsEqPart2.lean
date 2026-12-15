import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.PolynomialRings.ArtinGaloisNs2390RootSumEq4

set_option autoImplicit false
noncomputable section

namespace ProjectiveVarieties.B
theorem polynomial_rings_eq_lem_3506 : PolynomialRingsStruct298 → IsMvpolyPolyCoeffIffPred := by
  intro o K Ω _ _ _ _ _ _ p τ E fg hτ hE σ _ _ O u i hu
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  rcases ArtinGaloisNs2390.split o.core_arithmetic_eq_lem_10920 fg hτ hu with h | ⟨q, u₀, w, i₀, a, b⟩
  · exact Or.inl fun z hz => h z ((hE z).1 hz)
  have h_exp_le_hyp_114 := fun z => (hE z).trans (b z)
  obtain ⟨hw, G, al⟩ := ArtinGaloisNs2390.subsetLogPrice E h_exp_le_hyp_114 o.val_abs_ne_zero_lem_4 fg a
  obtain ⟨L, _, _, _, _, _, ρ, e, f2, e0, hρ, un, val_iff_lem_160, abs_ne_zero_lem_140⟩ := ArtinGaloisNs2390.log_exp_le_of_norm_lem_12 o.val_abs_ne_zero_lem_4 o.eta fg a
  have : IsGalois K Ω := { }
  have : IsGalois L Ω := IsGalois.tower_top_of_isGalois K L Ω
  have absDef_436 : ∀ s, algebraMap L Ω (algebraMap K L s) = algebraMap K Ω s := fun s => (IsScalarTower.algebraMap_apply K L Ω s).symm
  have submoduleDef_44 : ∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range (algebraMap K Ω ∘ u₀))) (algebraMap K Ω (u₀ j)) := fun j =>
    isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range (algebraMap K Ω ∘ u₀)))
  have hL : ∀ z, z ∈ E ↔ IsAlgebraic (Algebra.adjoin ℚ (Set.range (algebraMap L Ω ∘ algebraMap K L ∘ u₀))) z := by
    rw [show algebraMap L Ω ∘ algebraMap K L ∘ u₀ = algebraMap K Ω ∘ u₀ from funext fun j => absDef_436 _]
    exact h_exp_le_hyp_114
  obtain ⟨V, hV⟩ : ∃ V : Subring E, ∀ a, a ∈ V ↔ algebraMap E Ω a ∈ O ∧ algebraMap E Ω a ∈ (algebraMap L Ω).fieldRange :=
    ⟨(O.toSubring ⊓ (algebraMap L Ω).fieldRange.toSubring).comap (algebraMap E Ω), fun _ => Iff.rfl⟩
  have he : ∀ P, MvPolynomial.eval₂Hom ((E.val : E →+* Ω).comp V.subtype) (algebraMap K Ω ∘ w) P = MvPolynomial.aeval (algebraMap K Ω ∘ w) (MvPolynomial.map V.subtype P) := fun P =>
    (MvPolynomial.eval₂_map V.subtype (algebraMap K Ω ∘ w) (algebraMap E Ω) P).symm
  obtain ⟨θ, χ, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290⟩ := ArtinGaloisNs2390.matrix_linear_prop_of_mvpoly_poly_lem_14 E hL o.polynomial_rings_eq_zero_of_inj_lem_4 f2 val_iff_lem_160 (by rwa [Function.update_self]) (fun j => (h_exp_le_hyp_114 _).2 (by
    by_cases z : j = i₀
    · rw [z, Function.update_self]
      refine IsAlgebraic.of_pow e0 ?_
      rw [hρ]
      exact submoduleDef_44 i₀
    · rw [Function.update_of_ne fun y => z (Sum.inl_injective y), Function.comp_apply, absDef_436]
      exact submoduleDef_44 j)) (fun j => by
    rw [Function.update_of_ne Sum.inr_ne_inl, Function.comp_apply, absDef_436]
    rfl) hw G V hV _ he
  refine Or.inr ⟨q, algebraMap K Ω ∘ w, θ, V, χ, _, rfl, (ArtinGaloisNs2390.propIndicator hw G).isTranscendenceBasis_iff_isAlgebraic.2 al, fun a => ((hV _).1 a.2).1,
    fun P => ⟨fun l α => ?_, ArtinGaloisNs2390.ExpStruct28 ((E.val : E →+* Ω).comp V.subtype) hw P⟩, hw, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, fun s m => ?_, fun D h a => abs_ne_zero_lem_140 (D.restrictScalars ℤ) h _ ((hV _).1 a.2).2 ((hV _).1 a.2).1⟩
  · have := G (MvPolynomial.map V.subtype P) (fun β => by rw [MvPolynomial.coeff_map]; exact ((hV _).1 (P.coeff β).2).1) ((congrArg O.valuation (he P)).symm.trans_lt l) α
    rw [MvPolynomial.coeff_map] at this
    exact this
  · have := combinatoricsGraphDef_290 (algebraMap K L s) (by rwa [absDef_436])
    rw [absDef_436] at this
    exact this
end ProjectiveVarieties.B

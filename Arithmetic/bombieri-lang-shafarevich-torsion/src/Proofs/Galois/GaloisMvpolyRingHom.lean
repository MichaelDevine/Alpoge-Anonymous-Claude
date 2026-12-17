import Proofs.Scheme.SchemeIntermediateFieldNumberField9
import Proofs.Galois.GaloisIntermediateFieldValuation

set_option autoImplicit false
noncomputable section

namespace aux_sym_7646.B
theorem aux_lem_15874 : AlgHomStruct → auxDef_2763 := by
  intro o K Ω _ _ _ _ _ _ p τ E fg hτ hE σ _ _ O u i hu
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  rcases aux_sym_8303.split o.aux_sym_4855 fg hτ hu with h | ⟨q, u₀, w, i₀, a, b⟩
  · exact Or.inl fun z hz => h z ((hE z).1 hz)
  have h_step_42058 := fun z => (hE z).trans (b z)
  obtain ⟨hw, G, al⟩ := aux_sym_8303.aux_sym_7356 E h_step_42058 o.aux_sym_1466 fg a
  obtain ⟨L, _, _, _, _, _, ρ, e, f2, e0, hρ, un, aux_sym_3308, aux_sym_4428⟩ := aux_sym_8303.aux_sym_8607 o.aux_sym_1466 o.eta fg a
  have : IsGalois K Ω := { }
  have : IsGalois L Ω := IsGalois.tower_top_of_isGalois K L Ω
  have aux_sym_8248 : ∀ s, algebraMap L Ω (algebraMap K L s) = algebraMap K Ω s := fun s => (IsScalarTower.algebraMap_apply K L Ω s).symm
  have aux_sym_1326 : ∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range (algebraMap K Ω ∘ u₀))) (algebraMap K Ω (u₀ j)) := fun j =>
    isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range (algebraMap K Ω ∘ u₀)))
  have hL : ∀ z, z ∈ E ↔ IsAlgebraic (Algebra.adjoin ℚ (Set.range (algebraMap L Ω ∘ algebraMap K L ∘ u₀))) z := by
    rw [show algebraMap L Ω ∘ algebraMap K L ∘ u₀ = algebraMap K Ω ∘ u₀ from funext fun j => aux_sym_8248 _]
    exact h_step_42058
  obtain ⟨V, hV⟩ : ∃ V : Subring E, ∀ a, a ∈ V ↔ algebraMap E Ω a ∈ O ∧ algebraMap E Ω a ∈ (algebraMap L Ω).fieldRange :=
    ⟨(O.toSubring ⊓ (algebraMap L Ω).fieldRange.toSubring).comap (algebraMap E Ω), fun _ => Iff.rfl⟩
  have he : ∀ P, MvPolynomial.eval₂Hom ((E.val : E →+* Ω).comp V.subtype) (algebraMap K Ω ∘ w) P = MvPolynomial.aeval (algebraMap K Ω ∘ w) (MvPolynomial.map V.subtype P) := fun P =>
    (MvPolynomial.eval₂_map V.subtype (algebraMap K Ω ∘ w) (algebraMap E Ω) P).symm
  obtain ⟨θ, χ, c1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544⟩ := aux_sym_8303.aux_decl_348 E hL o.aux_sym_4978 f2 aux_sym_3308 (by rwa [Function.update_self]) (fun j => (h_step_42058 _).2 (by
    by_cases z : j = i₀
    · rw [z, Function.update_self]
      refine IsAlgebraic.of_pow e0 ?_
      rw [hρ]
      exact aux_sym_1326 i₀
    · rw [Function.update_of_ne fun y => z (Sum.inl_injective y), Function.comp_apply, aux_sym_8248]
      exact aux_sym_1326 j)) (fun j => by
    rw [Function.update_of_ne Sum.inr_ne_inl, Function.comp_apply, aux_sym_8248]
    rfl) hw G V hV _ he
  refine Or.inr ⟨q, algebraMap K Ω ∘ w, θ, V, χ, _, rfl, (aux_sym_8303.aux_sym_294 hw G).isTranscendenceBasis_iff_isAlgebraic.2 al, fun a => ((hV _).1 a.2).1,
    fun P => ⟨fun l α => ?_, aux_sym_8303.aux_sym_8430 ((E.val : E →+* Ω).comp V.subtype) hw P⟩, hw, c1, c2, aux_sym_10146, aux_sym_10046, fun s m => ?_, fun D h a => aux_sym_4428 (D.restrictScalars ℤ) h _ ((hV _).1 a.2).2 ((hV _).1 a.2).1⟩
  · have := G (MvPolynomial.map V.subtype P) (fun β => by rw [MvPolynomial.coeff_map]; exact ((hV _).1 (P.coeff β).2).1) ((congrArg O.valuation (he P)).symm.trans_lt l) α
    rw [MvPolynomial.coeff_map] at this
    exact this
  · have := aux_sym_4544 (algebraMap K L s) (by rwa [aux_sym_8248])
    rw [aux_sym_8248] at this
    exact this
end aux_sym_7646.B

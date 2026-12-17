import Proofs.IntermediateField.IntermediateFieldFinrankSubmodule10

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs395.AuxNs6757

open IntermediateField

theorem aux_eq_lem_12114 (k F : Type) [Field k] [Field F] [Algebra k F] [h : AuxNs699 k F] :
    Algebra.trdeg k F = 1 := by
  obtain ⟨x, hx, hfin⟩ := h.aux_sym_1031
  have hind : AlgebraicIndependent k (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr hx
  have hb : IsTranscendenceBasis k (fun _ : Unit => x) := by
    refine hind.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, Set.range_const]
    exact Algebra.IsAlgebraic.of_finite _ _
  simpa using hb.cardinalMk_eq_trdeg.symm

theorem of_ring_hom_alg_hom_lem_20 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [h : AuxNs699 Ω F]
    (i : Ω →+* Ω) (j : F →+* F) (hj : Function.Surjective j)
    (hc : ∀ a, j (algebraMap Ω F a) = algebraMap Ω F (i a)) : AuxNs5990 i j := by
  refine ⟨hc, ?_, ?_⟩
  · rw [hj.range_eq, IntermediateField.adjoin_univ]
  · obtain ⟨x, hx, -⟩ := h.aux_sym_1031
    obtain ⟨y, rfl⟩ := hj x
    exact ⟨y, hx⟩

theorem aux_lem_8113 {K W : Type} [Field K] [Field W] [Algebra K W]
    {E E' : IntermediateField K W} (h : E ≤ E') {x : W} (hx : IsAlgebraic E x) :
    IsAlgebraic E' x := by
  let _ : Algebra E E' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower E E' W := .of_algebraMap_eq fun _ => rfl
  exact hx.extendScalars (IntermediateField.inclusion h).toRingHom.injective

theorem of_ring_hom_lem_178 {K W W' : Type} [Field K] [Field W] [Field W'] [Algebra K W] [Algebra K W']
    (e : W →+* W') {E : IntermediateField K W} {E' : IntermediateField K W'}
    (hE : ∀ x ∈ E, e x ∈ E') {w : W} (hw : IsAlgebraic E w) : IsAlgebraic E' (e w) := by
  obtain ⟨p, hp, h_step_38512⟩ := hw
  let ψ : E →+* E' := (e.comp (algebraMap E W)).codRestrict E' fun x => hE x x.2
  refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).mpr hp, ?_⟩
  have hc : (algebraMap E' W').comp ψ = e.comp (algebraMap E W) := by ext; rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc, ← Polynomial.hom_eval₂,
    ← Polynomial.aeval_def, h_step_38512, map_zero]

theorem aux_eq_lem_2756 {K W : Type} [Field K] [Field W] [Algebra K W] (S : Set W) :
    adjoin K (((↑) : adjoin K S → W) ⁻¹' S) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨y, hy⟩ -
  have hm : y ∈ (adjoin K (((↑) : adjoin K S → W) ⁻¹' S)).map (adjoin K S).val := by
    have hs : (adjoin K S).val '' (((↑) : adjoin K S → W) ⁻¹' S) = S := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hx
        exact ⟨⟨x, subset_adjoin K S hx⟩, hx, rfl⟩
    rwa [IntermediateField.adjoin_map, hs]
  obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).mp hm
  rwa [show z = ⟨y, hy⟩ from Subtype.ext hzy] at hz

end aux_sym_5167.AuxNs6291.AuxNs395.AuxNs6757

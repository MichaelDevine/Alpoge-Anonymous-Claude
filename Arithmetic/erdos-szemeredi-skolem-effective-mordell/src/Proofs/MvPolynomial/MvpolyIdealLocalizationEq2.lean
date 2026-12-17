module

public import Proofs.MvPolynomial.MvpolyRingHomAlgHom10

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

open MvPolynomial

private theorem eq_of_ideal_localization_lem {A : Type} [CommRing A] {s : Set A} (hs : Ideal.span s = ⊤)
    {u v : A} (h : ∀ c ∈ s, algebraMap A (Localization.Away c) u = algebraMap A _ v) :
    u = v :=
  Localization.algebraMap_injective_of_span_eq_top s hs (funext fun c => h c c.2)

private theorem localization_alg_hom_of_mvpoly_lem_2 (aux_sym_5952 : ringHomAlgHomPrimeDef_6) (hP : ringHomPrimeEvalDef) {p : ℕ}
    [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p] {𝒮 : AuxNs1802 k} {𝒜 : AuxStruct20 𝒮}
    {P : 𝒮.AuxNs214 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red} (hD : 𝒜.auxDef_1948 p P) (l : 𝒮.AuxNs214)
    {A : Type} [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A)
    (hδ : AuxNs1965 p (x.comp 𝒮.red) 1 δ) (c : A) (a : 𝒜.Index)
    (y : 𝒜.Loc a →+* Localization.Away c)
    (hy : ∀ w, y ((𝒜.loc a).coord w) = algebraMap A _ (x w)) (f f' : 𝒮.Frame) :
    algebraMap A (Localization.Away c)
        (x (𝒮.red (𝒮.jacobian f')) ^ (p * 𝒮.dim) * 𝒮.aux_sym_42 x δ f (P l f)) =
      algebraMap A (Localization.Away c)
        (x (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * 𝒮.aux_sym_42 x δ f' (P l f')) := by
  nontriviality Localization.Away c
  have := y.domain_nontrivial
  have : CharP (𝒜.Loc a) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have : CharP (Localization.Away c) p := (CharP.charP_iff_prime_eq_zero hp.out).2 <| by
    rw [← map_natCast y, CharP.cast_eq_zero, map_zero]
  have : CharP (𝒜.loc a).Total p := charP_of_injective_ringHom (𝒜.loc a).aux_sym_3970.injective p
  have := (𝒜.loc a).fld_2353
  have hyx : y.comp ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) =
      (algebraMap A (Localization.Away c)).comp x := RingHom.ext hy
  obtain ⟨δ', aux_sym_5513, aux_sym_9549⟩ := aux_sym_5952 p 𝒮.Base (𝒜.loc a).fld_850 (Localization.Away c)
    (y.comp (𝒜.loc a).aux_sym_3970.base) 1 (fun t => algebraMap A _ (δ t)) <| by
      convert hδ.map (algebraMap A (Localization.Away c)) using 2
      · ext t; simp [(𝒜.loc a).alg_hom_fld_30, hy]
      · exact (map_one _).symm
  obtain ⟨δ₀, h_step_16134, ϖ, hδ₀, hF, h_step_53205⟩ := hD.2 a
  have key := hP p _ _ _ _ _ _ _ _ _ _ _ _ _ (𝒜.loc a).aux_sym_3970 (𝒜.loc a).aux_sym_9223 _ _ _ _
    ((𝒜.loc a).aux_sym_9004 f) ((𝒜.loc a).aux_sym_9004 f') δ₀ (h_step_16134 f) (h_step_16134 f') (ϖ f) (ϖ f') y δ' l.1 l.2
    (𝒜.loc a).aux_sym_10019 hδ₀ (hF f) (hF f') aux_sym_5513
  rw [← h_step_53205, ← h_step_53205, eval₂_map, eval₂_map, hyx] at key
  simp only [(𝒜.loc a).alg_hom_fld_30, hy, aux_sym_9549] at key
  simpa only [map_mul, map_pow, AuxNs1802.aux_sym_42, eval₂_comp_left, Function.comp_def] using key

theorem aux_lem_26340 : auxDef_10368 := by
  intro aux_sym_5952 hP p _ k _ _ 𝒮 𝒜 P hD l A _ x δ ⟨s, hs, hc⟩ hδ f f'
  refine eq_of_ideal_localization_lem hs fun c hcs => ?_
  obtain ⟨a, y, hy⟩ := hc c hcs
  exact localization_alg_hom_of_mvpoly_lem_2 aux_sym_5952 hP hD l x δ hδ c a y hy f f'

end aux_sym_5167.aux_sym_6953.AuxNs60

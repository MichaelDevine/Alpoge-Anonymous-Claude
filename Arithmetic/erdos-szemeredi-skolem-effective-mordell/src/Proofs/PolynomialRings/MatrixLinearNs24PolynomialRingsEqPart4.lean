module

public import Proofs.PolynomialRings.MatrixLinearNs24MvpolyPolyPred210

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

open MvPolynomial

private theorem polynomial_rings_eq_of_ideal_lem_12 {A : Type} [CommRing A] {s : Set A} (hs : Ideal.span s = ⊤)
    {u v : A} (h : ∀ c ∈ s, algebraMap A (Localization.Away c) u = algebraMap A _ v) :
    u = v :=
  Localization.algebraMap_injective_of_span_eq_top s hs (funext fun c => h c c.2)

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_692 (matrix_eq_zero_lem_168 : IsPrimeExistsPred228) (hP : IsPrimeEqPred16) {p : ℕ}
    [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p] {𝒮 : MatrixLinearNs708 k} {𝒜 : MatrixLinearNs52 𝒮}
    {P : 𝒮.ArtinGaloisNs38 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red} (hD : 𝒜.IsCoreArithmeticPropPred10 p P) (l : 𝒮.ArtinGaloisNs38)
    {A : Type} [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A)
    (hδ : CoreArithmeticNs1076 p (x.comp 𝒮.red) 1 δ) (c : A) (a : 𝒜.Index)
    (y : 𝒜.Loc a →+* Localization.Away c)
    (hy : ∀ w, y ((𝒜.loc a).coord w) = algebraMap A _ (x w)) (f f' : 𝒮.Frame) :
    algebraMap A (Localization.Away c)
        (x (𝒮.red (𝒮.jacobian f')) ^ (p * 𝒮.dim) * 𝒮.value_2 x δ f (P l f)) =
      algebraMap A (Localization.Away c)
        (x (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * 𝒮.value_2 x δ f' (P l f')) := by
  nontriviality Localization.Away c
  have := y.domain_nontrivial
  have : CharP (𝒜.Loc a) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have : CharP (Localization.Away c) p := (CharP.charP_iff_prime_eq_zero hp.out).2 <| by
    rw [← map_natCast y, CharP.cast_eq_zero, map_zero]
  have : CharP (𝒜.loc a).Total p := charP_of_injective_ringHom (𝒜.loc a).schemesCurvesDef_320.injective p
  have := (𝒜.loc a).val_fld_5350
  have hyx : y.comp ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) =
      (algebraMap A (Localization.Away c)).comp x := RingHom.ext hy
  obtain ⟨δ', prop_fld_1140, schemes_curves_eq_lem_3492⟩ := matrix_eq_zero_lem_168 p 𝒮.Base (𝒜.loc a).val_fld_1912 (Localization.Away c)
    (y.comp (𝒜.loc a).schemesCurvesDef_320.base) 1 (fun t => algebraMap A _ (δ t)) <| by
      convert hδ.map (algebraMap A (Localization.Away c)) using 2
      · ext t; simp [(𝒜.loc a).prop_fld_1670, hy]
      · exact (map_one _).symm
  obtain ⟨δ₀, h_step_hyp_18264, ϖ, hδ₀, hF, h_eq_hyp_9296⟩ := hD.2 a
  have key := hP p _ _ _ _ _ _ _ _ _ _ _ _ _ (𝒜.loc a).schemesCurvesDef_320 (𝒜.loc a).schemesCurvesDef_750 _ _ _ _
    ((𝒜.loc a).schemesCurvesDef_726 f) ((𝒜.loc a).schemesCurvesDef_726 f') δ₀ (h_step_hyp_18264 f) (h_step_hyp_18264 f') (ϖ f) (ϖ f') y δ' l.1 l.2
    (𝒜.loc a).matrix_linear_prop_lem_2332 hδ₀ (hF f) (hF f') prop_fld_1140
  rw [← h_eq_hyp_9296, ← h_eq_hyp_9296, eval₂_map, eval₂_map, hyx] at key
  simp only [(𝒜.loc a).prop_fld_1670, hy, schemes_curves_eq_lem_3492] at key
  simpa only [map_mul, map_pow, MatrixLinearNs708.value_2, eval₂_comp_left, Function.comp_def] using key

theorem polynomial_rings_eq_lem_5890 : IsPolynomialRingsEqPred1222 := by
  intro matrix_eq_zero_lem_168 hP p _ k _ _ 𝒮 𝒜 P hD l A _ x δ ⟨s, hs, hc⟩ hδ f f'
  refine polynomial_rings_eq_of_ideal_lem_12 hs fun c hcs => ?_
  obtain ⟨a, y, hy⟩ := hc c hcs
  exact polynomial_rings_prop_of_mvpoly_poly_lem_692 matrix_eq_zero_lem_168 hP hD l x δ hδ c a y hy f f'

end Arithmetic2.AbelianHeights.MatrixLinearNs24

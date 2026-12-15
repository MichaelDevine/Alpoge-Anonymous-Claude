module

public import Proofs.PolynomialRings.MatrixLinearNs24MvpolyPolyPred210

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [Infinite k] {𝒮 : MatrixLinearNs708 k}
  (𝒜 : MatrixLinearNs52 𝒮)

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_798 (hu : IsMvpolyPolyPrimeEqPred14) (core_arithmetic_eq_lem_15176 : IsPrimeEqPred)
    {a : 𝒜.Index} {ArtinGaloisNs1868 : 𝒮.ArtinGaloisNs38 → 𝒮.Frame → MvPolynomial 𝒮.Coord (𝒜.Loc a)}
    {P : 𝒮.ArtinGaloisNs38 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒜.Gen} (ha : (𝒜.loc a).IsMvpolyPolyPropPred210 p ArtinGaloisNs1868)
    (hP : 𝒜.gen.IsMvpolyPolyPropPred210 p P) (l : 𝒮.ArtinGaloisNs38) (f : 𝒮.Frame) :
    map (𝒜.res a).mvpolyPolySuppDef_80 (ArtinGaloisNs1868 l f) = P l f := by
  have : Nontrivial (𝒜.Loc a) := (𝒜.res a).mvpolyPolySuppDef_80.domain_nontrivial
  have : CharP (𝒜.Loc a) p := charP_of_injective_algebraMap' k p
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap' k p
  have : CharP 𝒜.gen.Total p := charP_of_injective_algebraMap 𝒜.gen.schemesCurvesDef_320.injective p
  obtain ⟨h_step_hyp_8520, h_step_hyp_18264, ϖ, h_ne_zero_hyp_1834, hϖ, hPa⟩ := ha
  have hbase : 𝒜.gen.schemesCurvesDef_320.base.comp (𝒜.res a).onBase =
      (𝒜.res a).mvpolyPolySuppDef_80.comp (𝒜.loc a).schemesCurvesDef_320.base :=
    RingHom.ext (𝒜.res a).toSchemesCurvesNs412.schemes_curves_eq_lem_680
  rw [hu p k 𝒮 𝒜.Gen 𝒜.gen P l f (map (𝒜.res a).mvpolyPolySuppDef_80 (ArtinGaloisNs1868 l f)) 1 hP (𝒜.prop_fld_2212 f)
    fun δ h_step_hyp_49572 hδ h_irred_hyp => ?_, C_1, one_mul]
  have := core_arithmetic_eq_lem_15176 p 𝒮.dim 𝒮.order 𝒮.polynomialRingsDef_1236 𝒮.rank 𝒮.ComplexAnalyticNs64 (𝒜.loc a).val_fld_1912 (𝒜.loc a).Lift
    (𝒜.Loc a) (𝒜.loc a).Total 𝒜.gen.val_fld_1912 𝒜.gen.Lift 𝒜.Gen 𝒜.gen.Total 𝒮.Func 𝒮.PolynomialRingsNs232
    𝒮.Coord (𝒜.loc a).schemesCurvesDef_320 𝒜.gen.schemesCurvesDef_320 (𝒜.res a).toSchemesCurvesNs576 (𝒜.loc a).schemesCurvesDef_750 𝒜.gen.schemesCurvesDef_750 1 1
    _ _ ((𝒜.loc a).schemesCurvesDef_726 f) h_step_hyp_8520 (h_step_hyp_18264 f) (ϖ f) (fun b => δ ((𝒜.res a).onBase b)) h_step_hyp_49572 l.1 l.2
    𝒜.gen.matrix_linear_prop_lem_2332 (𝒜.res a).compatible h_ne_zero_hyp_1834 (hϖ f) (hbase ▸ hδ.comp (𝒜.res a).onBase)
    (h_irred_hyp.tensorLiouvilleDef_10 (𝒜.res a).toSchemesCurvesNs412)
  simp only [(𝒜.res a).prop_fld_418, (𝒜.res a).det_fld, (𝒜.loc a).prop_fld_1670,
    (𝒜.res a).prop_fld_1528, one_pow, one_mul] at this
  rw [eval_map, hPa, this, one_mul]

theorem polynomial_rings_eq_lem_1222 : AbelianHeightsNs386 := by
  intro he hu core_arithmetic_eq_lem_15176 p _ k _ _ _ 𝒮 𝒜
  obtain ⟨P, hP⟩ := he p k 𝒮 𝒜.Gen 𝒜.gen
  have hloc : ∀ a, ∃ ArtinGaloisNs1868, (𝒜.loc a).IsMvpolyPolyPropPred210 p ArtinGaloisNs1868 := fun a =>
    have : Nontrivial (𝒜.Loc a) := (𝒜.res a).mvpolyPolySuppDef_80.domain_nontrivial
    he p k 𝒮 _ (𝒜.loc a)
  choose ArtinGaloisNs1868 ha using hloc
  have mvpoly_poly_coeff_eq_lem_106 a := polynomial_rings_eq_of_mvpoly_poly_lem_798 𝒜 hu core_arithmetic_eq_lem_15176 (ha a) hP
  have hrange l f : P l f ∈ Set.range (map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen)) :=
    mem_range_map_iff_coeffs_subset.2 fun z hz => 𝒜.convex_measure_eq_lem_4896 z fun a => by
      rw [← mvpoly_poly_coeff_eq_lem_106 a l f] at hz
      obtain ⟨w, -, hw⟩ := coe_coeffs_map _ _ hz
      exact ⟨w, hw⟩
  choose Q hQ using hrange
  refine ⟨Q, by simpa only [hQ] using hP, fun a => ?_⟩
  have hcomp : (𝒜.res a).mvpolyPolySuppDef_80.comp ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) = 𝒜.gen.coord :=
    RingHom.ext (𝒜.res a).prop_fld_1528
  have hQa l f : map ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) (Q l f) = ArtinGaloisNs1868 a l f :=
    map_injective _ (𝒜.res a).inj_fld_4 (by rw [map_map, hcomp, hQ, mvpoly_poly_coeff_eq_lem_106])
  simpa only [hQa] using ha a

end Arithmetic2.AbelianHeights.MatrixLinearNs24

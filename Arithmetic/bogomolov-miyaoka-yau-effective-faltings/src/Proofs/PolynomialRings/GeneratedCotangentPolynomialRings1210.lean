module
public import Proofs.PolynomialRings.GeneratedCotangentSum28
public import Proofs.ArtinGalois.GeneratedCotangentArtinGaloisMemPart2
public import Proofs.SchemesCurves.GeneratedCotangentSchemesCurvesEq

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open MvPolynomial

variable {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
  {mvpoly_poly_fld_6 : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}

theorem polynomial_rings_prop_lem_1210 (hx : Arithmetic2.V.EffectiveForm.IsMvpolyPolyPropPred238 T mvpoly_poly_fld_6 x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_mem_hyp_3222 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvpoly_poly_fld_6 i) = 0) (wittSubspaceDef_1026 : Fin (r + 1) → ι) (h_le_hyp_6934 : Fin d → T → MvPowerSeries T F)
    (hcU : ∀ j t, PolynomialRingsNs314 x w (h_le_hyp_6934 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (h_mem_hyp_1606 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, h_le_hyp_6934 j t * MvPowerSeries.pderiv t f))
    (ψ : polynomialRingsDef_1004 x w →ₐ[F] artinGaloisDef_1238 Φ w wittSubspaceDef_1026)
    (hψ : ∀ f, (ψ f : ArtinGaloisStruct652 F d) = algebraMap _ (ArtinGaloisStruct652 F d) (Φ f)) :
    ∃ Θ : Fin d → Derivation (AlgebraicClosure F) (artinGaloisDef_1238 Φ w wittSubspaceDef_1026) (artinGaloisDef_1238 Φ w wittSubspaceDef_1026), ∀ j f,
      Θ j (ψ f) = ψ ⟨∑ t, h_le_hyp_6934 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
        sum_prop_lem_28 (hcU j) fun t =>
          (polynomial_rings_iff_lem_302.mp f.2).mvpoly_poly_eq_of_computable_lem hx hw0 h_mem_hyp_3222 hw t⟩ := by
  classical
  choose D hD using fun j : Fin d =>
    schemes_curves_eq_lem_4030 (MvPowerSeries.pderiv (R := AlgebraicClosure F) j)
  have hgen : ∀ j (f : polynomialRingsDef_1004 x w),
      D j (algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (ArtinGaloisStruct652 F d) (Φ f)) =
        (ψ ⟨∑ t, h_le_hyp_6934 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
          sum_prop_lem_28 (hcU j) fun t =>
            (polynomial_rings_iff_lem_302.mp f.2).mvpoly_poly_eq_of_computable_lem hx hw0 h_mem_hyp_3222 hw t⟩ : ArtinGaloisStruct652 F d) := by
    intro j f
    rw [hD, h_mem_hyp_1606, hψ]
  have hS : ∀ j, ∀ s ∈ Set.range fun l => algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F))
      (ArtinGaloisStruct652 F d) (Φ (w (wittSubspaceDef_1026 l))), D j s ∈ artinGaloisDef_1238 Φ w wittSubspaceDef_1026 := by
    rintro j _ ⟨l, rfl⟩
    rw [hgen j ⟨w (wittSubspaceDef_1026 l), polynomial_rings_eq_lem_6770 _⟩]
    exact (ψ _).2
  choose Θ hΘ using fun j => artin_galois_eq_lem_5324 (D j) (hS j)
  refine ⟨Θ, fun j f => Subtype.ext ?_⟩
  rw [hΘ, hψ]
  exact hgen j f

end Corollaries.GeneratedCotangent

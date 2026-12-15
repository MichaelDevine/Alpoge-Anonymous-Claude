module
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRingsEqPart3
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRings1210

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open MvPolynomial

variable {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
  {mvpoly_poly_fld_6 : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}
variable {k : Type} [Field k] [Algebra k F] {h_step_hyp_20042 : Type} {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k}

omit [Fintype ι] in
private theorem schemes_curves_eq_of_mvpoly_poly_lem_78 (wittSubspaceDef_1026 : Fin (r + 1) → ι)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : polynomialRingsDef_1004 x w →ₐ[F] artinGaloisDef_1238 Φ w wittSubspaceDef_1026) (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (fun l => ψ ⟨w (wittSubspaceDef_1026 l), polynomial_rings_eq_lem_6770 (wittSubspaceDef_1026 l)⟩)
        (map (algebraMap k (AlgebraicClosure F)) p) =
      ψ ⟨aeval (fun l => w (wittSubspaceDef_1026 l)) p, polynomial_rings_eq_of_mvpoly_poly_lem_1126 wittSubspaceDef_1026 p⟩ := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : (⟨aeval (fun l => w (wittSubspaceDef_1026 l)) (C c), polynomial_rings_eq_of_mvpoly_poly_lem_1126 wittSubspaceDef_1026 (C c)⟩ :
        polynomialRingsDef_1004 x w) = algebraMap F (polynomialRingsDef_1004 x w) (algebraMap k F c) := by
      apply Subtype.ext
      simp [IsScalarTower.algebraMap_apply k F (MvPowerSeries T F)]
    rw [hc, AlgHom.commutes, map_C, aeval_C,
      IsScalarTower.algebraMap_apply k F (AlgebraicClosure F),
      ← IsScalarTower.algebraMap_apply F (AlgebraicClosure F) (artinGaloisDef_1238 Φ w wittSubspaceDef_1026)]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← map_add]
    congr 1
    exact Subtype.ext (map_add _ _ _).symm
  | mul_X p n hp =>
    rw [map_mul, map_mul, hp, map_X, aeval_X, ← map_mul]
    congr 1
    apply Subtype.ext
    simp

theorem schemes_curves_prop_lem_320 (ω : ArtinGaloisHelpersNs4 ρ) (o : Fin (r + 1))
    (hx : Arithmetic2.V.EffectiveForm.IsMvpolyPolyPropPred238 T mvpoly_poly_fld_6 x) (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_mem_hyp_3222 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvpoly_poly_fld_6 i) = 0) (wittSubspaceDef_1026 : Fin (r + 1) → ι)
    (h_le_hyp_6934 : Fin d → T → MvPowerSeries T F) (hcU : ∀ j t, PolynomialRingsNs314 x w (h_le_hyp_6934 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : polynomialRingsDef_1004 x w →ₐ[F] artinGaloisDef_1238 Φ w wittSubspaceDef_1026)
    (Θ : Fin d → Derivation (AlgebraicClosure F) (artinGaloisDef_1238 Φ w wittSubspaceDef_1026) (artinGaloisDef_1238 Φ w wittSubspaceDef_1026))
    (hΘ : ∀ j f, Θ j (ψ f) = ψ ⟨∑ t, h_le_hyp_6934 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
      sum_prop_lem_28 (hcU j) fun t =>
        (polynomial_rings_iff_lem_302.mp f.2).mvpoly_poly_eq_of_computable_lem hx hw0 h_mem_hyp_3222 hw t⟩)
    (j : Fin d) (a : Fin ω.g) :
    (Θ j).liftKaehlerDifferential (∑ l, aeval (fun l => ψ ⟨w (wittSubspaceDef_1026 l), polynomial_rings_eq_lem_6770 (wittSubspaceDef_1026 l)⟩)
      (map (algebraMap k (AlgebraicClosure F)) (ω.c a o l)) •
        KaehlerDifferential.D (AlgebraicClosure F) (artinGaloisDef_1238 Φ w wittSubspaceDef_1026)
          (ψ ⟨w (wittSubspaceDef_1026 l), polynomial_rings_eq_lem_6770 (wittSubspaceDef_1026 l)⟩)) =
      ψ ⟨∑ t, h_le_hyp_6934 j t * derivSumDef_6 ω o w wittSubspaceDef_1026 a t,
        sum_prop_lem_28 (hcU j) fun t => polynomial_rings_prop_lem_1028 ω o hx hw0 h_mem_hyp_3222 hw wittSubspaceDef_1026 a t⟩ := by
  simp_rw [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, schemes_curves_eq_of_mvpoly_poly_lem_78 wittSubspaceDef_1026 Φ ψ,
    hΘ, smul_eq_mul, ← map_mul, ← map_sum]
  congr 1
  apply Subtype.ext
  simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, derivSumDef_6, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => ?_
  ring

end Corollaries.GeneratedCotangent

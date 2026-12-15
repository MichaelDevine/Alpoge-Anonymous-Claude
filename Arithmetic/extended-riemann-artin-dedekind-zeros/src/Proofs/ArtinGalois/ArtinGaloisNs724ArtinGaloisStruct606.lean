module
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisLePart6

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs724
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs66

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure ArtinGaloisStruct606 (E : SchemesCurvesNs564 L) (m r : ℕ) (F : ℕ → SchemesCurvesNs564.ArtinGaloisNs950 L) (c : ℕ) where
  convexMeasureDef_462 : ℕ → (L ≃ₐ[ℚ] L)
  G : CoreArithmeticNs3528 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) E.w.artinGaloisDef_1328
  C : ArtinGaloisNs3010 E.g m G.n convexMeasureDef_462 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / E.sc.T))
  prop_fld_8 : (G.q₀ : ℕ) = E.P
  n_eq : G.n = r
  core_arithmetic_eq_lem_19488 : G.N = 2
  polynomial_rings_iff_lem_546 : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)
  M_eq : G.M 0 = E.top
  prop_fld_2302 : ∀ i ≤ G.n, C.convex_measure_ne_zero_lem_166 i = E.IsSubmoduleIffPred (F i)
  convex_measure_eq_zero_lem_160 : ArtinGaloisStruct632 E.w G c (CoreArithmeticNs3364.depth E.sc m) E.g E.p convexMeasureDef_462
  core_arithmetic_prop_of_prime_lem_8 : ∀ i ≤ G.n, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (C.convex_measure_ne_zero_lem_166 i)
  adm : ∀ k < G.n, ConvexMeasureNs1540 E.w E.sc m (G.CoreArithmeticNs3984 k) ∧ ConvexMeasureNs1540 E.w E.sc m (G.M k)
  g : Fin 2 → convexMeasureDef_312
  mv : ∀ j : Fin 2, ∀ k < G.n,
    convex_measure_eq_lem_1760 (g j) (G.X k) = E.w.zmodDef_188 1 (G.X k) fun o => G.prodDef_2 k * E.w.artinGaloisDef_1058 1 (G.CoreArithmeticNs286 j.1) o
  Ê : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r)
  H : Fin 2 → towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)
  deriv_norm_eventually_lem : MatrixLinearNs1134 fun ω => (Ê ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)
  agree : ∀ j : Fin 2, card_abs_prod_le_lem (fun ω =>
    E.w.artinGaloisDef_1058 1 (convex_measure_eq_lem_1760 (g j) fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M 0) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω)) ω ≠
      E.w.artinGaloisDef_1058 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.artinGaloisDef_1058 1 (H j) ω) ≤ E.sc.τ / 4

end ArtinDedekindLSeries.ArtinGaloisNs724

end

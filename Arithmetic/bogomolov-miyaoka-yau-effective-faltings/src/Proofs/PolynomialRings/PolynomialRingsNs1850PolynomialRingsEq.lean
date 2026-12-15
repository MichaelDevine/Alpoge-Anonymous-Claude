module
public import Proofs.ArtinGalois.GeneratedCotangentPolynomialRingsNs116

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.PolynomialRingsNs1850
open NumberField MvPolynomial

theorem polynomial_rings_eq_of_mvpoly_poly_lem_308 {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : PolynomialRingsNs116 k r)
    {σ F : Type} [Field F] [Algebra k F]
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries σ F))
    (u : Fin (r + 1) → MvPowerSeries σ F) (h_step_hyp_41830 : ∀ l, e (Z.ξ l) = algebraMap _ _ (u l))
    (p : MvPolynomial (Fin (r + 1)) k) :
    e (aeval Z.ξ p) = algebraMap _ _ (aeval u p) := by
  rw [MvPolynomial.comp_aeval_apply]
  simp only [h_step_hyp_41830]
  exact MvPolynomial.aeval_algebraMap_apply (FractionRing (MvPowerSeries σ F)) u p

theorem polynomial_rings_prop_of_mvpoly_poly_lem_208 {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : PolynomialRingsNs116 k r)
    {h_step_hyp_20042 : Type} {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k} (ω : ArtinGaloisHelpersNs4 ρ) {σ F : Type} [Field F]
    [Algebra k F] (e : Z.K →ₐ[k] FractionRing (MvPowerSeries σ F))
    (u : Fin (r + 1) → MvPowerSeries σ F) (h_step_hyp_41830 : ∀ l, e (Z.ξ l) = algebraMap _ _ (u l))
    (ν : Fin Z.n → σ)
    (h_mvpoly_poly_eq_hyp_4 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries σ F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y)) (a : Fin ω.g) (s : Fin Z.n) :
    e (Z.sum_eq_lem_32 ω a (Z.D s)) =
      algebraMap _ _ (∑ l, aeval u (ω.c a Z.o l) * MvPowerSeries.pderiv (ν s) (u l)) := by
  simp only [PolynomialRingsNs116.sum_eq_lem_32, map_sum, map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_308 Z e u h_step_hyp_41830, h_mvpoly_poly_eq_hyp_4 s _ _ (h_step_hyp_41830 _)]

end Corollaries.GeneratedCotangent.PolynomialRingsNs1850

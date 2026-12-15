import Proofs.PolynomialRings.CPolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2546Top
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties.C
open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.E ProjectiveVarieties.B Set

theorem polynomial_rings_eq_lem_1416 : PolynomialRingsStruct340 → IsAbelianHeightsExistsPred140 := by
  intro o N n d k R J _ _ _ _ _ _ G x y D lin_indep_exists_lem polynomial_rings_eq_lem_4404 _ M e s σ he h l
  obtain ⟨l₀, x0⟩ := Function.ne_iff.1 polynomial_rings_eq_lem_4404.1.1
  have convexMeasureDef_464 : ∀ (f : CombinatoricsGraphNs8 N k) m, homogeneousComponent m f ∈ IsAbsExistsPred10 (gen G) ↔ aeval x (homogeneousComponent m f) = 0 := fun f m => polynomial_rings_eq_lem_4404.1.2 _ m (homogeneousComponent_isHomogeneous m f)
  have z : ∀ f : CombinatoricsGraphNs8 N k, aeval (fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X) f = 0 ↔ f ∈ IsAbsExistsPred10 (gen G) := fun f => (ArtinGaloisNs2546.mvpoly_poly_eq_lem_20 f).trans
    ⟨fun q => (congrArg (· ∈ IsAbsExistsPred10 (gen G)) (sum_homogeneousComponent f)).mp (sum_mem fun m _ => (convexMeasureDef_464 f m).2 (q m)),
      fun q m => (convexMeasureDef_464 f m).1 (((o.gen N k J G).2.1 (fun _ => d) lin_indep_exists_lem.1).2.1 f q m)⟩
  have c := o.conductor N n d 0 0 k J G lin_indep_exists_lem.1 M (RatFunc R) (fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X) (algebraMap R (RatFunc R) σ * RatFunc.X ^ s)
    (ArtinGaloisNs2546.top polynomial_rings_eq_lem_4404.2 x0 RatFunc.X_ne_zero RatFunc.adjoin_X) z (ArtinGaloisNs2546.int x0 h)
  refine ArtinGaloisNs2546.ideal_prime_eq_zero_lem (H := artinGaloisDef_1548 (N - (n + 1)) G) (he l) (Sum.forall.2 ⟨fun a => ?_, fun a => c a.1 a.2⟩)
  rw [(z (artinGaloisDef_1548 (N - (n + 1)) G (Sum.inl a))).2 ((o.sat N k _).1 (Ideal.subset_span ⟨a, rfl⟩)), zero_mul]
  exact zero_mem _
end ProjectiveVarieties.C

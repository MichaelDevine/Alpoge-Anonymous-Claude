import Proofs.PolynomialRings.CPolynomialRingsEq
import Proofs.PolynomialRings.MatrixLinearNs68PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2546Top
import Proofs.PolynomialRings.CMatrixDetEq
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties.C
open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.E ProjectiveVarieties.B Set

theorem polynomial_rings_eq_lem_6136 : PolynomialRingsStruct340 → IsSubadditiveTensorNorm → IsAbelianHeightsLtPred36 := by
  intro o ga N n d k R J _ _ _ _ _ _ G x y D lin_indep_exists_lem polynomial_rings_eq_lem_4404 polynomial_rings_iff_lem_218 m e m0 ⟨h, hh, x₀, u, w, p, t, r⟩
  obtain ⟨ρ, r₁, r₂, r₃⟩ := ga N n d k R J G x y D lin_indep_exists_lem polynomial_rings_eq_lem_4404 polynomial_rings_iff_lem_218
  obtain ⟨l₀, x0⟩ := Function.ne_iff.1 polynomial_rings_eq_lem_4404.1.1
  have convexMeasureDef_464 : ∀ (f : CombinatoricsGraphNs8 N k) m, homogeneousComponent m f ∈ IsAbsExistsPred10 (gen G) ↔ aeval x (homogeneousComponent m f) = 0 := fun f m => polynomial_rings_eq_lem_4404.1.2 _ m (homogeneousComponent_isHomogeneous m f)
  have z : ∀ f : CombinatoricsGraphNs8 N k, aeval (fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X) f = 0 ↔ f ∈ IsAbsExistsPred10 (gen G) := fun f => (ArtinGaloisNs2546.mvpoly_poly_eq_lem_20 f).trans
    ⟨fun q => (congrArg (· ∈ IsAbsExistsPred10 (gen G)) (sum_homogeneousComponent f)).mp (sum_mem fun m _ => (convexMeasureDef_464 f m).2 (q m)),
      fun q m => (convexMeasureDef_464 f m).1 (((o.gen N k J G).2.1 (fun _ => d) lin_indep_exists_lem.1).2.1 f q m)⟩
  have on : ArtinGaloisNs2186 (gen G) (algebraMap k R) x := (o.val_fld_4734 N d k R J G x lin_indep_exists_lem.1 polynomial_rings_eq_lem_4404).1.1
  have va : ∀ f ∈ IsAbsExistsPred10 (gen G), aeval x f = 0 := (((o.sat N k _).2.2.2.1 R _ x).1.2 on).2
  obtain ⟨ι, κ, s, -, n0⟩ := lin_indep_exists_lem.2.1 R _ x on
  rw [eval₂_mul] at n0
  have ex : ∀ i, ∃ g, ∀ v, aeval x (h i v) = g * (x v.1 ^ (e + m * (n + 1)) * ρ v.2 ^ m) := fun i =>
    MatrixLinearNs68.forms (M := fun a => aeval x (mvpolyPolyMvpolyDef G a κ)) (H := fun v => aeval x (h i v)) (fun a b => r₁ a b κ) r₂ (u := (l₀, ι)) x0 (right_ne_zero_of_mul n0) fun v => by
      have := va _ ((CoreArithmeticNs2394.matrix_det_eq_lem_252 o lin_indep_exists_lem.2.1 _).2 ((hh i v).2 (l₀, ι) κ))
      simp only [core_arithmetic_exists_of_log_surj_lem, map_sub, map_mul, map_pow, aeval_X] at this
      exact this
  choose g hg using ex
  obtain ⟨a, b⟩ := MatrixLinearNs68.linear_recurrence_le_lem (h := fun i => h i u) (fun i => (hh i u).1) (fun i => hg i u)
    (MatrixLinearNs68.matrix_linear_prop_of_matrix_lem o.toCoreArithmeticNs14 lin_indep_exists_lem.2.1 (ArtinGaloisNs2546.top polynomial_rings_eq_lem_4404.2 x0 RatFunc.X_ne_zero RatFunc.adjoin_X) z p t (h := fun i => h i u) r)
  refine MatrixLinearNs68.artin_galois_prop_lem_36 o.matrix_linear_mem_of_mvpoly_poly_lem_134 polynomial_rings_iff_lem_218 m0 (fun i => (r₃ m (g i)).2 fun O l c matrix_linear_eventually_lem_124 n1 q => ?_) a b
  rw [MatrixLinearNs68.coeff_tot_deg_le_of_abs_lem n1 e, ← hg i (l, c)]
  exact MatrixLinearNs68.convex_measure_mem_lem_12 (hh i (l, c)).1 matrix_linear_eventually_lem_124 q
end ProjectiveVarieties.C

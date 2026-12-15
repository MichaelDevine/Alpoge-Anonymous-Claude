import Proofs.ConvexMeasure.ProjectiveVarietiesWittSubspaceExists
import Proofs.TensorLiouville.CoreArithmeticNs3214ComputableEq30
import Proofs.PolynomialRings.CoreArithmeticNs3214MvpolyPolyCoeff
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace ArtinGaloisNs812
theorem abs_eq_lem_14 {Ψ h_step_hyp_19362 : ℂ → ℝ} {t₀ : ℂ} {κ : ℝ} (h : IsEuclidExpNormEventuallyPred Ψ t₀ κ) (e : ∀ᶠ t in 𝓝 t₀, Ψ t = h_step_hyp_19362 t) : IsEuclidExpNormEventuallyPred h_step_hyp_19362 t₀ κ := by
  obtain ⟨g, C, a, b, c⟩ := h
  exact ⟨g, C, a, b.trans e.self_of_nhds, (c.and e).mono fun _ h => h.1.trans_eq h.2⟩
theorem tac_step_4 {k m : ℕ} (ι : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] ComplexAnalyticStruct16) (u : Fin m → EuclideanSpace ℂ (Fin k)) :
    matrixDetDef_84 (fun a => ι (u a)) = matrixDetDef_84 u :=
  congrArg (fun M : Matrix (Fin m) (Fin m) ℂ => M.det.re) (Matrix.ext fun _ _ => ι.inner_map_map _ _)
end ArtinGaloisNs812

open ComplexAnalyticNs70 ArtinGaloisNs812 in
theorem tensor_liouville_eq_lem_732 : ConvexMeasureStruct46 → IsConvexMeasureEqPred88 fun _ J _ _ _ D => ConvexMeasureGenNs.matrix_linear_prop_of_mvpoly_poly_lem_14 J D.ϑ ∧ ConvexMeasureGenNs.first J D.ϑ := by
  intro o σ J J' _ _ D hD
  refine ⟨fun p U G G' P hc y hy j m v z pos w => ?_, fun p U G G' P hc y hy n0 w => ?_⟩
  all_goals
    obtain ⟨k, O, θ, x, polynomial_rings_eq_lem_7340, hi, h⟩ := o.ArtinGaloisNs1022 σ J J' D hD p U G G' P hc y hy
    obtain ⟨-, -, ι, hι⟩ := h y polynomial_rings_eq_lem_7340
  · have e0 : y + (0 : ℂ) • w = y := by simp
    simp only [hι, tac_step_4] at pos
    refine abs_eq_lem_14 (o.ArtinGaloisNs674 _ _ k O θ _ (o.C1 _ _ k O θ _ hi).1 m (fun t => y + t • w) 0
      (fun a t => (List.ofFn fun i => θ t (v a i)).prod *ᵥ x t) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      (by simpa only [e0] using polynomial_rings_eq_lem_7340) (fun a => ⟨ComplexAnalyticNs70.gen θ x _ j (v a), fun v₀ => ?_⟩) (by simpa only [e0] using pos))
      ((PolynomialRingsNs1272.sum_ne_zero_of_abs_lem hi.isOpen polynomial_rings_eq_lem_7340 w).mono fun t ht => ?_)
    · have q := z a v₀
      rw [hι, computable_eq_lem_30] at q
      simp only [e0]
      exact congrArg WithLp.ofLp (ι.injective (q.trans (map_zero ι).symm))
    · obtain ⟨-, -, ι, hι⟩ := h _ ht
      simp only [hι, tac_step_4]
  · have x0 : x y ≠ 0 := fun e => n0 (by
      rw [hι, mvpoly_poly_eq_lem_20, e]
      exact map_zero ι)
    have s := o.TensorLiouvilleNs174 _ _ k O θ _ hi y polynomial_rings_eq_lem_7340 x rfl x0 w
    rw [hι, hι, computable_eq_lem_30, mvpoly_poly_eq_lem_20, mvpoly_poly_eq_lem_20, LinearIsometry.norm_map, LinearIsometry.norm_map, ← euclid_norm_eq_lem_8, ← euclid_norm_eq_lem_8]
    refine abs_eq_lem_14 s ((PolynomialRingsNs1272.sum_ne_zero_of_abs_lem hi.isOpen polynomial_rings_eq_lem_7340 w).mono fun t ht => ?_)
    obtain ⟨-, -, ι, hι⟩ := h _ ht
    simp only [hι, mvpoly_poly_eq_lem_20, LinearIsometry.norm_map, euclid_norm_eq_lem_8]

end ProjectiveVarieties.CoreArithmeticNs3214

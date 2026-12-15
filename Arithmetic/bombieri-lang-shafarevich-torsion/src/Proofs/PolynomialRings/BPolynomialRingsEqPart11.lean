import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.PolynomialRings.PolynomialRingsNs226MvpolyPolyExists
import Proofs.PolynomialRings.SmoothHypersurfacesPolynomialRingsEqPart10
set_option autoImplicit false

namespace ProjectiveVarieties.B
open MvPolynomial Module

theorem polynomial_rings_eq_lem_3922 : PolynomialRingsStruct298 → IsAbelianHeightsExistsPred240 → ArtinGaloisNs490 → IsAbelianHeightsExistsPred70 → IsMvpolyPolyExistsPred310 := by
  intro o convexMeasureDef_662 hy artin_galois_le_lem_2234 N n d K J ι _ _ _ _ y G top hom p τ u₀ w R' _ _ x hw convexMeasureDef_464 tr polynomial_rings_prop_lem_664
  obtain ⟨t, χ, t1, t2, matrix_linear_le_lem_2088⟩ := hy n p _ R' _ tr polynomial_rings_prop_lem_664
  obtain ⟨T, artinGaloisDef_540, hT⟩ := artin_galois_le_lem_2234 N n d _ R' J _ x t _ (fun j => ((hom j).map _).map _) convexMeasureDef_464 t1 matrix_linear_le_lem_2088
  obtain ⟨β, hβ⟩ := ne_zero_iff.1 t2
  have := artinGaloisDef_540.to_subtype
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (IsUnit.mk0 _ hβ).exists_right_inv
  obtain ⟨u, r₀, u0, h⟩ := o.MatrixLinearNs2798 K (AlgebraicClosure K) ι (Fin p ⊕ Option T) y
    (Sum.elim (fun a => algebraMap K _ (τ a)) fun a => a.elim v Subtype.val) top
  refine ⟨u, u0, fun r => ?_⟩
  choose c hc using fun α => o.sizeRoot p (r * r₀) (.X - .C (χ.coeff α))
  refine ⟨r * r₀ + χ.totalDegree + 1 + ∑ α ∈ χ.support, c α, fun F _ _ y' H hr H1 hy' n0 sz ⟨_, R, _, _, x₁, g1, _, g2, _⟩ => ?_⟩
  rw [map_mul] at n0
  obtain ⟨L, _, _, _, A, ψ, fr, matrix_linear_ne_zero_lem_350, hP⟩ := h F y' hy' (left_ne_zero_of_mul n0)
  have fL : finrank ℚ L ≤ r * r₀ := by
    rw [← finrank_mul_finrank ℚ F L, hr]
    exact Nat.mul_le_mul_left _ fr
  obtain ⟨μ, ν, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := PolynomialRingsNs226.mvpoly_poly_exists_lem_262 (algebraMap K (AlgebraicClosure K)) (algebraMap F L) ψ hw (right_ne_zero_of_mul n0)
    (fun a => matrix_linear_ne_zero_lem_350 (.inl a)) hP
  obtain ⟨⟨R₂, _, _, j, matrix_det_prod_eq_lem_42⟩, up⟩ := (convexMeasureDef_662 N d F R J _ x₁ (fun j => (hom j).map _) g1).2.2.2 L (algebraMap F L)
  have coreArithmeticDef_2204 := (up R₂ j g2 matrix_det_prod_eq_lem_42).1
  have matrix_linear_eq_lem_8308 : complexAnalyticDef_134 ψ (complexAnalyticDef_134 μ G) = complexAnalyticDef_134 (algebraMap F L) (convex_measure_eq_lem_120 G y') := _root_.funext fun i =>
    (map_map μ ψ _).trans ((congrArg (map · (G i)) e2).trans (map_map _ _ _).symm)
  have core_arithmetic_eq_lem_18972 : map A.subtype (map ν χ) = _ := (map_map ν A.subtype χ).trans (congrArg (map · χ) matrix_linear_eq_lem_9940)
  obtain ⟨t', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hT A (complexAnalyticDef_134 μ G) (map ν χ) L R₂ ψ _ (fun z m => matrix_linear_ne_zero_lem_350 (.inr (some ⟨z, m⟩))) (_root_.funext fun i =>
    (map_map μ A.subtype _).trans ((congrArg (map · (G i)) e1).trans (map_map _ _ _).symm)) core_arithmetic_eq_lem_18972 (matrix_linear_eq_lem_8308.symm ▸ coreArithmeticDef_2204)
  refine ⟨L, R₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, t', _, fL.trans (by omega), coreArithmeticDef_2204, mvpoly_poly_eq_lem_1986,
    ne_zero_iff.2 ⟨β, ?_⟩, polynomial_rings_eq_lem_4406, le_trans (Finset.sup_mono ((support_map_subset _ _).trans (support_map_subset _ _)))
      (show χ.totalDegree ≤ _ by omega), fun α => ?_⟩
  · rw [← core_arithmetic_eq_lem_18972, coeff_map] at core_arithmetic_eq_lem_15176
    rw [coeff_map]
    exact left_ne_zero_of_mul_eq_one ((map_mul ψ _ ⟨v, matrix_linear_ne_zero_lem_350 (.inr none)⟩).symm.trans ((congrArg ψ (Subtype.ext core_arithmetic_eq_lem_15176)).trans (map_one ψ)))
  rw [map_map, matrix_linear_eq_lem_662, coeff_map]
  by_cases a : α ∈ χ.support
  · exact SmoothHypersurfaces.PolynomialRingsNs1852.up (hc α L (fun i => algebraMap F L (aeval y' (w i) / aeval y' u₀)) _ H fL H1
      (fun i => ((o.val_fld_6696 F _).2.2 L H).1.2 (sz i)) (by rw [Polynomial.leadingCoeff_X_sub_C, map_one]; exact one_ne_zero)
      (by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_self]))
      (SmoothHypersurfaces.PolynomialRingsNs1852.mono H1 ((Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) a).trans (Nat.le_add_left _ _)))
  · rw [notMem_support_iff.1 a, map_zero]
    exact SmoothHypersurfaces.PolynomialRingsNs1852.up SmoothHypersurfaces.PolynomialRingsNs1852.mvpoly_poly_eq_lem_20 (SmoothHypersurfaces.PolynomialRingsNs1852.mvpoly_poly_eq_lem H1 (by omega))

end ProjectiveVarieties.B

import Proofs.PolynomialRings.SmoothHypersurfacesMvpolyPolyIdeal
import Proofs.ComplexAnalytic.ComplexAnalyticNs164CoreArithmeticEq
set_option autoImplicit false

namespace SmoothHypersurfaces
open MvPolynomial Arithmetic2 Arithmetic2.Hyperbolic Filter Topology

theorem MatrixLinearNs1730 : LinearRecurrenceNs140 → ConvexMeasureNs814 → IsTensorLiouvilleExistsPred → MvpolyPolyDerivStruct42 → PolynomialRingsStruct350 → MvpolyPolyStruct206 := by
  intro sh artin_galois_prop_lem_1672 polynomial_rings_iff_lem_290 sum_dvd_lem_14 artin_galois_eq_lem_276 k E ι _ _ _ _ _ p A _ τ δ ξ u mvpolyPolyDef_182 fg h_step_hyp_18312 hδ ex h_step_hyp_10864
  have := (algebraMap k ℂ).charZero
  choose D' hD' using ex
  obtain ⟨D, hD⟩ := (artin_galois_eq_lem_276 k E).2.1 p ξ h_step_hyp_10864.1
  have d' : ∀ a b, D' a (τ b) = if a = b then 1 else 0 := fun a b => by rw [← hD', hδ]; split_ifs <;> rfl
  have f1 : ∀ j x, D j x = ∑ i, D' i x * D j (τ i) := fun j => ((artin_galois_eq_lem_276 k E).2.2 E).2 p _ D' h_step_hyp_18312 d' (D j)
  have f2 : ∀ i x, D' i x = ∑ j, D j x * D' i (ξ j) := fun i => ((artin_galois_eq_lem_276 k E).2.2 E).2 p ξ D h_step_hyp_10864 hD (D' i)
  obtain ⟨s, hs⟩ := (Subalgebra.fg_top A).2 fg
  obtain ⟨t, Δ, Z, IsConvexMeasureExistsPred82, hS⟩ := polynomial_rings_iff_lem_290 k E (ι ⊕ (s ⊕ Fin p × s) ⊕ Fin p × Fin p ⊕ Fin p × Fin p) p ξ
    (Sum.elim u (Sum.elim (Sum.elim (fun a => a.1.1) fun q => D q.1 q.2.1.1) (Sum.elim (fun q => D q.1 (τ q.2)) fun q => D' q.1 (ξ q.2)))) mvpolyPolyDef_182 h_step_hyp_10864
  let v := Polynomial.aevalTower (aeval ξ : MvPolynomial (Fin p) k →ₐ[k] E) t
  let e := fun q : Space2 p × ℂ => Polynomial.aevalTower (aeval q.1 : MvPolynomial (Fin p) k →ₐ[k] ℂ) q.2
  have complexAnalyticDef_42 : ∀ q S, e q S = abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 S) q := fun q S => ComplexAnalyticNs164.mvpoly_poly_eq_lem_1066 S q.1 q.2
  have polynomialRingsDef_562 : v (Polynomial.C Δ) = aeval ξ Δ := Polynomial.aevalTower_C _ _ _
  have core_arithmetic_exists_lem_920 : ∀ q, e q (Polynomial.C Δ) = eval q.1 Z.matrix_linear_eq_lem_10600 := fun q => (Polynomial.aevalTower_C _ _ _).trans (by rw [IsConvexMeasureExistsPred82.1, eval_map, aeval_def])
  obtain ⟨R, hR, pt⟩ := ComplexAnalyticNs164.core_arithmetic_eq_lem_236 v (c := Polynomial.C Δ) (polynomialRingsDef_562 ▸ (map_ne_zero_iff _ h_step_hyp_10864.1).2 fun z => Z.matrix_linear_ne_zero_lem_192 (by rw [IsConvexMeasureExistsPred82.1, z, map_zero]))
  rw [polynomialRingsDef_562] at hR pt
  have mvpoly_poly_eq_zero_lem_82 : ∀ q ∈ Z.matrix_linear_nonempty_lem_12, ∃ ev : R →ₐ[k] ℂ, ∀ (x : R) (n : ℕ) S, v S = aeval ξ Δ ^ n * x → ev x = e q S / e q (Polynomial.C Δ) ^ n := fun q hq => by
    obtain ⟨P, hP, -, val_iff_lem_160⟩ := IsConvexMeasureExistsPred82.2.1
    refine pt (e q) (fun S z => ?_) (core_arithmetic_exists_lem_920 q ▸ hq.2)
    obtain ⟨T, rfl⟩ := (val_iff_lem_160 S).1 z
    rw [map_mul, complexAnalyticDef_42, ← hP, hq.1, zero_mul]
  have : Nonempty (R →ₐ[k] ℂ) := (sh p 0 0 Z fun _ => 0).1.elim fun q hq => (mvpoly_poly_eq_zero_lem_82 q hq).nonempty
  choose! ev matrix_linear_eq_of_mvpoly_poly_lem_12 using mvpoly_poly_eq_zero_lem_82
  have submodule_iff_lem_122 := fun i => (hR _).2 ⟨1, (hS i).imp fun S h => h.trans (congrArg (· * _) (pow_one _).symm)⟩
  have h : A ≤ R := fun x hx => (Algebra.adjoin_le (S := R.comap A.val) fun a ha => submodule_iff_lem_122 (.inr (.inl (.inl ⟨a, ha⟩)))) (hs.ge (Algebra.mem_top (x := ⟨x, hx⟩)))
  have one : ∀ q ∈ Z.matrix_linear_nonempty_lem_12, ∀ (x : R) S, mvpolyPolyDef_778 ξ t S = aeval ξ Δ * x → ev q x = abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 S) q / eval q.1 Z.matrix_linear_eq_lem_10600 := fun q hq x S a => by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12 q hq x 1 S (by rw [pow_one]; exact a), pow_one, core_arithmetic_exists_lem_920, complexAnalyticDef_42]
  have z0 : ∀ S, v S = aeval ξ Δ ^ 0 * mvpolyPolyDef_778 ξ t S := fun S => by rw [pow_zero, one_mul]; rfl
  refine ⟨t, Δ, Z, R, h, ev, IsConvexMeasureExistsPred82, fun i => ⟨submodule_iff_lem_122 (.inl i), hS (.inl i)⟩, fun S => ⟨(hR _).2 ⟨0, S, z0 S⟩, fun q hq => ?_⟩, fun U σ hU => ?_⟩
  · exact (matrix_linear_eq_of_mvpoly_poly_lem_12 q hq ⟨_, (hR _).2 ⟨0, S, z0 S⟩⟩ 0 S (z0 S)).trans (by rw [pow_zero, div_one, complexAnalyticDef_42])
  have matrix_linear_eq_lem_6810 : ∀ a, AnalyticOnNhd ℂ (fun y => ev (y, σ y) a) U := fun a y hy => by
    obtain ⟨n, S, b⟩ := (hR a).1 a.2
    have h_eq_hyp_8204 := ((artin_galois_prop_lem_1672 p U hU.1).1 σ hU.2.1).1 y hy
    have ne : e (y, σ y) (Polynomial.C Δ) ^ n ≠ 0 := pow_ne_zero n ((core_arithmetic_exists_lem_920 (y, σ y)).trans_ne (hU.2.2 y hy).2)
    exact ((ComplexAnalyticNs164.matrix_linear_eq_lem_6810 S h_eq_hyp_8204).div ((ComplexAnalyticNs164.matrix_linear_eq_lem_6810 (Polynomial.C Δ) h_eq_hyp_8204).pow n) ne).congr (mem_of_superset (hU.1.mem_nhds hy) fun z hz => (matrix_linear_eq_of_mvpoly_poly_lem_12 _ (hU.2.2 z hz) a n S b).symm)
  let V : Fin p → Fin p → R := fun j i => ⟨D j (τ i), submodule_iff_lem_122 (.inr (.inr (.inl (j, i))))⟩
  let W : Fin p → Fin p → R := fun i j => ⟨D' i (ξ j), submodule_iff_lem_122 (.inr (.inr (.inr (i, j))))⟩
  refine ⟨matrix_linear_eq_lem_6810, fun y => .of fun j i => ev (y, σ y) (V j i), ComplexAnalyticNs164.cont_eq_lem fun j i => (matrix_linear_eq_lem_6810 (V j i)).continuousOn, fun y hy => ⟨?_, fun a j => ?_⟩⟩
  · exact ComplexAnalyticNs164.matrix_det_ne_zero_of_sum_lem_6 _ V W fun i l => (f2 i (τ l)).symm.trans (d' i l)
  · refine ComplexAnalyticNs164.deriv_sum_eq_of_coeff_lem (fun y => (ev (y, σ y)).comp (Subalgebra.inclusion h)) δ (fun i => ev (y, σ y) (V j i)) (convexMeasureDef_898 j) 
      (fun a => (matrix_linear_eq_lem_6810 (Subalgebra.inclusion h a) y hy).differentiableAt) hs (fun a ha => ?_) a
    obtain ⟨S, b⟩ := hS (.inr (.inl (.inl ⟨a, ha⟩)))
    obtain ⟨S', b'⟩ := hS (.inr (.inl (.inr (j, ⟨a, ha⟩))))
    have c : (fun y => ev (y, σ y) (Subalgebra.inclusion h a)) =ᶠ[𝓝 y] fun z => abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 S) (z, σ z) / eval z Z.matrix_linear_eq_lem_10600 :=
      mem_of_superset (hU.1.mem_nhds hy) fun z hz => one _ (hU.2.2 z hz) (Subalgebra.inclusion h a) S b
    have r : ((∑ i, V j i * Subalgebra.inclusion h (δ i a) : R) : E) = D j a :=
      (ComplexAnalyticNs164.core_arithmetic_le_lem _ _).trans ((f1 j a).trans (Finset.sum_congr rfl fun i _ => congrArg (· * D j (τ i)) (hD' i a).symm)).symm
    refine (DFunLike.congr_fun (c.fderiv_eq (𝕜 := ℂ)) (convexMeasureDef_898 j)).trans ((sum_dvd_lem_14 k E p ξ t Δ Z (D j) j a S S' IsConvexMeasureExistsPred82 (fun i => (hD j i).trans (if_congr eq_comm rfl rfl)) b b' U σ hU y hy).trans
      ((one _ (hU.2.2 y hy) (∑ i, V j i * Subalgebra.inclusion h (δ i a)) S' (b'.trans (congrArg (aeval ξ Δ * ·) r.symm))).symm.trans ?_))
    simp only [map_sum, map_mul, AlgHom.comp_apply]
end SmoothHypersurfaces

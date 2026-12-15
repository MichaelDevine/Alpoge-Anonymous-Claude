import Mathlib
import Proofs.ArtinGalois.GArtinGalois778
import Proofs.ArtinGalois.CPoly30
import Proofs.PolynomialRings.PolynomialRingsNs1476LogSqrtSum
import Proofs.AbelianHeights.AbelianHeightsNs468AbelianHeights396

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.G.ArtinGaloisNs3124

open WeierstrassCurve.Affine

noncomputable section

theorem convex_measure_le_lem_14 (CoreArithmeticNs1616 CoreArithmeticNs3740 : WeierstrassCurve.Affine ℂ) (e : CoreArithmeticNs1616 = CoreArithmeticNs3740) :
    ∃ m : CoreArithmeticNs1616.Point →+ CoreArithmeticNs3740.Point, Function.Injective m ∧
      ∀ (x y : ℂ) (h : CoreArithmeticNs1616.Nonsingular x y), ∃ h' : CoreArithmeticNs3740.Nonsingular x y,
        m (.some x y h) = .some x y h' := by
  subst e
  exact ⟨AddMonoidHom.id _, Function.injective_id, fun x y h => ⟨h, rfl⟩⟩

theorem artin_galois_eq_lem_1210 (a b : ℂ) (e : a = b) (x y : ℂ) (h : (AbelianHeightsNs446.CoreArithmeticNs2748 a).toAffine.Nonsingular x y) :
    ∃ h' : (AbelianHeightsNs446.CoreArithmeticNs2748 b).toAffine.Nonsingular x y,
      cast (congrArg (fun m : ℂ => (AbelianHeightsNs446.CoreArithmeticNs2748 m).toAffine.Point) e) (Point.some x y h) =
        Point.some x y h' := by
  subst e
  exact ⟨h, rfl⟩

theorem artin_galois_eq_lem_3258 (F : IntermediateField ℚ ℂ) (l : F) :
    ((AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine⁄ℂ) = (AbelianHeightsNs446.CoreArithmeticNs2748 (l : ℂ)).toAffine := by
  ext <;> simp [AbelianHeightsNs446.CoreArithmeticNs2748, AbelianHeightsNs446.polynomial_rings_le_lem_2, WeierstrassCurve.baseChange, WeierstrassCurve.map]

theorem artin_galois_eq_lem_84 (F : IntermediateField ℚ ℂ) (ι : AlgebraicClosure F →ₐ[F] ℂ) (z : ℂ)
    (hz : IsAlgebraic F z) : ∃ z0 : AlgebraicClosure F, ι z0 = z := by
  have hi : IsIntegral F z := hz.isIntegral
  set f := (minpoly F z).map (algebraMap F (AlgebraicClosure F)) with hf
  have hs : f.Splits := IsAlgClosed.splits f
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hi)
  have hr : (f.map (ι : AlgebraicClosure F →+* ℂ)).IsRoot z := by
    rw [hf, Polynomial.map_map, AlgHom.comp_algebraMap_of_tower]
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval F z
  obtain ⟨z0, h_step_hyp_21172⟩ := hs.mem_range_of_isRoot core_arithmetic_eq_zero_lem_46 hr
  exact ⟨z0, h_step_hyp_21172⟩

theorem artin_galois_eq_lem_10566 {W : WeierstrassCurve.Affine ℂ} {x y x' y' : ℂ} (hx : x = x') (hy : y = y')
    (h : W.Nonsingular x y) : ∃ h' : W.Nonsingular x' y', Point.some x y h = Point.some x' y' h' := by
  subst hx hy
  exact ⟨h, rfl⟩

theorem artin_galois_eq_lem_6332 : PolynomialRingsNs360.G.MatrixLinearNs68 := by
  intro F hF l _ _ T N hN hT hstab
  classical
  let ι : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  have hE := artin_galois_eq_lem_3258 F l
  obtain ⟨log_sum_prod_exists_lem, h_step_hyp_3736, h_step_hyp_5502⟩ := convex_measure_le_lem_14 _ _ hE
  let m : AbelianHeightsNs446.ArtinGaloisNs1088 (AbelianHeightsNs446.CoreArithmeticNs2748 l) →+ (AbelianHeightsNs446.CoreArithmeticNs2748 (l : ℂ)).toAffine.Point :=
    log_sum_prod_exists_lem.comp (Point.map (W' := (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine) ι)
  have hmi : Function.Injective m := h_step_hyp_3736.comp (Point.map_injective _)
  have hms : ∀ (x0 sumDef_200 : AlgebraicClosure F)
      (h : ((AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine⁄(AlgebraicClosure F)).Nonsingular x0 sumDef_200),
      ∃ h', m (.some x0 sumDef_200 h) = .some (ι x0) (ι sumDef_200) h' := by
    intro x0 sumDef_200 h
    obtain ⟨h', e⟩ := h_step_hyp_5502 _ _ ((WeierstrassCurve.Affine.baseChange_nonsingular
      (W := (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine) ι.injective x0 sumDef_200).mpr h)
    exact ⟨h', by
      show log_sum_prod_exists_lem (Point.map ι (.some x0 sumDef_200 h)) = _
      rw [Point.map_some]
      exact e⟩
  rcases T with _ | ⟨x, y, hxy⟩
  · change addOrderOf (0 : (AbelianHeightsNs446.CoreArithmeticNs2748 (l : ℂ)).toAffine.Point) = N at hT
    rw [addOrderOf_zero] at hT
    subst hT
    refine ⟨0, addOrderOf_zero, fun σ => ?_⟩
    rw [map_zero]
    exact AddSubgroup.zero_mem _
  · have hl' : IsAlgebraic ℚ (l : ℂ) :=
      IsAlgebraic.algHom F.val (Algebra.IsAlgebraic.isAlgebraic l)
    have h_step_hyp_30152 : addOrderOf (Point.some x y hxy : (AbelianHeightsNs446.CoreArithmeticNs2748 (l : ℂ)).toAffine.Point) ≠ 0 := by
      rw [hT]; omega
    obtain ⟨hx, hy⟩ := AbelianHeightsNs446.MatrixLinearNs1640.abelian_heights_iff_lem_138 (l : ℂ) hl' x y hxy h_step_hyp_30152
    obtain ⟨x0, rfl⟩ := artin_galois_eq_lem_84 F ι x (hx.extendScalars (algebraMap ℚ F).injective)
    obtain ⟨sumDef_200, rfl⟩ := artin_galois_eq_lem_84 F ι y (hy.extendScalars (algebraMap ℚ F).injective)
    have h0 : ((AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine⁄(AlgebraicClosure F)).Nonsingular x0 sumDef_200 :=
      (WeierstrassCurve.Affine.baseChange_nonsingular (W := (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine)
        ι.injective x0 sumDef_200).mp (hE ▸ hxy)
    obtain ⟨h_deriv_hyp_28, hm0⟩ := hms x0 sumDef_200 h0
    have h_le_hyp_7224 : m (.some x0 sumDef_200 h0) = .some (ι x0) (ι sumDef_200) hxy := hm0
    refine ⟨.some x0 sumDef_200 h0, ?_, fun σ => ?_⟩
    · rw [← addOrderOf_injective m hmi, h_le_hyp_7224, hT]
    · obtain ⟨τ, hτ⟩ := PolynomialRingsNs360.C.polynomial_rings_eq_lem_2950 F (AlgebraicClosure F) ι (ι.comp (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F))
      have hF' : ∀ z ∈ F, (τ : ℂ →+* ℂ) z = z := fun z hz => by
        have := τ.commutes ⟨z, hz⟩
        simpa using this
      have hs := hstab (τ : ℂ →+* ℂ) hF'
      obtain ⟨h1, e1⟩ := PolynomialRingsNs360.G.artin_galois_eq_lem_10084 (τ : ℂ →+* ℂ) (l : ℂ) (ι x0) (ι sumDef_200) hxy
      obtain ⟨h2, e2⟩ := artin_galois_eq_lem_1210 _ _ (hF' (l : ℂ) l.2) _ _ h1
      have hx' : (τ : ℂ →+* ℂ) (ι x0) = ι (σ x0) := by
        have := congrArg (fun g : AlgebraicClosure F →ₐ[F] ℂ => g x0) hτ
        simpa using this
      have hy' : (τ : ℂ →+* ℂ) (ι sumDef_200) = ι (σ sumDef_200) := by
        have := congrArg (fun g : AlgebraicClosure F →ₐ[F] ℂ => g sumDef_200) hτ
        simpa using this
      obtain ⟨h3, matrix_linear_eq_lem_9940⟩ := artin_galois_eq_lem_10566 hx' hy' h2
      have hg0 : ((AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine⁄(AlgebraicClosure F)).Nonsingular (σ x0) (σ sumDef_200) :=
        (WeierstrassCurve.Affine.baseChange_nonsingular (W := (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine)
          (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).injective x0 sumDef_200).mpr h0
      have h_step_hyp_3210 : AbelianHeightsNs446.galois_mem_lem_4 (AbelianHeightsNs446.CoreArithmeticNs2748 l) σ (.some x0 sumDef_200 h0) = .some (σ x0) (σ sumDef_200) hg0 := rfl
      obtain ⟨h4, matrix_linear_eq_lem_662⟩ := hms (σ x0) (σ sumDef_200) hg0
      have h_step_hyp_49662 : m (AbelianHeightsNs446.galois_mem_lem_4 (AbelianHeightsNs446.CoreArithmeticNs2748 l) σ (.some x0 sumDef_200 h0)) =
          PolynomialRingsNs360.G.artinGaloisDef_396 (τ : ℂ →+* ℂ) (l : ℂ) (hF' (l : ℂ) l.2) (.some (ι x0) (ι sumDef_200) hxy) := by
        rw [h_step_hyp_3210, matrix_linear_eq_lem_662]
        unfold PolynomialRingsNs360.G.artinGaloisDef_396
        rw [e1, e2, matrix_linear_eq_lem_9940]
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hs
      rw [AddSubgroup.mem_zmultiples_iff]
      refine ⟨k, hmi ?_⟩
      rw [map_zsmul, h_le_hyp_7224, hk, ← h_step_hyp_49662]

end

end PolynomialRingsNs360.G.ArtinGaloisNs3124

namespace PolynomialRingsNs360.G

theorem artin_galois_eq_lem_416 : PolynomialRingsNs360.G.MatrixLinearNs68 := PolynomialRingsNs360.G.ArtinGaloisNs3124.artin_galois_eq_lem_6332

end PolynomialRingsNs360.G

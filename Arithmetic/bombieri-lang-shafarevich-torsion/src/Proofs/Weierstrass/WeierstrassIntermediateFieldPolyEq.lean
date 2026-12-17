import Mathlib
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField4
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly16
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly73
import Proofs.Weierstrass.WeierstrassPolyAlgHom4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.G.AuxNs6778

open WeierstrassCurve.Affine

noncomputable section

theorem aux_sym_166 (aux_sym_4170 aux_sym_10278 : WeierstrassCurve.Affine ℂ) (e : aux_sym_4170 = aux_sym_10278) :
    ∃ m : aux_sym_4170.Point →+ aux_sym_10278.Point, Function.Injective m ∧
      ∀ (x y : ℂ) (h : aux_sym_4170.Nonsingular x y), ∃ h' : aux_sym_10278.Nonsingular x y,
        m (.some x y h) = .some x y h' := by
  subst e
  exact ⟨AddMonoidHom.id _, Function.injective_id, fun x y h => ⟨h, rfl⟩⟩

theorem complex_exists_lem_3 (a b : ℂ) (e : a = b) (x y : ℂ) (h : (aux_sym_8266.aux_sym_7379 a).toAffine.Nonsingular x y) :
    ∃ h' : (aux_sym_8266.aux_sym_7379 b).toAffine.Nonsingular x y,
      cast (congrArg (fun m : ℂ => (aux_sym_8266.aux_sym_7379 m).toAffine.Point) e) (Point.some x y h) =
        Point.some x y h' := by
  subst e
  exact ⟨h, rfl⟩

theorem complex_eq_of_intermediate_field_lem_3 (F : IntermediateField ℚ ℂ) (l : F) :
    ((aux_sym_8266.aux_sym_7379 l).toAffine⁄ℂ) = (aux_sym_8266.aux_sym_7379 (l : ℂ)).toAffine := by
  ext <;> simp [aux_sym_8266.aux_sym_7379, aux_sym_8266.aux_decl_67, WeierstrassCurve.baseChange, WeierstrassCurve.map]

theorem aux_lem_425 (F : IntermediateField ℚ ℂ) (ι : AlgebraicClosure F →ₐ[F] ℂ) (z : ℂ)
    (hz : IsAlgebraic F z) : ∃ z0 : AlgebraicClosure F, ι z0 = z := by
  have hi : IsIntegral F z := hz.isIntegral
  set f := (minpoly F z).map (algebraMap F (AlgebraicClosure F)) with hf
  have hs : f.Splits := IsAlgClosed.splits f
  have aux_sym_706 : f ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hi)
  have hr : (f.map (ι : AlgebraicClosure F →+* ℂ)).IsRoot z := by
    rw [hf, Polynomial.map_map, AlgHom.comp_algebraMap_of_tower]
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval F z
  obtain ⟨z0, h_step_18726⟩ := hs.mem_range_of_isRoot aux_sym_706 hr
  exact ⟨z0, h_step_18726⟩

theorem eq_of_weierstrass_lem_98 {W : WeierstrassCurve.Affine ℂ} {x y x' y' : ℂ} (hx : x = x') (hy : y = y')
    (h : W.Nonsingular x y) : ∃ h' : W.Nonsingular x' y', Point.some x y h = Point.some x' y' h' := by
  subst hx hy
  exact ⟨h, rfl⟩

theorem aux_lem_20214 : aux_sym_1422.G.AuxNs222 := by
  intro F hF l _ _ T N hN hT hstab
  classical
  let ι : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  have hE := complex_eq_of_intermediate_field_lem_3 F l
  obtain ⟨aux_sym_1112, h_step_3282, h_step_4836⟩ := aux_sym_166 _ _ hE
  let m : aux_sym_8266.aux_sym_3628 (aux_sym_8266.aux_sym_7379 l) →+ (aux_sym_8266.aux_sym_7379 (l : ℂ)).toAffine.Point :=
    aux_sym_1112.comp (Point.map (W' := (aux_sym_8266.aux_sym_7379 l).toAffine) ι)
  have hmi : Function.Injective m := h_step_3282.comp (Point.map_injective _)
  have hms : ∀ (x0 aux_sym_3129 : AlgebraicClosure F)
      (h : ((aux_sym_8266.aux_sym_7379 l).toAffine⁄(AlgebraicClosure F)).Nonsingular x0 aux_sym_3129),
      ∃ h', m (.some x0 aux_sym_3129 h) = .some (ι x0) (ι aux_sym_3129) h' := by
    intro x0 aux_sym_3129 h
    obtain ⟨h', e⟩ := h_step_4836 _ _ ((WeierstrassCurve.Affine.baseChange_nonsingular
      (W := (aux_sym_8266.aux_sym_7379 l).toAffine) ι.injective x0 aux_sym_3129).mpr h)
    exact ⟨h', by
      show aux_sym_1112 (Point.map ι (.some x0 aux_sym_3129 h)) = _
      rw [Point.map_some]
      exact e⟩
  rcases T with _ | ⟨x, y, hxy⟩
  · change addOrderOf (0 : (aux_sym_8266.aux_sym_7379 (l : ℂ)).toAffine.Point) = N at hT
    rw [addOrderOf_zero] at hT
    subst hT
    refine ⟨0, addOrderOf_zero, fun σ => ?_⟩
    rw [map_zero]
    exact AddSubgroup.zero_mem _
  · have hl' : IsAlgebraic ℚ (l : ℂ) :=
      IsAlgebraic.algHom F.val (Algebra.IsAlgebraic.isAlgebraic l)
    have h_step_26621 : addOrderOf (Point.some x y hxy : (aux_sym_8266.aux_sym_7379 (l : ℂ)).toAffine.Point) ≠ 0 := by
      rw [hT]; omega
    obtain ⟨hx, hy⟩ := aux_sym_8266.aux_sym_6392.aux_lem_25525 (l : ℂ) hl' x y hxy h_step_26621
    obtain ⟨x0, rfl⟩ := aux_lem_425 F ι x (hx.extendScalars (algebraMap ℚ F).injective)
    obtain ⟨aux_sym_3129, rfl⟩ := aux_lem_425 F ι y (hy.extendScalars (algebraMap ℚ F).injective)
    have h0 : ((aux_sym_8266.aux_sym_7379 l).toAffine⁄(AlgebraicClosure F)).Nonsingular x0 aux_sym_3129 :=
      (WeierstrassCurve.Affine.baseChange_nonsingular (W := (aux_sym_8266.aux_sym_7379 l).toAffine)
        ι.injective x0 aux_sym_3129).mp (hE ▸ hxy)
    obtain ⟨h_step_51736, hm0⟩ := hms x0 aux_sym_3129 h0
    have h_step_25893 : m (.some x0 aux_sym_3129 h0) = .some (ι x0) (ι aux_sym_3129) hxy := hm0
    refine ⟨.some x0 aux_sym_3129 h0, ?_, fun σ => ?_⟩
    · rw [← addOrderOf_injective m hmi, h_step_25893, hT]
    · obtain ⟨τ, hτ⟩ := aux_sym_1422.C.aux_lem_13256 F (AlgebraicClosure F) ι (ι.comp (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F))
      have hF' : ∀ z ∈ F, (τ : ℂ →+* ℂ) z = z := fun z hz => by
        have := τ.commutes ⟨z, hz⟩
        simpa using this
      have hs := hstab (τ : ℂ →+* ℂ) hF'
      obtain ⟨h1, e1⟩ := aux_sym_1422.G.eq_of_ring_hom_complex_lem_103 (τ : ℂ →+* ℂ) (l : ℂ) (ι x0) (ι aux_sym_3129) hxy
      obtain ⟨h2, e2⟩ := complex_exists_lem_3 _ _ (hF' (l : ℂ) l.2) _ _ h1
      have hx' : (τ : ℂ →+* ℂ) (ι x0) = ι (σ x0) := by
        have := congrArg (fun g : AlgebraicClosure F →ₐ[F] ℂ => g x0) hτ
        simpa using this
      have hy' : (τ : ℂ →+* ℂ) (ι aux_sym_3129) = ι (σ aux_sym_3129) := by
        have := congrArg (fun g : AlgebraicClosure F →ₐ[F] ℂ => g aux_sym_3129) hτ
        simpa using this
      obtain ⟨h3, aux_sym_7858⟩ := eq_of_weierstrass_lem_98 hx' hy' h2
      have hg0 : ((aux_sym_8266.aux_sym_7379 l).toAffine⁄(AlgebraicClosure F)).Nonsingular (σ x0) (σ aux_sym_3129) :=
        (WeierstrassCurve.Affine.baseChange_nonsingular (W := (aux_sym_8266.aux_sym_7379 l).toAffine)
          (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).injective x0 aux_sym_3129).mpr h0
      have h_step_2771 : aux_sym_8266.aux_sym_7594 (aux_sym_8266.aux_sym_7379 l) σ (.some x0 aux_sym_3129 h0) = .some (σ x0) (σ aux_sym_3129) hg0 := rfl
      obtain ⟨h4, aux_sym_755⟩ := hms (σ x0) (σ aux_sym_3129) hg0
      have h_step_43967 : m (aux_sym_8266.aux_sym_7594 (aux_sym_8266.aux_sym_7379 l) σ (.some x0 aux_sym_3129 h0)) =
          aux_sym_1422.G.ringHomComplexDef_13 (τ : ℂ →+* ℂ) (l : ℂ) (hF' (l : ℂ) l.2) (.some (ι x0) (ι aux_sym_3129) hxy) := by
        rw [h_step_2771, aux_sym_755]
        unfold aux_sym_1422.G.ringHomComplexDef_13
        rw [e1, e2, aux_sym_7858]
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hs
      rw [AddSubgroup.mem_zmultiples_iff]
      refine ⟨k, hmi ?_⟩
      rw [map_zsmul, h_step_25893, hk, ← h_step_43967]

end

end aux_sym_1422.G.AuxNs6778

namespace aux_sym_1422.G

theorem aux_lem_1498 : aux_sym_1422.G.AuxNs222 := aux_sym_1422.G.AuxNs6778.aux_lem_20214

end aux_sym_1422.G

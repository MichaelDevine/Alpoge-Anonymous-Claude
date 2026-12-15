module
public import Proofs.SchemesCurves.SchemeSettingSchemesCurvesStruct38

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry NumberField MvPolynomial SchemesCurvesNs610

private lemma matrix_linear_eq_of_mvpoly_poly_lem_186 {σ R S : Type} [Fintype σ] [CommSemiring R]
    [CommSemiring S] [Algebra R S] {H : MvPolynomial σ R} {e : ℕ} (hH : H.IsHomogeneous e)
    (r : S) (x : σ → S) :
    aeval (fun i => r * x i) H = r ^ e * aeval x H := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : ∑ i, d i = e := by
    have := hH (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  rw [mul_left_comm]
  congr 1
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd']

private lemma schemes_curves_eq_lem_2290 {k : Type} [Field k] (V : SchemesCurvesNs610 k) (x : V.X)
    (s : Γ(V.X, ⊤)) :
    algebraMap (V.X.presheaf.stalk x) V.K ((V.X.presheaf.germ ⊤ x trivial).hom s) =
      (V.X.presheaf.germ ⊤ (genericPoint V.X) trivial).hom s := by
  rw [RingHom.algebraMap_toAlgebra, ← CommRingCat.comp_apply]
  exact congrArg (fun f => CommRingCat.Hom.hom f s)
    (TopCat.Presheaf.germ_stalkSpecializes V.X.presheaf (U := ⊤) trivial _)

theorem schemes_curves_eq_lem_1810 : IsSchemesCurvesEqPred308 := by
  intro sumDef_264 k _ _ V D F _ _ _ P y hP zmodDef_48
  obtain ⟨w, a, hw, core_arithmetic_eq_lem_15176, ⟨i₀, hi₀⟩, hy⟩ := zmodDef_48
  obtain ⟨b, hb⟩ := V.prop_fld_1276 P.pt
  obtain ⟨G, e, hG, h_le_hyp_5934, h_cont_hyp_150⟩ := sumDef_264 k V D P.pt hP
  obtain ⟨c, hc, polyCoeffSumDef_2⟩ := h_cont_hyp_150 b hb
  refine ⟨G, e, hG, h_le_hyp_5934, ?_⟩
  set H := G.map (algebraMap (𝓞 k) k)
  have hH : H.IsHomogeneous e := hG.map _
  have hinj : Function.Injective (algebraMap (V.X.presheaf.stalk P.pt) V.K) :=
    IsFractionRing.injective _ _
  have hv' : ∀ i, V.coord i = algebraMap _ V.K (a i) * w := fun i => by
    simpa [smul_eq_mul] using core_arithmetic_eq_lem_15176 i
  have h_eq_hyp_1056 : algebraMap _ V.K (a b) ≠ 0 := fun h => V.core_arithmetic_ne_zero_lem_780 b (by rw [hv' b, h, zero_mul])
  have h_eq_hyp_4880 : ∀ i, V.coord i / V.coord b =
      (algebraMap _ V.K (a b))⁻¹ * algebraMap _ V.K (a i) := fun i => by
    rw [hv', hv', mul_div_mul_right _ _ hw, div_eq_inv_mul]
  have hunit : IsUnit (a b) := by
    obtain ⟨r, hr⟩ := (V.mvpoly_poly_eq_lem_1330 b P.pt).1 hb i₀
    have : a i₀ = r * a b := hinj (by
      rw [map_mul, hr, h_eq_hyp_4880, mul_right_comm, inv_mul_cancel₀ h_eq_hyp_1056, one_mul])
    exact isUnit_of_mul_isUnit_right (this ▸ hi₀)
  let φ : k →+* V.X.presheaf.stalk P.pt := (V.X.presheaf.germ ⊤ P.pt trivial).hom.comp V.const
  have h_step_hyp_18098 : (algebraMap _ V.K).comp φ = algebraMap k V.K := by
    ext t
    rw [RingHom.comp_apply, V.algebraMap_eq]
    exact schemes_curves_eq_lem_2290 V P.pt (V.const t)
  have h_le_hyp_6126 : eval₂ φ a H = c * a b ^ e := hinj (by
    rw [eval₂_comp_left, h_step_hyp_18098, ← aeval_def, map_mul, map_pow, polyCoeffSumDef_2]
    simp_rw [h_eq_hyp_4880]
    rw [matrix_linear_eq_of_mvpoly_poly_lem_186 hH, mul_right_comm, ← mul_pow, inv_mul_cancel₀ h_eq_hyp_1056,
      one_pow, one_mul]
    rfl)
  let ρ : V.X.presheaf.stalk P.pt →+* F := P.iso.toRingHom.comp (V.X.residue P.pt).hom
  have h_step_hyp_13148 : ρ.comp φ = algebraMap k F := RingHom.ext fun t => P.prop_fld_294 t
  have h_lt_hyp_1766 : aeval y H = ρ (eval₂ φ a H) := by
    rw [eval₂_comp_left, h_step_hyp_13148, aeval_def]
    congr 1
    funext i
    exact hy i
  rw [h_lt_hyp_1766, h_le_hyp_6126, map_mul, map_pow]
  exact mul_ne_zero (hc.map ρ).ne_zero (pow_ne_zero _ (hunit.map ρ).ne_zero)

end Arithmetic2.V.SchemeSetting

module
public import Proofs.SchemesCurves.SchemeSettingSchemesCurvesStruct38

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry NumberField MvPolynomial SchemesCurvesNs610

private theorem matrix_linear_eq_of_mvpoly_poly_lem_186 {n : ℕ} {R K : Type*} [CommRing R] [CommRing K]
    [Algebra R K] {φ : MvPolynomial (Fin n) R} {e : ℕ} (hφ : φ.IsHomogeneous e) (c : K)
    (y : Fin n → K) : aeval (fun i => c * y i) φ = c ^ e * aeval y φ := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : ∑ i, d i = e := by
    have h := hφ (mem_support_iff.1 hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    simpa using h
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd']
  ring

private theorem supp_eq_lem_18 {k : Type} [Field k] (V : SchemesCurvesNs610 k)
    {D : V.X.IdealSheafData} (hD : SchemesCurvesNs636 D) : genericPoint V.X ∉ D.support := by
  obtain ⟨-, U, hU, n, f, J, ⟨-, hdim⟩, matrix_eq_zero_lem_168⟩ := hD (genericPoint V.X)
  have hn : n = 0 := by
    have h0 : ringKrullDim (V.X.presheaf.stalk (genericPoint V.X)) = 0 :=
      ringKrullDim_eq_zero_of_field V.X.functionField
    rw [h0] at hdim
    exact_mod_cast hdim
  subst hn
  rw [Finset.eq_empty_of_isEmpty J, Finset.prod_empty, Ideal.span_singleton_one] at matrix_eq_zero_lem_168
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hU, Scheme.mem_zeroLocus_iff]
  intro h
  exact h 1 (by rw [SetLike.mem_coe, matrix_eq_zero_lem_168]; exact Submodule.mem_top)
    (by rwa [V.X.basicOpen_of_isUnit isUnit_one])

private theorem schemes_curves_exists_of_mvpoly_poly_lem_2 (hoff : MvpolyPolyIdealStruct54) (hlift : MvpolyPolyIdealStruct102)
    {k : Type} [Field k] [NumberField k] (V : SchemesCurvesNs610 k)
    {D : V.X.IdealSheafData} (hD : SchemesCurvesNs636 D) {θ : 𝓞 k} (hθ : θ ≠ 0)
    (hgen : IntermediateField.adjoin ℚ {(θ : k)} = ⊤) {r : ℕ}
    (g : Fin r → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ)
    (h_mem_hyp_2074 : ∀ G e, G.IsHomogeneous e → V.IsMvpolyPolyPropPred192 θ D G →
      G ∈ Ideal.span (Set.range g)) :
    ∃ j, aeval (V.schemesCurvesDef_318 θ) (g j) ≠ 0 := by
  obtain ⟨G, e, hG, h_le_hyp_5934, hunit⟩ := hoff k V D _ (supp_eq_lem_18 V hD)
  obtain ⟨b, hb⟩ := V.prop_fld_1276 (genericPoint V.X)
  obtain ⟨c, hc, polyCoeffSumDef_2⟩ := hunit b hb
  obtain ⟨N, L, hN, hL⟩ := hlift k V D θ hθ hgen
  obtain ⟨g', h_step_hyp_11032, h_step_hyp_48134, hg'⟩ := hL G e hG h_le_hyp_5934 b
  have h_eq_hyp_696 : aeval (fun i => V.coord i / V.coord b) (G.map (algebraMap (𝓞 k) k)) ≠ 0 := by
    rw [← polyCoeffSumDef_2]
    exact (hc.map _).ne_zero
  have polynomial_rings_eq_lem_496 : V.coord b / V.coord 0 ≠ 0 := div_ne_zero (V.core_arithmetic_ne_zero_lem_780 b) (V.core_arithmetic_ne_zero_lem_780 0)
  have nat_deg_eq_of_mvpoly_poly_lem_12 : (fun i => V.coord i / V.coord 0) =
      fun i => V.coord b / V.coord 0 * (V.coord i / V.coord b) := by
    funext i
    field_simp [V.core_arithmetic_ne_zero_lem_780 i, V.core_arithmetic_ne_zero_lem_780 b, V.core_arithmetic_ne_zero_lem_780 0]
  have zmodDef_48 : aeval (V.schemesCurvesDef_318 θ) g' = N * (V.coord b / V.coord 0) ^ L *
      ((V.coord b / V.coord 0) ^ e *
        aeval (fun i => V.coord i / V.coord b) (G.map (algebraMap (𝓞 k) k))) := by
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_186 (hG.map _), ← nat_deg_eq_of_mvpoly_poly_lem_12]
    exact hg' V.K _
  have coeff_ne_zero_of_val_lem : aeval (V.schemesCurvesDef_318 θ) g' ≠ 0 := by
    rw [zmodDef_48]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hN.ne') (pow_ne_zero _ polynomial_rings_eq_lem_496))
      (mul_ne_zero (pow_ne_zero _ polynomial_rings_eq_lem_496) h_eq_hyp_696)
  by_contra h
  push Not at h
  have hle : Ideal.span (Set.range g) ≤ RingHom.ker (aeval (R := ℤ) (V.schemesCurvesDef_318 θ)) :=
    Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact RingHom.mem_ker.2 (h j))
  exact coeff_ne_zero_of_val_lem (RingHom.mem_ker.1 (hle (h_mem_hyp_2074 g' (e + L) h_step_hyp_11032 h_step_hyp_48134)))

theorem schemes_curves_eq_lem_2280 : IsSchemesCurvesEqPred390 := by
  intro hprim h_step_hyp_47448 hrank diff_deriv_eq_lem_12 hoff hlift hfin k _ _ V D hD
  obtain ⟨θ, hθ, hgen⟩ := hprim k
  obtain ⟨r, g, deg, hhom, h_mem_hyp_1406, h_mem_hyp_2074⟩ := hfin k V D θ
  exact ⟨⟨θ, hθ, hgen, h_step_hyp_47448 k V θ hθ hgen,
    Classical.choice (diff_deriv_eq_lem_12 k V.K V.dim (hrank k V)), r, g, deg, hhom, h_mem_hyp_1406, h_mem_hyp_2074,
    schemes_curves_exists_of_mvpoly_poly_lem_2 hoff hlift V hD hθ hgen g h_mem_hyp_2074⟩⟩

end Arithmetic2.V.SchemeSetting

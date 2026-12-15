module
public import Proofs.ArtinGalois.SchemeSettingAttributeArtinGaloisEq

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry CategoryTheory

attribute [-instance] SchemesCurvesNs610.witt_eq_lem_2

private lemma ideal_prod_exists_of_prime_lem {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (p : Ideal R) [hprime : p.IsPrime] {h : R} (h0 : h ≠ 0)
    (h_integral_hyp_2 : (Ideal.span {h}).IsRadical) :
    ∃ (n : ℕ) (π : Fin n → R) (J : Finset (Fin n)) (g : R), g ∉ p ∧
      h = (∏ i ∈ J, π i) * g ∧ p = Ideal.span (Set.range π) ∧ p.height = n := by
  by_cases hp : p = ⊥
  · subst hp
    exact ⟨0, Fin.elim0, ∅, h, by simpa using h0, by simp, by simp,
      by simp [Ideal.height_bot]⟩
  obtain ⟨π, hπ'⟩ := Submodule.IsPrincipal.principal p
  have hπ : p = Ideal.span {π} := hπ'
  have hmax : p.IsMaximal := IsPrime.to_maximal_ideal hp
  have submodule_le_lem_172 : ¬ IsField R := fun hf ↦ by
    let := hf.toField
    exact hp ((Ideal.eq_bot_or_top p).resolve_right hprime.ne_top)
  have h_le_hyp_3772 : p.height = 1 := IsPrincipalIdealRing.height_eq_one_of_isMaximal p submodule_le_lem_172
  have nat_deg_lt_fld_2 : π ≠ 0 := by
    rintro rfl
    exact hp (by rw [hπ]; simp)
  have h_not_hyp_128 : ¬ IsUnit π := fun hu ↦
    hprime.ne_top (by rw [hπ]; exact Ideal.span_singleton_eq_top.2 hu)
  have h_mem_hyp_2074 : p = Ideal.span (Set.range fun _ : Fin 1 ↦ π) := by
    rw [Set.range_const, hπ]
  by_cases hh : h ∈ p
  · rw [hπ, Ideal.mem_span_singleton] at hh
    obtain ⟨g, rfl⟩ := hh
    refine ⟨1, fun _ ↦ π, Finset.univ, g, ?_, by simp, h_mem_hyp_2074, by simp [h_le_hyp_3772]⟩
    intro hg
    rw [hπ, Ideal.mem_span_singleton] at hg
    obtain ⟨c, rfl⟩ := hg
    have hc : c ≠ 0 := by
      rintro rfl
      simp at h0
    have hmem : π * c ∈ Ideal.span {π * (π * c)} :=
      h_integral_hyp_2 ⟨2, Ideal.mem_span_singleton.2 ⟨c, by ring⟩⟩
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 hmem
    have h_step_hyp_41612 : π * c * (π * d) = π * c * 1 := by linear_combination hd.symm
    exact h_not_hyp_128 (isUnit_of_dvd_one ⟨d, (mul_left_cancel₀ (mul_ne_zero nat_deg_lt_fld_2 hc) h_step_hyp_41612).symm⟩)
  · exact ⟨1, fun _ ↦ π, ∅, h, hh, by simp, h_mem_hyp_2074, by simp [h_le_hyp_3772]⟩

private lemma ideal_iff_of_scheme_lem_2 {X : Scheme} {U : X.Opens} (hU : IsAffineOpen U) {x : X}
    (hx : x ∈ U) (g : Γ(X, U)) :
    x ∈ X.basicOpen g ↔ g ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  have := hU.isLocalization_stalk ⟨x, hx⟩
  rw [Scheme.mem_basicOpen X g x hx]
  exact IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x) _ g

private lemma schemes_curves_ne_lem_76 (matrix_linear_eq_of_mvpoly_poly_lem_444 : IsPolyExistsPred20) :
    (schemesCurvesDef_108 : mvpolyPolySchemeDef_2.functionField) ≠ 1 := by
  obtain ⟨e, he⟩ := matrix_linear_eq_of_mvpoly_poly_lem_444 0
  obtain ⟨⟨x, hx⟩⟩ := (inferInstance : Nonempty (coreArithmeticDef_2152 0))
  intro h1
  have hX := he x hx
  have key : mvpolyPolySchemeDef_2.germToFunctionField (coreArithmeticDef_2152 0) (e.symm (Polynomial.X - 1)) =
      mvpolyPolySchemeDef_2.germToFunctionField (coreArithmeticDef_2152 0) 0 := by
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := mvpolyPolySchemeDef_2) hx, map_sub,
      map_one, map_sub, map_one, map_sub, map_one, hX, map_zero]
    simp [schemesCurvesDef_714, h1]
  have h2 := Scheme.germToFunctionField_injective mvpolyPolySchemeDef_2 (coreArithmeticDef_2152 0) key
  rw [map_eq_zero_iff _ e.symm.injective] at h2
  exact Polynomial.X_sub_C_ne_zero (1 : ℚ) (by simpa using h2)

private lemma mvpoly_poly_eq_lem_334 {A : Type*} [CommRing A] [Algebra ℚ A] (f : Fin 2 → A) :
    MvPolynomial.aeval f
        (MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0) :
          MvPolynomial (Fin 2) ℚ) = f 0 * f 1 * (f 1 - f 0) := by
  simp

private lemma schemes_curves_ne_zero_lem_164 (matrix_linear_eq_of_mvpoly_poly_lem_444 : IsPolyExistsPred20) (b : Fin 2) :
    schemesCurvesDef_608 b ≠ 0 := by
  have matrix_linear_exists_lem_1318 : (schemesCurvesDef_108 : mvpolyPolySchemeDef_2.functionField) ≠ 0 := schemes_curves_eq_lem_1572
  have core_arithmetic_eq_lem_1284 := schemes_curves_ne_lem_76 matrix_linear_eq_of_mvpoly_poly_lem_444
  have matrix_linear_eq_lem_5150 : schemesCurvesDef_608 b = schemesCurvesDef_714 0 / schemesCurvesDef_714 b *
      (schemesCurvesDef_714 1 / schemesCurvesDef_714 b) *
        (schemesCurvesDef_714 1 / schemesCurvesDef_714 b - schemesCurvesDef_714 0 / schemesCurvesDef_714 b) := by
    unfold schemesCurvesDef_608 mvpolyPolyDef_560
    simp only [map_mul, map_sub, MvPolynomial.map_X]
    exact mvpoly_poly_eq_lem_334 _
  have h1 : (schemesCurvesDef_108 : mvpolyPolySchemeDef_2.functionField) * (schemesCurvesDef_108 - 1) ≠ 0 :=
    mul_ne_zero matrix_linear_exists_lem_1318 (sub_ne_zero.2 core_arithmetic_eq_lem_1284)
  have h2 : (schemesCurvesDef_108 : mvpolyPolySchemeDef_2.functionField)⁻¹ * (1 - schemesCurvesDef_108⁻¹) ≠ 0 :=
    mul_ne_zero (inv_ne_zero matrix_linear_exists_lem_1318) (sub_ne_zero.2 fun h ↦ core_arithmetic_eq_lem_1284 (inv_eq_one.1 h.symm))
  intro hz
  rw [hz] at matrix_linear_eq_lem_5150
  fin_cases b
  · simp only [schemesCurvesDef_714, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, div_one, one_mul] at matrix_linear_eq_lem_5150
    exact h1 matrix_linear_eq_lem_5150.symm
  · simp only [schemesCurvesDef_714, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, div_self matrix_linear_exists_lem_1318, one_div, mul_one] at matrix_linear_eq_lem_5150
    exact h2 matrix_linear_eq_lem_5150.symm

theorem schemes_curves_exists_lem_244 : IsArtinGaloisEqPred2202 := by
  intro matrix_linear_eq_of_mvpoly_poly_lem_444 heq y
  obtain ⟨b, hb⟩ : ∃ b, y ∈ (schemesCurvesDef_322 b).1 :=
    (ideal_le_lem_70 y).elim (fun h ↦ ⟨0, h⟩) fun h ↦ ⟨1, h⟩
  obtain ⟨e, -⟩ := matrix_linear_eq_of_mvpoly_poly_lem_444 b
  obtain ⟨h, h_ideal_norm_ideal_le_hyp_10, h_step_hyp_46676⟩ := heq b
  have h0 : h ≠ 0 := by
    rintro rfl
    have := h_step_hyp_46676 y hb
    rw [map_zero, map_zero] at this
    exact schemes_curves_ne_zero_lem_164 matrix_linear_eq_of_mvpoly_poly_lem_444 b this.symm
  have h_le_hyp_6554 : IsAffineOpen (schemesCurvesDef_322 b).1 := (schemesCurvesDef_322 b).2
  have e' : Γ(mvpolyPolySchemeDef_2, (schemesCurvesDef_322 b).1) ≃+* Polynomial ℚ := e
  have : IsDomain Γ(mvpolyPolySchemeDef_2, (schemesCurvesDef_322 b).1) :=
    e'.toMulEquiv.isDomain (Polynomial ℚ)
  have : IsPrincipalIdealRing Γ(mvpolyPolySchemeDef_2, (schemesCurvesDef_322 b).1) :=
    IsPrincipalIdealRing.of_surjective e'.symm e'.symm.surjective
  let h' : Γ(mvpolyPolySchemeDef_2, (schemesCurvesDef_322 b).1) := h
  have h_step_hyp_12598 : idealSchemeDef_44.ideal (schemesCurvesDef_322 b) = Ideal.span {h'} := h_ideal_norm_ideal_le_hyp_10
  have h_deriv_hyp_28 : h' ≠ 0 := h0
  have h_integral_hyp_2 : (Ideal.span {h'}).IsRadical := by
    rw [← h_step_hyp_12598, idealSchemeDef_44, Scheme.IdealSheafData.vanishingIdeal_ideal]
    exact PrimeSpectrum.isRadical_vanishingIdeal _
  obtain ⟨n, π, J, g, hg, hh, hp, hn⟩ :=
    ideal_prod_exists_of_prime_lem (h_le_hyp_6554.primeIdealOf ⟨y, hb⟩).asIdeal h_deriv_hyp_28 h_integral_hyp_2
  have hy : y ∈ mvpolyPolySchemeDef_2.basicOpen g := (ideal_iff_of_scheme_lem_2 h_le_hyp_6554 hb g).2 hg
  let res := mvpolyPolySchemeDef_2.presheaf.map (homOfLE (mvpolyPolySchemeDef_2.basicOpen_le g)).op
  let _ : Algebra Γ(mvpolyPolySchemeDef_2, (schemesCurvesDef_322 b).1) (mvpolyPolySchemeDef_2.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk mvpolyPolySchemeDef_2.presheaf ⟨y, hb⟩
  have hloc := h_le_hyp_6554.isLocalization_stalk ⟨y, hb⟩
  have hy' : y ∈ (mvpolyPolySchemeDef_2.affineBasicOpen g).1 := hy
  refine ⟨mvpolyPolySchemeDef_2.affineBasicOpen g, hy', n, fun i ↦ res (π i), J, ⟨?_, ?_⟩, ?_⟩
  · have h_eq_hyp_8152 : (fun i ↦ mvpolyPolySchemeDef_2.presheaf.germ _ y hy' (res (π i))) =
        algebraMap Γ(mvpolyPolySchemeDef_2, (schemesCurvesDef_322 b).1) (mvpolyPolySchemeDef_2.presheaf.stalk y) ∘
          π := by
      funext i
      exact mvpolyPolySchemeDef_2.presheaf.germ_res_apply _ _ _ _
    rw [h_eq_hyp_8152, Set.range_comp, ← Ideal.map_span, ← hp,
      IsLocalization.AtPrime.map_eq_maximalIdeal]
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height (h_le_hyp_6554.primeIdealOf ⟨y, hb⟩).asIdeal
      (mvpolyPolySchemeDef_2.presheaf.stalk y), hn]
    rfl
  · rw [← idealSchemeDef_44.map_ideal_basicOpen (schemesCurvesDef_322 b) g, h_step_hyp_12598, Ideal.map_span,
      Set.image_singleton, hh, map_mul, map_prod]
    exact Ideal.span_singleton_mul_right_unit
      (mvpolyPolySchemeDef_2.toRingedSpace.isUnit_res_basicOpen g) _

end Arithmetic2.V.SchemeSetting

module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly25

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry CategoryTheory

attribute [-instance] AuxNs4306.witt_lem_2

private lemma ideal_finset_eq_lem_8 {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (p : Ideal R) [hprime : p.IsPrime] {h : R} (h0 : h ≠ 0)
    (h_step_3470 : (Ideal.span {h}).IsRadical) :
    ∃ (n : ℕ) (π : Fin n → R) (J : Finset (Fin n)) (g : R), g ∉ p ∧
      h = (∏ i ∈ J, π i) * g ∧ p = Ideal.span (Set.range π) ∧ p.height = n := by
  by_cases hp : p = ⊥
  · subst hp
    exact ⟨0, Fin.elim0, ∅, h, by simpa using h0, by simp, by simp,
      by simp [Ideal.height_bot]⟩
  obtain ⟨π, hπ'⟩ := Submodule.IsPrincipal.principal p
  have hπ : p = Ideal.span {π} := hπ'
  have hmax : p.IsMaximal := IsPrime.to_maximal_ideal hp
  have aux_sym_6672 : ¬ IsField R := fun hf ↦ by
    let := hf.toField
    exact hp ((Ideal.eq_bot_or_top p).resolve_right hprime.ne_top)
  have h_step_13691 : p.height = 1 := IsPrincipalIdealRing.height_eq_one_of_isMaximal p aux_sym_6672
  have aux_sym_5293 : π ≠ 0 := by
    rintro rfl
    exact hp (by rw [hπ]; simp)
  have h_step_30697 : ¬ IsUnit π := fun hu ↦
    hprime.ne_top (by rw [hπ]; exact Ideal.span_singleton_eq_top.2 hu)
  have h_step_26873 : p = Ideal.span (Set.range fun _ : Fin 1 ↦ π) := by
    rw [Set.range_const, hπ]
  by_cases hh : h ∈ p
  · rw [hπ, Ideal.mem_span_singleton] at hh
    obtain ⟨g, rfl⟩ := hh
    refine ⟨1, fun _ ↦ π, Finset.univ, g, ?_, by simp, h_step_26873, by simp [h_step_13691]⟩
    intro hg
    rw [hπ, Ideal.mem_span_singleton] at hg
    obtain ⟨c, rfl⟩ := hg
    have hc : c ≠ 0 := by
      rintro rfl
      simp at h0
    have hmem : π * c ∈ Ideal.span {π * (π * c)} :=
      h_step_3470 ⟨2, Ideal.mem_span_singleton.2 ⟨c, by ring⟩⟩
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 hmem
    have h_step_36715 : π * c * (π * d) = π * c * 1 := by linear_combination hd.symm
    exact h_step_30697 (isUnit_of_dvd_one ⟨d, (mul_left_cancel₀ (mul_ne_zero aux_sym_5293 hc) h_step_36715).symm⟩)
  · exact ⟨1, fun _ ↦ π, ∅, h, hh, by simp, h_step_26873, by simp [h_step_13691]⟩

private lemma iff_of_scheme_lem_13 {X : Scheme} {U : X.Opens} (hU : IsAffineOpen U) {x : X}
    (hx : x ∈ U) (g : Γ(X, U)) :
    x ∈ X.basicOpen g ↔ g ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  have := hU.isLocalization_stalk ⟨x, hx⟩
  rw [Scheme.mem_basicOpen X g x hx]
  exact IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x) _ g

private lemma aux_ne_lem_263 (aux_sym_8159 : polyRingHomAlgHomDef_11) :
    (auxDef_1694 : aux_sym_3157.functionField) ≠ 1 := by
  obtain ⟨e, he⟩ := aux_sym_8159 0
  obtain ⟨⟨x, hx⟩⟩ := (inferInstance : Nonempty (auxDef_10157 0))
  intro h1
  have hX := he x hx
  have key : aux_sym_3157.germToFunctionField (auxDef_10157 0) (e.symm (Polynomial.X - 1)) =
      aux_sym_3157.germToFunctionField (auxDef_10157 0) 0 := by
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := aux_sym_3157) hx, map_sub,
      map_one, map_sub, map_one, map_sub, map_one, hX, map_zero]
    simp [aux_sym_8884, h1]
  have h2 := Scheme.germToFunctionField_injective aux_sym_3157 (auxDef_10157 0) key
  rw [map_eq_zero_iff _ e.symm.injective] at h2
  exact Polynomial.X_sub_C_ne_zero (1 : ℚ) (by simpa using h2)

private lemma mvpoly_aeval_eq_lem_20 {A : Type*} [CommRing A] [Algebra ℚ A] (f : Fin 2 → A) :
    MvPolynomial.aeval f
        (MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0) :
          MvPolynomial (Fin 2) ℚ) = f 0 * f 1 * (f 1 - f 0) := by
  simp

private lemma aux_ne_zero_lem_1022 (aux_sym_8159 : polyRingHomAlgHomDef_11) (b : Fin 2) :
    algHomAevalDef_6 b ≠ 0 := by
  have aux_sym_9449 : (auxDef_1694 : aux_sym_3157.functionField) ≠ 0 := aux_lem_12798
  have aux_sym_799 := aux_ne_lem_263 aux_sym_8159
  have aux_sym_4200 : algHomAevalDef_6 b = aux_sym_8884 0 / aux_sym_8884 b *
      (aux_sym_8884 1 / aux_sym_8884 b) *
        (aux_sym_8884 1 / aux_sym_8884 b - aux_sym_8884 0 / aux_sym_8884 b) := by
    unfold algHomAevalDef_6 mvpolyDef_128
    simp only [map_mul, map_sub, MvPolynomial.map_X]
    exact mvpoly_aeval_eq_lem_20 _
  have h1 : (auxDef_1694 : aux_sym_3157.functionField) * (auxDef_1694 - 1) ≠ 0 :=
    mul_ne_zero aux_sym_9449 (sub_ne_zero.2 aux_sym_799)
  have h2 : (auxDef_1694 : aux_sym_3157.functionField)⁻¹ * (1 - auxDef_1694⁻¹) ≠ 0 :=
    mul_ne_zero (inv_ne_zero aux_sym_9449) (sub_ne_zero.2 fun h ↦ aux_sym_799 (inv_eq_one.1 h.symm))
  intro hz
  rw [hz] at aux_sym_4200
  fin_cases b
  · simp only [aux_sym_8884, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, div_one, one_mul] at aux_sym_4200
    exact h1 aux_sym_4200.symm
  · simp only [aux_sym_8884, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, div_self aux_sym_9449, one_div, mul_one] at aux_sym_4200
    exact h2 aux_sym_4200.symm

theorem aux_lem_26163 : auxDef_13890 := by
  intro aux_sym_8159 heq y
  obtain ⟨b, hb⟩ : ∃ b, y ∈ (auxDef_5081 b).1 :=
    (aux_sym_5552 y).elim (fun h ↦ ⟨0, h⟩) fun h ↦ ⟨1, h⟩
  obtain ⟨e, -⟩ := aux_sym_8159 b
  obtain ⟨h, h_step_30888, h_step_41252⟩ := heq b
  have h0 : h ≠ 0 := by
    rintro rfl
    have := h_step_41252 y hb
    rw [map_zero, map_zero] at this
    exact aux_ne_zero_lem_1022 aux_sym_8159 b this.symm
  have h_step_23455 : IsAffineOpen (auxDef_5081 b).1 := (auxDef_5081 b).2
  have e' : Γ(aux_sym_3157, (auxDef_5081 b).1) ≃+* Polynomial ℚ := e
  have : IsDomain Γ(aux_sym_3157, (auxDef_5081 b).1) :=
    e'.toMulEquiv.isDomain (Polynomial ℚ)
  have : IsPrincipalIdealRing Γ(aux_sym_3157, (auxDef_5081 b).1) :=
    IsPrincipalIdealRing.of_surjective e'.symm e'.symm.surjective
  let h' : Γ(aux_sym_3157, (auxDef_5081 b).1) := h
  have h_step_11126 : schemeSheafDef_31.ideal (auxDef_5081 b) = Ideal.span {h'} := h_step_30888
  have h_step_51736 : h' ≠ 0 := h0
  have h_step_3470 : (Ideal.span {h'}).IsRadical := by
    rw [← h_step_11126, schemeSheafDef_31, Scheme.IdealSheafData.vanishingIdeal_ideal]
    exact PrimeSpectrum.isRadical_vanishingIdeal _
  obtain ⟨n, π, J, g, hg, hh, hp, hn⟩ :=
    ideal_finset_eq_lem_8 (h_step_23455.primeIdealOf ⟨y, hb⟩).asIdeal h_step_51736 h_step_3470
  have hy : y ∈ aux_sym_3157.basicOpen g := (iff_of_scheme_lem_13 h_step_23455 hb g).2 hg
  let res := aux_sym_3157.presheaf.map (homOfLE (aux_sym_3157.basicOpen_le g)).op
  let _ : Algebra Γ(aux_sym_3157, (auxDef_5081 b).1) (aux_sym_3157.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk aux_sym_3157.presheaf ⟨y, hb⟩
  have hloc := h_step_23455.isLocalization_stalk ⟨y, hb⟩
  have hy' : y ∈ (aux_sym_3157.affineBasicOpen g).1 := hy
  refine ⟨aux_sym_3157.affineBasicOpen g, hy', n, fun i ↦ res (π i), J, ⟨?_, ?_⟩, ?_⟩
  · have h_step_46738 : (fun i ↦ aux_sym_3157.presheaf.germ _ y hy' (res (π i))) =
        algebraMap Γ(aux_sym_3157, (auxDef_5081 b).1) (aux_sym_3157.presheaf.stalk y) ∘
          π := by
      funext i
      exact aux_sym_3157.presheaf.germ_res_apply _ _ _ _
    rw [h_step_46738, Set.range_comp, ← Ideal.map_span, ← hp,
      IsLocalization.AtPrime.map_eq_maximalIdeal]
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height (h_step_23455.primeIdealOf ⟨y, hb⟩).asIdeal
      (aux_sym_3157.presheaf.stalk y), hn]
    rfl
  · rw [← schemeSheafDef_31.map_ideal_basicOpen (auxDef_5081 b) g, h_step_11126, Ideal.map_span,
      Set.image_singleton, hh, map_mul, map_prod]
    exact Ideal.span_singleton_mul_right_unit
      (aux_sym_3157.toRingedSpace.isUnit_res_basicOpen g) _

end aux_sym_5167.V.aux_sym_956

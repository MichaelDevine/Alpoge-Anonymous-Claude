module
public import Proofs.SchemesCurves.SchemeSettingSchemesCurvesStruct38

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry NumberField Module MvPolynomial SchemesCurvesNs610

private theorem schemes_curves_prop_of_scheme_lem_858 {X : Scheme.{0}} [IsIntegral X] {x x' : X}
    (h : x ⤳ x') {y : X.functionField} (hy : PolynomialRingsNs314 x' y) : PolynomialRingsNs314 x y := by
  obtain ⟨c, rfl⟩ := hy
  refine ⟨(X.presheaf.stalkSpecializes h).hom c, ?_⟩
  simp only [RingHom.algebraMap_toAlgebra]
  exact TopCat.Presheaf.stalkSpecializes_comp_apply X.presheaf _ h c

private theorem schemes_curves_iff_of_scheme_lem {X : Scheme.{0}} [IsIntegral X] (x : X)
    (y : X.functionField) :
    PolynomialRingsNs314 x y ↔ y ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range :=
  (RingHom.mem_range).symm

private theorem PolynomialRingsNs314.mul' {X : Scheme.{0}} [IsIntegral X] {x : X}
    {y z : X.functionField} (hy : PolynomialRingsNs314 x y) (hz : PolynomialRingsNs314 x z) :
    PolynomialRingsNs314 x (y * z) := by
  rw [schemes_curves_iff_of_scheme_lem] at *
  exact mul_mem hy hz

variable {k : Type} [Field k] {V : SchemesCurvesNs610 k}

private theorem schemes_curves_prop_lem_448 {b : Fin (V.M + 1)} {x : V.X} (hx : x ∈ (V.artin_galois_eq_lem_7100 b).1) (c : k) :
    PolynomialRingsNs314 x (algebraMap k V.K c) :=
  (V.prop_fld_1564 b _).2 (Subalgebra.algebraMap_mem _ c) x hx

variable [NumberField k]

private theorem artin_galois_eq_lem_9622 (θ : 𝓞 k) (i j : Fin (2 * V.M + 1 + 1)) :
    V.schemesCurvesDef_318 θ i / V.schemesCurvesDef_318 θ j =
      V.coord ⟨i / 2, by have := i.isLt; omega⟩ / V.coord ⟨j / 2, by have := j.isLt; omega⟩ *
        algebraMap k V.K ((θ : k) ^ (i.val % 2) / (θ : k) ^ (j.val % 2)) := by
  have h0 := V.core_arithmetic_ne_zero_lem_780 0
  simp only [schemesCurvesDef_318, schemesCurvesDef_662, map_div₀, map_pow]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_div_div_cancel_right₀ h0, div_mul_div_comm]

private theorem schemes_curves_prop_lem_1586 (θ : 𝓞 k) (i j : Fin (2 * V.M + 1 + 1)) {x : V.X}
    (hx : x ∈ (V.artin_galois_eq_lem_7100 ⟨j / 2, by have := j.isLt; omega⟩).1) :
    PolynomialRingsNs314 x (V.schemesCurvesDef_318 θ i / V.schemesCurvesDef_318 θ j) := by
  rw [artin_galois_eq_lem_9622]
  exact ((V.mvpoly_poly_eq_lem_1330 _ x).1 hx _).mul' (schemes_curves_prop_lem_448 hx _)

private theorem schemes_curves_prop_lem_580 (θ : 𝓞 k) (j : Fin (2 * V.M + 1 + 1)) {x : V.X}
    (hx : x ∈ (V.artin_galois_eq_lem_7100 ⟨j / 2, by have := j.isLt; omega⟩).1)
    (g : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ) :
    PolynomialRingsNs314 x (aeval (fun i => V.schemesCurvesDef_318 θ i / V.schemesCurvesDef_318 θ j) g) := by
  rw [schemes_curves_iff_of_scheme_lem]
  induction g using MvPolynomial.induction_on with
  | C c => rw [aeval_C, eq_intCast]; exact intCast_mem _ c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp ((schemes_curves_iff_of_scheme_lem _ _).1 (schemes_curves_prop_lem_1586 θ i j hx))

private theorem matrix_det_eq_lem_224 {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero K] {n : ℕ}
    {deriv_sum_eq_of_coeff_lem : Basis (Fin n) K (Derivation ℚ K K)} {E : ⋀[K]^n Ω[K⁄k] →ₗ[K] K}
    (hE : IsSchemesCurvesPropPred74 deriv_sum_eq_of_coeff_lem E) (u : Fin n → K) :
    E (exteriorPower.ιMulti K n fun i => (u i)⁻¹ • KaehlerDifferential.D k K (u i)) =
      (Matrix.of fun i j => deriv_sum_eq_of_coeff_lem j (u i) / u i).det := by
  rw [AlternatingMap.map_smul_univ, map_smul, hE, smul_eq_mul, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp [div_eq_inv_mul]

theorem schemes_curves_eq_lem_800 : IsSchemesCurvesEqPred68 := by
  intro hCS h_step_hyp_52814 h_step_hyp_57816 k _ _ V D hD d E hE a ω hω j q
  obtain ⟨x, hx, hreg⟩ := hCS k V D d j q
  have hj : j.val / 2 < V.M + 1 := by have : j.val < 2 * V.M + 1 + 1 := j.isLt; omega
  obtain ⟨x', hx', hxx', polynomial_rings_eq_lem_148⟩ := h_step_hyp_52814 k V x (V.artin_galois_eq_lem_7100 ⟨j / 2, hj⟩).1 hx
  obtain ⟨T, c, u, hc, hu, hsum⟩ := h_step_hyp_57816 k V D hD a ω hω x' ⟨j / 2, hj⟩ polynomial_rings_eq_lem_148 hx'
  have hθ : algebraMap k V.K (d.θ : k) ≠ 0 := (map_ne_zero _).2 (by exact_mod_cast d.val_fld_4352)
  refine ⟨T, fun τ => algebraMap k V.K (((d.θ : k) ^ (j.val % 2)) ^ a)⁻¹ * c τ, fun τ _ => u τ,
    fun τ => ?_, fun τ _ i => ?_, ?_⟩
  · rw [hreg]
    exact (schemes_curves_prop_lem_448 hx _).mul' (schemes_curves_prop_of_scheme_lem_858 hxx' (hc τ))
  · obtain ⟨coeff_ne_zero_of_val_lem, complex_analytic_ne_zero_lem_68, hoff⟩ := hu τ i
    have hf := schemes_curves_prop_lem_580 d.θ j hx'
    refine ⟨coeff_ne_zero_of_val_lem, fun j' => ⟨1, (hreg _).2 ?_, (hreg _).2 ?_⟩⟩ <;> rw [pow_one]
    · exact schemes_curves_prop_of_scheme_lem_858 hxx' ((hf (d.g j')).mul' complex_analytic_ne_zero_lem_68)
    · exact schemes_curves_prop_of_scheme_lem_858 hxx' (hoff _ (hf (d.g j')) fun z hz h_step_hyp_12788 =>
        d.val_iff_lem_182 j' z h_step_hyp_12788 j (hz.mem_open (V.artin_galois_eq_lem_7100 ⟨j / 2, hj⟩).1.isOpen hx'))
  · have h_exp_le_hyp_114 : (V.coord 0 / V.coord ⟨j / 2, hj⟩) ^ a * E ω =
        ∑ τ, c τ * (Matrix.of fun i l => d.deriv_sum_eq_of_coeff_lem l (u τ i) / u τ i).det := by
      have h := congrArg E hsum
      rw [map_smul, smul_eq_mul, map_sum] at h
      rw [h]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [map_smul, smul_eq_mul, matrix_det_eq_lem_224 hE]
    have h0 := V.core_arithmetic_ne_zero_lem_780 0
    have hb := V.core_arithmetic_ne_zero_lem_780 ⟨j / 2, hj⟩
    change E ω / V.schemesCurvesDef_318 d.θ j ^ a =
      ∑ τ, algebraMap k V.K (((d.θ : k) ^ (j.val % 2)) ^ a)⁻¹ * c τ *
        ∏ _e : Fin 1, (Matrix.of fun i l => d.deriv_sum_eq_of_coeff_lem l (u τ i) / u τ i).det
    simp only [Fin.prod_univ_one, mul_assoc, ← Finset.mul_sum, ← h_exp_le_hyp_114, schemesCurvesDef_318, schemesCurvesDef_662, map_inv₀,
      map_pow]
    field_simp
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp

end Arithmetic2.V.SchemeSetting

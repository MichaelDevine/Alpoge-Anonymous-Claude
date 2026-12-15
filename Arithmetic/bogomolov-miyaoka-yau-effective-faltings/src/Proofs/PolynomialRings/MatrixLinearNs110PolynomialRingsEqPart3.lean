import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEqPart3

namespace Arithmetic2.MilnorWood.MatrixLinearNs110
open Hyperbolic

section
variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {R : Subalgebra k K}

private theorem polynomial_rings_eq_lem_2170 (φ : PolynomialRingsNs1702 R) {a : K} (ha : a ∈ R) :
    φ.val a = (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ := by
  simp [PolynomialRingsNs1702.val, ha]

private theorem matrix_linear_eq_lem_1698 (φ : PolynomialRingsNs1702 R) {a b : K} (ha : a ∈ R) (hb : b ∈ R) :
    φ.val (a * b) = φ.val a * φ.val b := by
  rw [polynomial_rings_eq_lem_2170 φ (R.mul_mem ha hb), polynomial_rings_eq_lem_2170 φ ha, polynomial_rings_eq_lem_2170 φ hb]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

private theorem abs_ne_zero_lem_274 (φ : PolynomialRingsNs1702 R) {a : K} (ha : a ∈ R) (e : ℕ) : φ.val (a ^ e) = φ.val a ^ e := by
  induction e with
  | zero =>
    rw [pow_zero, pow_zero, polynomial_rings_eq_lem_2170 φ R.one_mem]
    exact map_one (show R →ₐ[k] ℂ from φ)
  | succ e ih => rw [pow_succ, matrix_linear_eq_lem_1698 φ (R.pow_mem ha e) ha, ih, pow_succ]

private theorem polynomial_rings_ne_zero_lem_342 (φ : PolynomialRingsNs1702 R) {a : K} (ha : a ∈ R) (ha' : a⁻¹ ∈ R) (h0 : a ≠ 0) : φ.val a ≠ 0 := by
  intro h
  have h1 := matrix_linear_eq_lem_1698 φ ha ha'
  rw [mul_inv_cancel₀ h0, h, zero_mul] at h1
  rw [polynomial_rings_eq_lem_2170 φ R.one_mem] at h1
  exact one_ne_zero ((map_one (show R →ₐ[k] ℂ from φ)).symm.trans h1)

omit [Algebra k ℂ] in
private theorem polynomial_rings_eq_lem_1286 {κ : Type} (g : κ → K) (f c : K) (h : Dominates k g f) :
    Dominates k (fun j => c * g j) (c * f) := by
  intro O hO
  obtain ⟨j, hj⟩ := h O hO
  exact ⟨j, by rw [map_mul, map_mul]; gcongr⟩

end

theorem polynomial_rings_eq_lem_4822 : IsCoreArithmeticEqPred1052 := by
  intro supp_coeff_le_of_mvpoly_poly_lem_80 hcp k K _ _ _ _ n ξ t Δ Z IsConvexMeasureExistsPred82 ι _ g f hg hf hdom
  obtain ⟨-, hrange, prop_fld_1244, zmodDef_48, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hcp k K n ξ t Δ Z IsConvexMeasureExistsPred82
  set R := mvpolyPolyMvpolyDef_406 ξ t Δ
  set δ := MvPolynomial.aeval ξ Δ
  have hδ : δ ∈ R := by
    have h1 : δ ∈ Algebra.adjoin k (Set.range ξ) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨Δ, rfl⟩
    exact Algebra.adjoin_mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _)) h1
  have prop_fld_1140 : δ⁻¹ ∈ R := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have core_arithmetic_eq_lem_7230 : ∀ᶠ e : ℕ in Filter.atTop, (∃ S : Polynomial (MvPolynomial (Fin n) k), mvpolyPolyDef_778 ξ t S = δ ^ e * f) ∧
      ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), mvpolyPolyDef_778 ξ t S = δ ^ e * g i :=
    (matrix_linear_eq_of_mvpoly_poly_lem_12 f hf).and (Filter.eventually_all.2 fun i => matrix_linear_eq_of_mvpoly_poly_lem_12 (g i) (hg i))
  obtain ⟨e, ⟨F, hF⟩, hG⟩ := core_arithmetic_eq_lem_7230.exists
  choose G hG using hG
  obtain ⟨B, hB⟩ := supp_coeff_le_of_mvpoly_poly_lem_80 k K ι n ξ t Δ Z F G IsConvexMeasureExistsPred82 (by
    simp only [hF, hG]
    exact polynomial_rings_eq_lem_1286 g f _ hdom)
  refine ⟨B, fun φ => ?_⟩
  have hp : (φ.suppCoeffDef ξ, φ.val t) ∈ Z.matrix_linear_nonempty_lem_12 := hrange ▸ ⟨φ, rfl⟩
  have hB' := hB _ hp
  have h_exp_hyp_160 : δ ^ e ∈ R := R.pow_mem hδ e
  rw [← (zmodDef_48 F).2 φ, hF, matrix_linear_eq_lem_1698 φ h_exp_hyp_160 hf, abs_ne_zero_lem_274 φ hδ] at hB'
  have h_step_hyp_258 : (fun j => abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 (G j)) (φ.suppCoeffDef ξ, φ.val t)) = fun j => φ.val δ ^ e * φ.val (g j) := by
    funext j
    rw [← (zmodDef_48 (G j)).2 φ, hG, matrix_linear_eq_lem_1698 φ h_exp_hyp_160 (hg j), abs_ne_zero_lem_274 φ hδ]
  rw [h_step_hyp_258] at hB'
  have coeff_ne_zero_of_val_lem : 0 < ‖φ.val δ ^ e‖ ^ 2 := by
    have := polynomial_rings_ne_zero_lem_342 φ hδ prop_fld_1140 prop_fld_1244
    exact pow_pos (norm_pos_iff.2 (pow_ne_zero _ this)) 2
  have h_step_hyp_41780 : matrixNormSumDef (fun j => φ.val δ ^ e * φ.val (g j)) = ‖φ.val δ ^ e‖ ^ 2 * matrixNormSumDef (φ.suppCoeffDef g) := by
    simp only [matrixNormSumDef, PolynomialRingsNs1702.suppCoeffDef, norm_mul, mul_pow, Finset.mul_sum]
  rw [h_step_hyp_41780, norm_mul, mul_pow, mul_left_comm] at hB'
  exact le_of_mul_le_mul_left hB' coeff_ne_zero_of_val_lem

end Arithmetic2.MilnorWood.MatrixLinearNs110

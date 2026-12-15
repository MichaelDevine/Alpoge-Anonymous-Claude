import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs220AbelianHeightsEq
import Proofs.MatrixLinear.MatrixLinearNs1150ArtinGalois52

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.J.AbelianHeightsNs220

open UpperHalfPlane ModularForm
open scoped MatrixGroups

noncomputable section

theorem riemann_zeta_ne_zero_lem_4 : (60 * (2 * riemannZeta 4)) ^ 3 = 27 * (140 * (2 * riemannZeta 6)) ^ 2 ∧
    140 * (2 * riemannZeta 6) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [riemannZeta_four, AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.riemann_zeta_eq_lem_10]
    ring
  · rw [AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.riemann_zeta_eq_lem_10]
    have hπ : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (by norm_num)
      (mul_ne_zero (by norm_num) (div_ne_zero (pow_ne_zero 6 hπ) (by norm_num)))

theorem matrix_linear_ne_zero_lem_720 (τ : ℍ) (h : 0 < ((τ : ℂ) / 1).im) :
    (AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrixLinearDef_1546 1 τ h).g₂ ^ 3 - 27 * (AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrixLinearDef_1546 1 τ h).g₃ ^ 2 ≠ 0 ∧
      PolynomialRingsNs360.P.combinatoricsGraphDef_230 (AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrixLinearDef_1546 1 τ h) = PolynomialRingsNs360.discrDef_12 τ := by
  obtain ⟨hα, hβ⟩ := riemann_zeta_ne_zero_lem_4
  set α : ℂ := 60 * (2 * riemannZeta 4) with h_step_hyp_17980
  set β : ℂ := 140 * (2 * riemannZeta 6) with h_step_hyp_31898
  have hG := AbelianHeightsNs446.MatrixLinearNs1640.matrix_linear_eq_lem_3188 (AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrixLinearDef_1546 1 τ h) τ rfl rfl
  have hA : (AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrixLinearDef_1546 1 τ h).g₂ = α * E₄ τ := by
    rw [PeriodPair.g₂, hG.1, h_step_hyp_17980]
    ring
  have hB : (AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrixLinearDef_1546 1 τ h).g₃ = β * E₆ τ := by
    rw [PeriodPair.g₃, hG.2, h_step_hyp_31898]
    ring
  have core_arithmetic_eq_lem_23628 : E₆ τ ^ 2 = E₄ τ ^ 3 - 1728 * discriminant τ := by
    rw [discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  have hΔ := discriminant_ne_zero τ
  have hd : (α * E₄ τ) ^ 3 - 27 * (β * E₆ τ) ^ 2 = 27 * 1728 * β ^ 2 * discriminant τ := by
    linear_combination E₄ τ ^ 3 * hα - 27 * β ^ 2 * core_arithmetic_eq_lem_23628
  have core_arithmetic_exists_lem_828 : 27 * 1728 * β ^ 2 * discriminant τ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hβ)) hΔ
  refine ⟨by rw [hA, hB, hd]; exact core_arithmetic_exists_lem_828, ?_⟩
  rw [PolynomialRingsNs360.P.combinatoricsGraphDef_230, hA, hB, hd, PolynomialRingsNs360.discrDef_12, div_eq_div_iff core_arithmetic_exists_lem_828 hΔ]
  linear_combination 1728 * E₄ τ ^ 3 * discriminant τ * hα

theorem matrix_linear_eq_lem_6056 (L L' : PeriodPair) (s : ℂ) (hs : s ≠ 0) (h1 : L'.ω₁ = s * L.ω₁)
    (h2 : L'.ω₂ = s * L.ω₂) :
    L'.g₂ ^ 3 - 27 * L'.g₃ ^ 2 = s⁻¹ ^ 12 * (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) ∧
      PolynomialRingsNs360.P.combinatoricsGraphDef_230 L' = PolynomialRingsNs360.P.combinatoricsGraphDef_230 L := by
  obtain ⟨e2, matrix_linear_eq_lem_9940⟩ := AbelianHeightsNs446.MatrixLinearNs1640.matrix_linear_eq_lem_2602 L L' s hs h1 h2
  have hu : s⁻¹ ^ 12 ≠ 0 := pow_ne_zero _ (inv_ne_zero hs)
  refine ⟨by rw [e2, matrix_linear_eq_lem_9940]; ring, ?_⟩
  rw [PolynomialRingsNs360.P.combinatoricsGraphDef_230, PolynomialRingsNs360.P.combinatoricsGraphDef_230, e2, matrix_linear_eq_lem_9940,
    show 1728 * (s⁻¹ ^ 4 * L.g₂) ^ 3 = s⁻¹ ^ 12 * (1728 * L.g₂ ^ 3) by ring,
    show (s⁻¹ ^ 4 * L.g₂) ^ 3 - 27 * (s⁻¹ ^ 6 * L.g₃) ^ 2 =
      s⁻¹ ^ 12 * (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) by ring,
    mul_div_mul_left _ _ hu]

theorem matrix_linear_ne_zero_lem_784 (L : PeriodPair) (h : 0 < (L.ω₂ / L.ω₁).im) :
    L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 ∧ PolynomialRingsNs360.P.combinatoricsGraphDef_230 L = PolynomialRingsNs360.artinGaloisDef_834 (L.ω₂ / L.ω₁) := by
  have h1 := AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrix_linear_ne_zero_lem_506 L
  let τ : ℍ := ⟨L.ω₂ / L.ω₁, h⟩
  have hτ : 0 < ((τ : ℂ) / 1).im := by
    rw [div_one]
    exact τ.im_pos
  obtain ⟨hd, hj⟩ := matrix_linear_ne_zero_lem_720 τ hτ
  obtain ⟨sd, sj⟩ := matrix_linear_eq_lem_6056 (AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrixLinearDef_1546 1 τ hτ) L L.ω₁ h1
    (show L.ω₁ = L.ω₁ * 1 by ring) (show L.ω₂ = L.ω₁ * (L.ω₂ / L.ω₁) by field_simp)
  refine ⟨by rw [sd]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h1)) hd, ?_⟩
  rw [sj, hj]
  exact (PolynomialRingsNs360.norm_iff_lem_6 τ).symm

theorem tensor_liouville_eq_lem_158 (L L' : PeriodPair) (h : L.lattice = L'.lattice) : L.g₂ = L'.g₂ ∧ L.g₃ = L'.g₃ := by
  refine ⟨?_, ?_⟩
  · rw [PeriodPair.g₂, PeriodPair.g₂, AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrix_linear_eq_lem_11366 L L' h]
  · rw [PeriodPair.g₃, PeriodPair.g₃, AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrix_linear_eq_lem_11366 L L' h]

theorem matrix_linear_ne_zero_lem_192 (L : PeriodPair) : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
  obtain ⟨L', hL, hpos⟩ := AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrix_linear_lt_lem L
  obtain ⟨e2, matrix_linear_eq_lem_9940⟩ := tensor_liouville_eq_lem_158 L L' hL.symm
  rw [e2, matrix_linear_eq_lem_9940]
  exact (matrix_linear_ne_zero_lem_784 L' hpos).1

theorem matrix_linear_eq_lem_4604 (L : PeriodPair) (l : ℂ) (h : AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) = AbelianHeightsNs446.f l) :
    PolynomialRingsNs360.P.combinatoricsGraphDef_230 L = (AbelianHeightsNs446.CoreArithmeticNs2748 l).c₄ ^ 3 / (AbelianHeightsNs446.CoreArithmeticNs2748 l).Δ := by
  rw [← AbelianHeightsNs446.MatrixLinearNs1640.U.abelian_heights_eq_lem_2520 L l h]
  have hc : (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 l)).c₄ = 12 * L.g₂ := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652]
    ring
  have hD : (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 l)).Δ = L.g₂ ^ 3 - 27 * L.g₃ ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652]
    ring
  rw [hc, hD, PolynomialRingsNs360.P.combinatoricsGraphDef_230]
  ring

theorem matrix_linear_ne_zero_lem_856 (L L' : PeriodPair) (hj : PolynomialRingsNs360.P.combinatoricsGraphDef_230 L = PolynomialRingsNs360.P.combinatoricsGraphDef_230 L') :
    ∃ s : ℂ, s ≠ 0 ∧ (L'.lattice : Set ℂ) = (fun z => s * z) '' (L.lattice : Set ℂ) := by
  obtain ⟨L1, val_fld_5668, hpos⟩ := AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrix_linear_lt_lem L
  obtain ⟨e2, matrix_linear_eq_lem_9940⟩ := tensor_liouville_eq_lem_158 L L1 val_fld_5668.symm
  have hA := matrix_linear_ne_zero_lem_192 L1
  have ha := matrix_linear_ne_zero_lem_192 L'
  have hr : L1.g₂ ^ 3 * L'.g₃ ^ 2 = L'.g₂ ^ 3 * L1.g₃ ^ 2 := by
    have h0 := hj
    rw [PolynomialRingsNs360.P.combinatoricsGraphDef_230, PolynomialRingsNs360.P.combinatoricsGraphDef_230, e2, matrix_linear_eq_lem_9940, div_eq_div_iff hA ha] at h0
    linear_combination (-1 / 46656 : ℂ) * h0
  obtain ⟨s, hs, det_eq_lem_132, h_le_hyp_13608⟩ := AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrix_linear_ne_zero_lem_292 _ _ _ _
    (fun h => hA (sub_eq_zero.mpr h)) (fun h => ha (sub_eq_zero.mpr h)) hr
  have hp : 0 < ((s * L1.ω₂) / (s * L1.ω₁)).im := by
    rw [mul_div_mul_left _ _ hs]
    exact hpos
  obtain ⟨f2, linear_recurrence_eq_lem_228⟩ := AbelianHeightsNs446.MatrixLinearNs1640.matrix_linear_eq_lem_2602 L1 (AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrixLinearDef_1546 _ _ hp) s hs rfl rfl
  have h_step_hyp_7594 : (AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrixLinearDef_1546 _ _ hp).lattice = L'.lattice :=
    PolynomialRingsNs360.J.abelian_heights_eq_lem_216 _ L' (by rw [f2, det_eq_lem_132]) (by rw [linear_recurrence_eq_lem_228, h_le_hyp_13608])
  refine ⟨s, hs, ?_⟩
  rw [← h_step_hyp_7594, ← val_fld_5668]
  have mvpoly_poly_coeff_eq_lem_106 : (AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrixLinearDef_1546 _ _ hp).lattice =
      L1.lattice.map (LinearMap.mulLeft ℤ s) := by
    rw [PeriodPair.lattice, PeriodPair.lattice, Submodule.map_span, Set.image_pair]
    rfl
  rw [mvpoly_poly_coeff_eq_lem_106, Submodule.map_coe]
  rfl

theorem matrix_linear_eq_zero_lem_1058 (τ : ℍ) {a b : ℤ} (h : (a : ℂ) * (τ : ℂ) + b = 0) : a = 0 ∧ b = 0 := by
  have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at core_arithmetic_eq_of_has_deriv_lem
  have ha : a = 0 := by
    rcases mul_eq_zero.mp core_arithmetic_eq_of_has_deriv_lem with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 (ne_of_gt τ.im_pos)
  refine ⟨ha, ?_⟩
  rw [ha] at h
  simpa using h

theorem matrix_linear_lt_lem_280 : PolynomialRingsNs360.P.IsCombinatoricsGraphExistsPred36 := by
  intro τ τ' hj
  have hτ : 0 < ((τ : ℂ) / 1).im := by
    rw [div_one]
    exact τ.im_pos
  have hτ' : 0 < ((τ' : ℂ) / 1).im := by
    rw [div_one]
    exact τ'.im_pos
  obtain ⟨s, hs, hL⟩ := matrix_linear_ne_zero_lem_856 (AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrixLinearDef_1546 1 τ hτ)
    (AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrixLinearDef_1546 1 τ' hτ') (by rw [(matrix_linear_ne_zero_lem_720 τ hτ).2, (matrix_linear_ne_zero_lem_720 τ' hτ').2, hj])
  have m1 : (1 : ℂ) ∈ (fun z => s * z) '' ((AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrixLinearDef_1546 1 τ hτ).lattice : Set ℂ) := by
    rw [← hL]
    exact PeriodPair.ω₁_mem_lattice _
  have log_sum_prod_exists_lem : (τ' : ℂ) ∈ (fun z => s * z) '' ((AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrixLinearDef_1546 1 τ hτ).lattice : Set ℂ) := by
    rw [← hL]
    exact PeriodPair.ω₂_mem_lattice _
  have abelian_heights_eq_lem_2914 : s ∈ ((AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrixLinearDef_1546 1 τ' hτ').lattice : Set ℂ) := by
    rw [hL]
    exact ⟨1, PeriodPair.ω₁_mem_lattice _, mul_one s⟩
  have val_fld_1812 : s * (τ : ℂ) ∈ ((AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrixLinearDef_1546 1 τ' hτ').lattice : Set ℂ) := by
    rw [hL]
    exact ⟨τ, PeriodPair.ω₂_mem_lattice _, rfl⟩
  obtain ⟨x1, hx1, e1⟩ := m1
  obtain ⟨core_arithmetic_le_lem_5742, hx2, e2⟩ := log_sum_prod_exists_lem
  obtain ⟨p, q, hpq⟩ := PeriodPair.mem_lattice.mp hx1
  obtain ⟨r, t, log_height_finrank_eq_zero_of_mvpoly_poly_lem⟩ := PeriodPair.mem_lattice.mp hx2
  obtain ⟨h_step_hyp_12540, n1, h3⟩ := PeriodPair.mem_lattice.mp abelian_heights_eq_lem_2914
  obtain ⟨h_step_hyp_59498, polynomial_rings_not_lem_24, h4⟩ := PeriodPair.mem_lattice.mp val_fld_1812
  change (p : ℂ) * 1 + q * τ = x1 at hpq
  change (r : ℂ) * 1 + t * τ = core_arithmetic_le_lem_5742 at log_height_finrank_eq_zero_of_mvpoly_poly_lem
  change (h_step_hyp_12540 : ℂ) * 1 + n1 * τ' = s at h3
  change (h_step_hyp_59498 : ℂ) * 1 + polynomial_rings_not_lem_24 * τ' = s * τ at h4
  have CoreArithmeticNs3744 : s * ((p : ℂ) + q * τ) = 1 := by rw [← e1, ← hpq, mul_one]
  have E2 : s * ((r : ℂ) + t * τ) = τ' := by rw [← e2, ← log_height_finrank_eq_zero_of_mvpoly_poly_lem, mul_one]
  have core_arithmetic_le_lem_4728 := matrix_linear_eq_zero_lem_1058 τ' (a := r * n1 + t * polynomial_rings_not_lem_24 - 1) (b := r * h_step_hyp_12540 + t * h_step_hyp_59498) (by
    push_cast
    linear_combination (r : ℂ) * h3 + (t : ℂ) * h4 + E2)
  have core_arithmetic_le_lem_2850 := matrix_linear_eq_zero_lem_1058 τ' (a := p * n1 + q * polynomial_rings_not_lem_24) (b := p * h_step_hyp_12540 + q * h_step_hyp_59498 - 1) (by
    push_cast
    linear_combination (p : ℂ) * h3 + (q : ℂ) * h4 + CoreArithmeticNs3744)
  have diff_det_eq_of_matrix_lem_6 : (t * p - r * q) * (polynomial_rings_not_lem_24 * h_step_hyp_12540 - h_step_hyp_59498 * n1) = 1 := by
    have ha : r * n1 + t * polynomial_rings_not_lem_24 = 1 := by linarith [core_arithmetic_le_lem_4728.1]
    have hb : r * h_step_hyp_12540 + t * h_step_hyp_59498 = 0 := core_arithmetic_le_lem_4728.2
    have hc : p * n1 + q * polynomial_rings_not_lem_24 = 0 := core_arithmetic_le_lem_2850.1
    have hd : p * h_step_hyp_12540 + q * h_step_hyp_59498 = 1 := by linarith [core_arithmetic_le_lem_2850.2]
    linear_combination (p * h_step_hyp_12540 + q * h_step_hyp_59498) * ha + hd - (r * h_step_hyp_12540 + t * h_step_hyp_59498) * hc
  have matrix_linear_eq_lem_7668 : t * p - r * q = 1 ∨ t * p - r * q = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one diff_det_eq_of_matrix_lem_6
  have key : (τ' : ℂ) * ((p : ℂ) + q * τ) = r + t * τ := by
    linear_combination ((r : ℂ) + t * τ) * CoreArithmeticNs3744 - ((p : ℂ) + q * τ) * E2
  have h_eq_hyp_4972 := congrArg Complex.re key
  have matrix_linear_prop_of_matrix_lem_116 := congrArg Complex.im key
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero, add_zero, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im] at h_eq_hyp_4972 matrix_linear_prop_of_matrix_lem_116
  have hsq : τ'.im * (((p : ℝ) + q * τ.re) ^ 2 + (q * τ.im) ^ 2) = ((t : ℝ) * p - r * q) * τ.im := by
    linear_combination ((p : ℝ) + q * τ.re) * matrix_linear_prop_of_matrix_lem_116 - (q : ℝ) * τ.im * h_eq_hyp_4972
  have h_step_hyp_29404 : t * p - r * q = 1 := by
    rcases matrix_linear_eq_lem_7668 with h | h
    · exact h
    · exfalso
      have hr : ((t : ℝ) * p - r * q) = -1 := by exact_mod_cast h
      rw [hr] at hsq
      have := τ.im_pos
      have := τ'.im_pos
      nlinarith [sq_nonneg ((p : ℝ) + q * τ.re), sq_nonneg ((q : ℝ) * τ.im)]
  have hw : (p : ℂ) + q * τ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at CoreArithmeticNs3744
    exact zero_ne_one CoreArithmeticNs3744
  let γ : SL(2, ℤ) := ⟨!![t, r; q, p], by rw [Matrix.det_fin_two_of]; exact h_step_hyp_29404⟩
  refine ⟨γ, UpperHalfPlane.ext ?_⟩
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [γ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast,
    Complex.ofReal_intCast]
  rw [eq_div_iff (by rw [add_comm]; exact hw)]
  linear_combination key

theorem matrix_linear_eq_lem_5888 : PolynomialRingsNs360.P.IsCombinatoricsGraphExistsPred34 :=
  ⟨fun L h => (matrix_linear_ne_zero_lem_784 L h).2, matrix_linear_eq_lem_4604, matrix_linear_ne_zero_lem_856⟩

end

end PolynomialRingsNs360.J.AbelianHeightsNs220

namespace PolynomialRingsNs360.J

theorem matrix_linear_eq_lem_10262 : PolynomialRingsNs360.P.IsCombinatoricsGraphExistsPred34 := AbelianHeightsNs220.matrix_linear_eq_lem_5888

theorem matrix_linear_eq_lem_12044 : PolynomialRingsNs360.P.IsCombinatoricsGraphExistsPred36 := AbelianHeightsNs220.matrix_linear_lt_lem_280

theorem matrix_linear_eq_lem_11888 : PolynomialRingsNs360.P.CoreArithmeticNs2978 := ⟨abelian_heights_eq_lem_216, matrix_linear_eq_lem_10262, matrix_linear_eq_lem_12044⟩

end PolynomialRingsNs360.J

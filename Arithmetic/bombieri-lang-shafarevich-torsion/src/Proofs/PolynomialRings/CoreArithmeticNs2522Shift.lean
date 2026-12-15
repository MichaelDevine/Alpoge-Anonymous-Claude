import Proofs.ConvexMeasure.CoreArithmeticNs2522ConvexMeasureEq
import Proofs.ComplexAnalytic.CoreArithmeticNs2522CoreArithmeticLe
import Proofs.PolynomialRings.CoreArithmeticNs2522MatrixIff8
import Proofs.CoreArithmetic.CoreArithmeticUnitPart2

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Arithmetic2.AbelianHeights MvPolynomial

variable {g : ℕ} {ι : Type} [Fintype ι] {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem ComplexAnalyticNs28.shift (h : ComplexAnalyticNs28 f Λ) (v : Fin g → ℂ) : ComplexAnalyticNs28 (fun z => f (z + v)) Λ := by
  obtain ⟨K, hK, cover⟩ := h.compact
  refine ⟨h.differentiable.comp (differentiable_id.add_const v), fun _ => h.ne_zero _, fun z t c e => ?_,
    fun z w => by rw [h.fibre, add_sub_add_right_eq_sub], K, hK, cover⟩
  rw [fderiv_comp_add_right] at e
  exact h.deriv_eq_zero_fld _ _ _ e

private theorem polynomial_rings_eq_lem_6624 (h : MatrixLinearNs1282 Ω) (w : Fin g → ℂ) : ∃ d : ℂ, d ≠ 0 ∧ ∀ b : MatrixLinearNs1568 (Fin g) 2,
    matrixMatrixDef_128 2 Ω ((2 : ℂ) • w) b = d * coreArithmeticDef_2526 b * abelianHeightsDef_556 2 Ω w b := by
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  obtain ⟨a, rfl⟩ := P.surjective w
  obtain ⟨c, c₀, hc⟩ := polynomial_rings_ne_zero_lem_350 h a
  obtain ⟨d, d₀, hd⟩ := convex_measure_eq_lem_4886 (M := 2) h ((2 : ℝ) • a)
  refine ⟨d * c, mul_ne_zero d₀ c₀, fun b => ?_⟩
  have e := hd b
  rw [matrix_linear_eq_lem_5394, Complex.ofReal_ofNat, hc, Pi.smul_apply, smul_eq_mul] at e
  rw [hP, matrixMatrixDef_128, e]
  ring

private theorem polynomial_rings_eq_lem_3992 (h : MatrixLinearNs1282 Ω) (h' : MatrixLinearNs1282 Ω') (w w' : Fin g → ℂ) :
    IsMatrixExistsPred224 2 Ω Ω' ((2 : ℂ) • w) ((2 : ℂ) • w') ↔ ∃ a : ℂ, abelianHeightsDef_556 2 Ω w = a • abelianHeightsDef_556 2 Ω' w' := by
  obtain ⟨d, d₀, hd⟩ := polynomial_rings_eq_lem_6624 h w
  obtain ⟨d', d₁, hd'⟩ := polynomial_rings_eq_lem_6624 h' w'
  constructor
  · rintro ⟨κ, inf_place_fld_8, e⟩
    refine ⟨d' / (κ * d), funext fun b => ?_⟩
    have e₁ := congrFun e b
    have n : coreArithmeticDef_2526 b ≠ 0 := matrix_linear_ne_zero_lem_362 _
    rw [Pi.smul_apply, hd, hd', smul_eq_mul] at e₁
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero inf_place_fld_8 d₀)]
    exact mul_left_cancel₀ n (by linear_combination -e₁)
  · rintro ⟨a, e⟩
    have a₀ : a ≠ 0 := fun o => (polynomial_rings_eq_lem_1352 h).ne_zero w (by rw [e, o, zero_smul])
    refine ⟨d' / (d * a), div_ne_zero d₁ (mul_ne_zero d₀ a₀), funext fun b => ?_⟩
    rw [Pi.smul_apply, hd, hd', e, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp

theorem core_arithmetic_eq_lem_11458 : IsMatrixExistsPred10 := by
  intro g Ω Ω' h h' k
  have det_eq_lem_278 (z : Fin g → ℂ) : (2 : ℂ) • (2 : ℂ)⁻¹ • z = z := smul_inv_smul₀ two_ne_zero z
  have k₁ (w) : ∃ w', ∃ a : ℂ, abelianHeightsDef_556 2 Ω w = a • abelianHeightsDef_556 2 Ω' w' := by
    obtain ⟨z', e⟩ := k ((2 : ℂ) • w)
    exact ⟨_, (polynomial_rings_eq_lem_3992 h h' w _).1 (det_eq_lem_278 z' ▸ e)⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := k₁ 0
  obtain ⟨T, -, hT⟩ := (polynomial_rings_eq_lem_1352 h).complex_analytic_eq_lem_242 ((polynomial_rings_eq_lem_1352 h').shift v)
    (fun w => by
      obtain ⟨w', e⟩ := k₁ w
      exact ⟨w' - v, by rwa [sub_add_cancel]⟩) (by rwa [zero_add])
  refine ⟨LinearMap.toMatrix' T.toLinearMap, (2 : ℂ) • v, fun z => ?_⟩
  have e := (polynomial_rings_eq_lem_3992 h h' _ _).2 (hT ((2 : ℂ)⁻¹ • z))
  rwa [smul_add, map_smul, det_eq_lem_278, det_eq_lem_278, ← LinearEquiv.coe_toLinearMap, ← LinearMap.toMatrix'_mulVec] at e

end CoreArithmeticNs2522

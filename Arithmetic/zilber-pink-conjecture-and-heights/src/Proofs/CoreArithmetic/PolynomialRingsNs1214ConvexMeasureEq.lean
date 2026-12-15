import Proofs.PolynomialRings.MatrixLinearNs44CutOutIn
import Proofs.MatrixLinear.AbelianHeightsNs16LogSuppCoeff

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs44.PolynomialRingsNs1214
open Matrix Complex Set MatrixLinearNs642.B MatrixLinearNs642.MatrixLinearNs1136 PureShimura.AbelianHeightsNs16
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2)

theorem convex_measure_eq_lem_2560 : IsArtinGaloisEqPred1204 := fun lv fr ho D => by
  obtain ⟨B, T, d, c, c0, matrix_linear_eq_lem_6810, ⟨E, e⟩, h⟩ := fr D
  have matrixLinearDef_510 : ∀ (F : Matrix (Fin D.n) (Fin (PureShimura.matrixLinearDef_510 D.L D.y₀)) ℂ) (u : CoreArithmeticNs1920 (PureShimura.matrixLinearDef_510 D.L D.y₀) ℂ), d (F * u :) = d F * u.det := fun F u =>
    (e _).trans (((congrArg det (Matrix.mul_assoc E F u).symm).trans (det_mul _ _)).trans (congrArg (· * _) (e F).symm))
  refine ⟨fun y => matrix_norm_sum_eq_lem D B y, fun y u => (h y u).1, fun y F b => ?_, fun Γ le k => ⟨fun f a => ?_, fun f a l ⟨C, hC⟩ => ?_⟩⟩
  · obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, -⟩ := ((h y b.1).2.2.2.2.2 F b).2
    refine ⟨w.det⁻¹, inv_ne_zero polynomial_rings_lt_lem_158, fun Γ k f a => (congrArg f abelianHeightsDef_260).trans ?_⟩
    rw [inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero k polynomial_rings_lt_lem_158), mul_comm]
    exact a.wt _ _ (h y b.1).1 w polynomial_rings_lt_lem_158
  · obtain ⟨C, hC⟩ := a.bdd
    refine ⟨⟨_, a.holo.differentiableOn.comp (f := fun ξ i j => (D.e2 ξ * of B) i j) (fun ξ _ =>
      ((matrix_linear_eq_lem_8102 ξ).mul (MatrixLinearNs642.MatrixLinearNs1470.CombinatoricsGraphNs1064.const _)).coreArithmeticDef_34.differentiableAt.differentiableWithinAt)
      (forall_mem_image.2 fun y u => ⟨y, (h y u).1⟩), fun _ _ => rfl⟩, fun γ v y u => ?_, C / c ^ k, fun y u => ?_⟩
    · have u' := polynomial_rings_mem_lem_578 lv (le v) u
      obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38⟩ := ((h _ u').2.2.2.2.2 _ (matrix_linear_prop_lem_1724 (polynomial_rings_eq_lem_90 lv (le v)) (h y u).1)).2
      exact (a.wt _ _ (h _ u').1 w polynomial_rings_lt_lem_158).symm.trans ((mul_comm _ _).trans (congrArg₂ (· ^ k * ·)
        (complexAnalyticDef_38.symm.trans ((h y u).2.2.2.2.1 _)) ((congrArg f abelianHeightsDef_260.symm).trans (a.inv γ v y _ (h y u).1))))
    · rw [le_div_iff₀ (by positivity), mul_assoc, ← mul_pow, mul_comm _ c, ← (h y u).2.2.2.1]
      exact hC y _ (h y u).1
  · obtain ⟨φ, p1, p2⟩ := ((ho D).2.1 f a).2.1
    have v : ∀ y F, IsFrame D.L D.y₀ y F → φ (T F) = f y ∧ d F ≠ 0 := fun y F b =>
      have := (h y b.1).2.2.2.2.2 F b
      ⟨(congrArg φ this.1).trans (p2 y b.1).symm, this.2.elim fun _ w => w.2.2.trans_ne w.1⟩
    refine ⟨fun F => φ (T F) / d F ^ k, ⟨fun F ⟨y, b⟩ => (((p1 _ ⟨y, b.1, ((h y b.1).2.2.2.2.2 F b).1.symm⟩).comp
      ((matrix_linear_eq_lem_6810 F).2 (v y F b).2)).div ((matrix_linear_eq_lem_6810 F).1.pow k) (pow_ne_zero _ (v y F b).2)).analyticWithinAt, fun y F b u u0 => ?_,
      fun γ t y F b => ?_, C * c ^ k, fun y F b => ?_⟩, fun y u => ?_⟩
    · rw [(v y _ (det_norm_eq_of_matrix_lem_4 b u0)).1, (v y F b).1, matrixLinearDef_510, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ u0)]
      rfl
    · obtain ⟨w, -, abelianHeightsDef_260, complexAnalyticDef_38⟩ := ((h y b.1).2.2.2.2.2 F b).2
      obtain ⟨a1, a2⟩ := v _ _ (matrix_linear_prop_lem_1724 (polynomial_rings_eq_lem_90 lv (le t)) b)
      have a3 : d (artinGaloisDef_1108 ℂ γ * of F :) = D.detDef_26 (IsAbsPropPred2 D γ) y * d F :=
        (congrArg d ((congrArg (artinGaloisDef_1108 ℂ γ * ·) abelianHeightsDef_260).trans (Matrix.mul_assoc _ _ w).symm)).trans
          ((matrixLinearDef_510 _ w).trans (congrArg₂ (· * ·) ((h y b.1).2.2.2.2.1 _) complexAnalyticDef_38.symm))
      rw [a3] at a2
      rw [a1, a3, (v y F b).1, l γ t y b.1, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (left_ne_zero_of_mul a2))]
    · obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38⟩ := ((h y b.1).2.2.2.2.2 F b).2
      have := norm_pos_iff.2 polynomial_rings_lt_lem_158
      have g : ‖((of F)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * of F).det‖ = ‖w.det‖ ^ 2 * (c * CombinatoricsGraphNs1064.matrixMatrixDef_4 D y) :=
        (congrArg (fun G : Matrix (Fin D.n) (Fin (PureShimura.matrixLinearDef_510 D.L D.y₀)) ℂ => ‖(Gᴴ * matrix_linear_mem_lem_2370 D.L ℂ * G).det‖) abelianHeightsDef_260).trans
          ((MatrixLinearNs642.MatrixLinearNs1136.matrixMatrixDef_4 (matrix_norm_sum_eq_lem D B y) w).trans (congrArg (‖w.det‖ ^ 2 * ·) (h y b.1).2.2.2.1))
      have e2 : (‖w.det‖ ^ 2) ^ k = (‖w.det‖ ^ k) ^ 2 := pow_right_comm _ _ _
      show ‖φ (T F) / d F ^ k‖ ^ 2 * ‖((of F)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * of F).det‖ ^ k ≤ _
      rw [(v y F b).1, g, complexAnalyticDef_38, norm_div, norm_pow]
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (hC y b.1) (by positivity))
      rw [mul_pow, mul_pow, div_pow, e2, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      ring
    · obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38⟩ := ((h y u).2.2.2.2.2 _ (h y u).1).2
      have o := mul_left_cancel₀ (v y _ (h y u).1).2 (((matrixLinearDef_510 _ w).symm.trans (congrArg d abelianHeightsDef_260.symm)).trans (mul_one _).symm)
      show φ (T (matrix_norm_sum_eq_lem D B y)) / d (matrix_norm_sum_eq_lem D B y) ^ k = _
      rw [(v y _ (h y u).1).1, complexAnalyticDef_38.trans o, one_pow, div_one]

end PureShimura.MatrixLinearNs44.PolynomialRingsNs1214

import Proofs.MatrixLinear.BMatrixLinearExpansion
import Proofs.MatrixLinear.AbelianHeightsNs16LogSuppCoeff

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B
open Matrix Complex Set PureShimura PureShimura.AbelianHeightsNs16 MatrixLinearNs642.B MatrixLinearNs642.MatrixLinearNs1136
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2 AbelianHeightsNs314)

theorem convex_measure_eq_lem_2560 (lv : F.CanonicalHeights) (fr : IsMatrixLinearExistsPred404) (ho : IsAnalyticContNormExistsPred) : IsAbsIffPred12 := fun D Γ le k Z => by
  obtain ⟨B, T, d, c, c0, matrix_linear_eq_lem_6810, ⟨E, e⟩, h⟩ := fr D
  have matrixLinearDef_510 : ∀ (F : Matrix (Fin D.n) (Fin (PureShimura.matrixLinearDef_510 D.L D.y₀)) ℂ) (u : CoreArithmeticNs1920 (PureShimura.matrixLinearDef_510 D.L D.y₀) ℂ), d (F * u :) = d F * u.det := fun F u =>
    (e _).trans (((congrArg det (Matrix.mul_assoc E F u).symm).trans (det_mul _ _)).trans (congrArg (· * _) (e F).symm))
  have up : ∀ f, IsForm D.L D.y₀ Γ k f → (D.ComplexAnalyticNs154 (fun y => f (matrix_norm_sum_eq_lem D B y)) ∧ CoreArithmeticNs1810 D Γ k (fun y => f (matrix_norm_sum_eq_lem D B y)) ∧
      AbelianHeightsNs314 D k fun y => f (matrix_norm_sum_eq_lem D B y)) ∧ ∀ y ∈ D.X, f (matrix_norm_sum_eq_lem D B y) = 0 ↔ ∀ F, IsFrame D.L D.y₀ y F → f F = 0 := fun f a => by
    obtain ⟨C, hC⟩ := a.bdd
    refine ⟨⟨⟨_, a.holo.differentiableOn.comp (f := fun ξ i j => (D.e2 ξ * of B) i j) (fun ξ _ =>
      ((matrix_linear_eq_lem_8102 ξ).mul (MatrixLinearNs642.MatrixLinearNs1470.CombinatoricsGraphNs1064.const _)).coreArithmeticDef_34.differentiableAt.differentiableWithinAt)
      (forall_mem_image.2 fun y u => ⟨y, (h y u).1⟩), fun _ _ => rfl⟩, fun γ v y u => ?_, C / c ^ k, fun y u => ?_⟩,
      fun y u => ⟨fun z F b => ?_, fun z => z _ (h y u).1⟩⟩
    · have u' := polynomial_rings_mem_lem_578 lv (le v) u
      obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38⟩ := ((h _ u').2.2.2.2.2 _ (matrix_linear_prop_lem_1724 (polynomial_rings_eq_lem_90 lv (le v)) (h y u).1)).2
      exact (a.wt _ _ (h _ u').1 w polynomial_rings_lt_lem_158).symm.trans ((mul_comm _ _).trans (congrArg₂ (· ^ k * ·)
        (complexAnalyticDef_38.symm.trans ((h y u).2.2.2.2.1 _)) ((congrArg f abelianHeightsDef_260.symm).trans (a.inv γ v y _ (h y u).1))))
    · rw [le_div_iff₀ (by positivity), mul_assoc, ← mul_pow, mul_comm _ c, ← (h y u).2.2.2.1]
      exact hC y _ (h y u).1
    · obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, -⟩ := ((h y u).2.2.2.2.2 F b).2
      exact (congrArg f abelianHeightsDef_260).trans ((mul_eq_zero_iff_right (pow_ne_zero k polynomial_rings_lt_lem_158)).1 ((a.wt _ _ (h y u).1 w polynomial_rings_lt_lem_158).trans z))
  have deriv_norm_integral_le_lem_2 : ∀ f, D.ComplexAnalyticNs154 f → CoreArithmeticNs1810 D Γ k f → AbelianHeightsNs314 D k f → ∃ f', IsForm D.L D.y₀ Γ k f' ∧ ∀ y ∈ D.X, f y = 0 ↔ f' (matrix_norm_sum_eq_lem D B y) = 0 := by
    rintro f a l ⟨C, hC⟩
    obtain ⟨φ, p1, p2⟩ := ((ho D).2.1 f a).2.1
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
    · simp only [(v y _ (h y u).1).1, div_eq_zero_iff, pow_ne_zero k (v y _ (h y u).1).2, or_false]
  exact ⟨fun ⟨f, a, e⟩ => ⟨_, (up f a).1.1, (up f a).1.2.1, (up f a).1.2.2, e.trans (Set.ext fun y => and_congr_right fun u =>
    ((up f a).2 y u).symm)⟩, fun ⟨f, a, l, b, e⟩ => (deriv_norm_integral_le_lem_2 f a l b).imp fun f' w => ⟨w.1, e.trans (Set.ext fun y => and_congr_right fun u =>
      (w.2 y u).trans ((up f' w.1).2 y u))⟩⟩
end PureShimuraBounds.B

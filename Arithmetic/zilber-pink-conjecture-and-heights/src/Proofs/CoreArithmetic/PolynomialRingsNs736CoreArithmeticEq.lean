import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.MatrixLinear.KMatrixLinearEqPart6

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736
open PureShimura PureShimura.PolynomialRingsNs280 K K.P Filter Matrix
open CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4)

theorem core_arithmetic_eq_lem_24472 {R : ℕ} (j : ℕ) : A 1 (A j R) = A (j + 1) R := by
  unfold A; rw [← Function.iterate_add_apply, Nat.add_comm]

theorem core_arithmetic_eq_lem_11226 {F : ℕ → ℕ} (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (g : PolynomialRingsNs712 F) : IsDiffAbsExistsPred (IsCombinatoricsGraphLePred60 F) := by
  intro D R b h l
  have := MatrixLinearNs502.coreArithmeticDef_2880 CoreArithmeticNs186.core_arithmetic_eq_lem_4836 h.1
  have : complexAnalyticDef_62 (coreArithmeticDef_2880 h.1) D 0 := ⟨h⟩
  obtain ⟨-, -, -, -, C, c, hC, hg⟩ := cn D
  have B : ContainsSpecialLinear (A 200 R) := (coreArithmeticDef_2880 h.1).abs_lt_lem_418 200
  have abelianHeightsDef_64 : A 1 (A 200 R) ≤ b := (core_arithmetic_eq_lem_24472 200).trans_le ((artin_galois_le_lem_1066 g R (j := 201) (i := 0) (k := 99)).trans (artin_galois_le_lem_1132 g l))
  have d1 : MatrixLinearNs1698 (A 200 R) fun u : ℝ => (∀ y ∈ D.X, ‖y‖ * matrixMatrixDef_4 D y ≤ u ∧ ‖D.co D.y₀ y‖ ≤ u) ∧
      ∀ g, CoreArithmeticNs1730 D g → ∀ i j, |g i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) := matrix_linear_prop_lem_1002 (coreArithmeticDef_2880 h.1) 200
  have d2 : MatrixLinearNs1698 (A 200 R) fun p : ℝ × ℝ => ∀ y ∈ D.X, ‖y‖ ≤ p.1 → 1 ≤ p.2 * matrixMatrixDef_4 D y := matrix_linear_prop_lem_1002 (coreArithmeticDef_2880 h.1) 200
  have e1 : ∀ᶠ u in atTop, (∀ y ∈ D.X, ‖y‖ * matrixMatrixDef_4 D y ≤ u ∧ ‖D.co D.y₀ y‖ ≤ u) ∧
      ∀ g, CoreArithmeticNs1730 D g → ∀ i j, |g i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) := by
    filter_upwards [eventually_ge_atTop C] with u hu
    refine ⟨fun y hy => ⟨(hC y hy).2.2.1.trans hu, (hC y hy).2.2.2.2.trans hu⟩, fun g' hg' i j => ?_⟩
    have p : (0 : ℝ) ≤ 1 + ‖g' *ᵥ D.y₀‖ := by positivity
    exact ⟨(hg g' hg' i j).1.trans (mul_le_mul_of_nonneg_right hu p), (hg g' hg' i j).2.trans (mul_le_mul_of_nonneg_right hu p)⟩
  have e2 : ∀ t : ℝ, ∀ᶠ u in atTop, ∀ y ∈ D.X, ‖y‖ ≤ t → 1 ≤ u * matrixMatrixDef_4 D y := by
    intro t
    filter_upwards [eventually_ge_atTop (max C 1 * (1 + t) ^ c)] with u hu y hy polynomial_rings_le_lem_1006
    obtain ⟨matrixLinearDef_936, -, -, h1, -⟩ := hC y hy
    have q : (1 + ‖y‖) ^ c ≤ (1 + t) ^ c := pow_le_pow_left₀ (by positivity) (by linarith) c
    have q' : (0 : ℝ) ≤ (1 + ‖y‖) ^ c := by positivity
    calc (1 : ℝ) ≤ C * (1 + ‖y‖) ^ c * matrixMatrixDef_4 D y := h1
      _ ≤ max C 1 * (1 + ‖y‖) ^ c * matrixMatrixDef_4 D y := by gcongr; exact le_max_left _ _
      _ ≤ max C 1 * (1 + t) ^ c * matrixMatrixDef_4 D y := by gcongr
      _ ≤ u * matrixMatrixDef_4 D y := by gcongr
  have r1 := core_arithmetic_eventually_lem_98 B d1 e1 abelianHeightsDef_64 (u := (b : ℝ))
  refine ⟨fun y hy => ⟨(r1.1 y hy).1, ?_, (r1.1 y hy).2⟩, r1.2⟩
  exact core_arithmetic_prop_lem_1082 B d2 e2 (fun _ _ _ _ tt s y hy polynomial_rings_le_lem_1006 => s y hy (polynomial_rings_le_lem_1006.trans tt)) abelianHeightsDef_64 (norm_nonneg y) le_rfl y hy le_rfl

end PureShimuraBounds.PolynomialRingsNs736

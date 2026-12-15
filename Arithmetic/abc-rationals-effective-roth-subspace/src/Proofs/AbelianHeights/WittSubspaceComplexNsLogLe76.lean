import Proofs.PolynomialRings.WittSubspaceComplexNsLogNorm
import Proofs.AbelianHeights.AbcStatementNaturalRadicalPart2
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

noncomputable section

namespace ExplicitBounds.WittSubspaceComplexNs

open NumberField

theorem log_le_lem_76 (F : Type) [Field F] [NumberField F] (y : F) :
    AbcStatement.ht (y + 1) ≤ AbcStatement.ht y + Real.log 2 ∧ AbcStatement.ht (2 * y) ≤ AbcStatement.ht y + Real.log 2 ∧
      AbcStatement.ht y⁻¹ = AbcStatement.ht y ∧ AbcStatement.ht (y ^ 2) = 2 * AbcStatement.ht y ∧
      AbcStatement.ht (-y) = AbcStatement.ht y := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := mod_cast Module.finrank_pos
  have absDef_436 : ((Height.totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F :=
    mod_cast totalWeight_eq_finrank F
  have h2 : Height.logHeight₁ (2 : F) ≤ Module.finrank ℚ F * Real.log 2 := by
    have := Height.logHeight₁_add_le (1 : F) 1
    rw [Height.logHeight₁_one, absDef_436] at this
    norm_num at this ⊢
    linarith
  have h1 := Height.logHeight₁_add_le y (1 : F)
  rw [Height.logHeight₁_one, absDef_436] at h1
  have h3 := Height.logHeight₁_mul_le (2 : F) y
  have key (a b : ℝ) (h : a ≤ Module.finrank ℚ F * Real.log 2 + b) :
      a / Module.finrank ℚ F ≤ b / Module.finrank ℚ F + Real.log 2 := by
    rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
    linarith
  unfold AbcStatement.ht
  rw [Height.logHeight₁_inv, Height.logHeight₁_pow, Height.logHeight₁_neg]
  exact ⟨key _ _ (by linarith), key _ _ (by linarith), rfl, by push_cast; ring, rfl⟩

private theorem log_le_lem_28 {F : Type} [Field F] [NumberField F] (y : F) :
    AbcStatement.ht (2 * (1 + y)⁻¹ - 1) ≤ AbcStatement.ht y + 3 * Real.log 2 := by
  obtain ⟨A, -, -, -, -⟩ := log_le_lem_76 F y
  obtain ⟨-, -, B, -, -⟩ := log_le_lem_76 F (y + 1)
  obtain ⟨-, C, -, -, -⟩ := log_le_lem_76 F (y + 1)⁻¹
  obtain ⟨-, -, -, -, D⟩ := log_le_lem_76 F (2 * (y + 1)⁻¹)
  obtain ⟨E, -, -, -, -⟩ := log_le_lem_76 F (-(2 * (y + 1)⁻¹))
  obtain ⟨-, -, -, -, G⟩ := log_le_lem_76 F (-(2 * (y + 1)⁻¹) + 1)
  have e : 2 * (1 + y)⁻¹ - 1 = -(-(2 * (y + 1)⁻¹) + 1) := by rw [add_comm y]; ring
  calc AbcStatement.ht (2 * (1 + y)⁻¹ - 1) = AbcStatement.ht (-(2 * (y + 1)⁻¹) + 1) := e ▸ G
    _ ≤ AbcStatement.ht (2 * (y + 1)⁻¹) + Real.log 2 := D ▸ E
    _ ≤ AbcStatement.ht (y + 1) + Real.log 2 + Real.log 2 := by
      gcongr
      exact B ▸ C
    _ ≤ AbcStatement.ht y + Real.log 2 + Real.log 2 + Real.log 2 := by gcongr
    _ = AbcStatement.ht y + 3 * Real.log 2 := by ring

theorem abelian_heights_le_lem_838 {F : Type} [Field F] [NumberField F] (X : F) (hX : X ≠ -1) :
    2 * AbcStatement.ht X - 5 ≤ AbcStatement.ht (polynomialRingsDef_970 X) ∧ AbcStatement.ht (polynomialRingsDef_970 X) ≤ 2 * AbcStatement.ht X + 5 := by
  have hX1 : 1 + X ≠ 0 := fun h => hX (eq_neg_of_add_eq_zero_right h)
  have diff_on_diff_exists_lem_8 : 7 * Real.log 2 < 5 := by linarith [Real.log_two_lt_d9]
  set Y := 2 * (1 + X)⁻¹ - 1 with h_step_hyp_54166
  have hXY : 2 * (1 + Y)⁻¹ - 1 = X := by
    rw [h_step_hyp_54166, add_sub_cancel]
    field_simp
    ring
  have h_step_hyp_3866 : polynomialRingsDef_970 X = -(Y ^ 2) + 1 := by
    rw [polynomialRingsDef_970, h_step_hyp_54166]
    field_simp
    ring
  have hY := log_le_lem_28 Y
  rw [hXY] at hY
  have hX' := log_le_lem_28 X
  rw [← h_step_hyp_54166] at hX'
  obtain ⟨-, -, -, hsq, -⟩ := log_le_lem_76 F Y
  obtain ⟨PolynomialRingsNs994, -, -, -, -⟩ := log_le_lem_76 F (-(Y ^ 2))
  obtain ⟨-, -, -, -, PolynomialRingsNs2000⟩ := log_le_lem_76 F (Y ^ 2)
  obtain ⟨PolynomialRingsNs1990, -, -, -, -⟩ := log_le_lem_76 F (-polynomialRingsDef_970 X)
  obtain ⟨-, -, -, -, MatrixLinearNs1474⟩ := log_le_lem_76 F (polynomialRingsDef_970 X)
  rw [← h_step_hyp_3866, PolynomialRingsNs2000, hsq] at PolynomialRingsNs994
  rw [show -polynomialRingsDef_970 X + 1 = Y ^ 2 by rw [h_step_hyp_3866]; ring, MatrixLinearNs1474, hsq] at PolynomialRingsNs1990
  have lin (a b c : ℝ) (hab : a ≤ b + 3 * Real.log 2) (hba : b ≤ a + 3 * Real.log 2)
      (hcb : c ≤ 2 * b + Real.log 2) (hbc : 2 * b ≤ c + Real.log 2) :
      2 * a - 5 ≤ c ∧ c ≤ 2 * a + 5 := by
    constructor <;> linarith
  exact lin _ _ _ hY hX' PolynomialRingsNs994 PolynomialRingsNs1990

end ExplicitBounds.WittSubspaceComplexNs

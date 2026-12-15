import Proofs.PolynomialRings.MatrixLinearNs2654WittSubspaceNs738

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.MatrixLinearNs2654
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

variable [PolynomialRingsNs10]

theorem log_card_le_lem_176 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
    (hL : IsMatrixExpNormExistsPred10 ι κ φ n s k) (hk : 1 ≤ k) :
    (24 : ℝ) ≤ PolynomialRingsNs10.sz k ∧ 2 / (PolynomialRingsNs10.sz k : ℝ) ≤ CoreArithmeticNs200.polynomialRingsDef_1178 k / k ∧ CoreArithmeticNs200.polynomialRingsDef_1178 k /
        k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((CoreArithmeticNs200.abelianHeightsDef_770 (Fintype.card ι) n k s + 2) *
        (k + 1)) + 2 ≤ CoreArithmeticNs200.polynomialRingsDef_1178 k / k * PolynomialRingsNs10.sz k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have prop_fld_1940 : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : CoreArithmeticNs200.polynomialRingsDef_1178 k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold CoreArithmeticNs200.polynomialRingsDef_1178; ring
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have h_le_hyp_12202 : 24 * (k:ℝ) ^ 3 ≤ PolynomialRingsNs10.sz k :=
      by exact_mod_cast (show 24 * k ^ 3 ≤ PolynomialRingsNs10.sz k by have := PolynomialRingsNs10.matrix_linear_mem_of_mvpoly_poly_lem_134 k; omega)
  refine ⟨by nlinarith, ?_, ?_, hL.log⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith










end ExplicitBounds.MatrixLinearNs2654

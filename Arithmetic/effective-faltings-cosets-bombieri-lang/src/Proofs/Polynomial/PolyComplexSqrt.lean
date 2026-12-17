module
public import Proofs.MvPolynomial.MvpolyPolyCoprime

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191

def polyComplexDef_8 (c : Fin 4 → ℤ) : Polynomial ℂ :=
  Polynomial.C (c 0 : ℂ) * Polynomial.X ^ 3 + Polynomial.C (c 1 : ℂ) * Polynomial.X ^ 2 +
    Polynomial.C (c 2 : ℂ) * Polynomial.X + Polynomial.C (c 3 : ℂ)

def auxDef_4427 (β aux_sym_2679 : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (α : ℝ) (x y : ℤ), c 0 ≠ 0 → (∀ u v : ℤ, v ≠ 0 → aux_sym_10335 c u v ≠ 0) →
    (c 0 : ℝ) * α ^ 3 + c 1 * α ^ 2 + c 2 * α + c 3 = 0 → |α| ≤ 1 → 0 < y →
    15 * (polyComplexDef_8 c).mahlerMeasure * max 1 aux_sym_2679 ≤ y →
      ((polyComplexDef_8 c).mahlerMeasure * y) ^ (-sqrtDef_6 β) / 150 < |α - x / y|

def sqrtDef_5 : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ aux_sym_2679 : ℝ, auxDef_4427 β aux_sym_2679

def sqrtDef_2 (aux_sym_2679 : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 → auxDef_4427 (1 / ((n : ℝ) + 1)) (aux_sym_2679 n)

end aux_sym_5167.AuxNs191

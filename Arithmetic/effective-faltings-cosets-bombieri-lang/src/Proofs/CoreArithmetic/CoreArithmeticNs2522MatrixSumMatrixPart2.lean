import Mathlib.NumberTheory.Height.NumberField
import Proofs.SchemesCurves.AbelianHeightsNs338SumMem168

section

open ExplicitBounds.SchemesCurvesGaloisNs
namespace CoreArithmeticNs2522

open NumberField Height Matrix Module

variable {g : ℕ}

noncomputable def matrixSumMatrixDef_10 (Ω : Matrix (Fin g) (Fin g) ℂ) (c : (Fin g → Fin 8) × (Fin g → Fin 8)) :
    ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + (c.1 i : ℂ) / 8) ⬝ᵥ
    (Ω *ᵥ (fun i => n i + (c.1 i : ℂ) / 8) + fun i => (c.2 i : ℂ) / 4)))

def AbelianHeightsNs294 (H : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ (L : schemesCurvesDef_174) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L)
  (κ : ℂ), matrixSumMatrixDef_10 Ω = κ • (i ∘ y) ∧ finrank ℚ L ≤ H ∧ mulHeight y ≤ H

end CoreArithmeticNs2522

end

section

open ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs
namespace CoreArithmeticNs2522

theorem core_arithmetic_exists_lem_1310 {K : schemesCurvesDef_174} (X : SchemesCurvesStruct128 K) (σ : K →+* ℂ) :
    ∃ (U : _) (t : Fin (schemesCurvesDef_674 X) → _) (u : _ →+ SchemesCurvesGaloisNs2 X σ),
      SchemesCurvesStruct172 (U := U) t u := by
  obtain ⟨c⟩ := schemes_curves_eq_lem_2508 K ⟨X.X, X.grp, X.proper, X.integral⟩
  obtain ⟨u, h⟩ := c.exp σ
  exact ⟨c.U, c.t, u, h.1, h.2, h.3, h.4⟩

end CoreArithmeticNs2522

end

import Mathlib
import Proofs.CoreArithmetic.KCoreArithmeticNs812
import Proofs.MatrixLinear.MatrixLinearNs2726Iff160

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs610.K

noncomputable section

def sqrtDef_2 (t : ℝ) : ℝ := 2 * t / (1 + Real.sqrt (1 + 4 * t ^ 2))
def sqrtDef_16 (u : ℝ) : ℝ := (u + Real.sqrt (u ^ 2 + 4)) / 2
def coreArithmeticDef_1264 (t u : ℝ) : ℂ := sqrtDef_2 t + (3 / 4 + sqrtDef_16 u) * Complex.I
def mvpolyPolyDef_626 {ι ν : Type} (e₁ e₂ : ν → ι) (x : ι → ℝ) (n : ν) : ℂ := coreArithmeticDef_1264 (x (e₁ n)) (x (e₂ n))

def IsMatrixLinearEqPred602 : Prop :=
  (∃ K : MatrixLinearNs2726.ArtinGaloisNs950 8, ∀ (ι ν : Type) [Fintype ι] [DecidableEq ι] [Fintype ν] (e₁ e₂ : ν → ι) (S : ℕ),
    Function.Injective (Sum.elim e₁ e₂) → 16 ≤ S → Fintype.card ι ≤ S →
      ∃ L : List (MatrixLinearNs2726.CoreArithmeticNs2252 ι), K.ok S L ∧ ∀ n,
        (fun x => (mvpolyPolyDef_626 e₁ e₂ x n).re) ∈ MatrixLinearNs2726.W L ∧ (fun x => (mvpolyPolyDef_626 e₁ e₂ x n).im) ∈ MatrixLinearNs2726.W L ∧
        (fun x => (PolynomialRingsNs360.artinGaloisDef_834 (mvpolyPolyDef_626 e₁ e₂ x n)).re) ∈ MatrixLinearNs2726.W L ^ 4 ∧
        (fun x => (PolynomialRingsNs360.artinGaloisDef_834 (mvpolyPolyDef_626 e₁ e₂ x n)).im) ∈ MatrixLinearNs2726.W L ^ 4) ∧
  Continuous (fun p : ℝ × ℝ => coreArithmeticDef_1264 p.1 p.2) ∧ Function.Injective (fun p : ℝ × ℝ => coreArithmeticDef_1264 p.1 p.2) ∧
  Set.range (fun p : ℝ × ℝ => coreArithmeticDef_1264 p.1 p.2) = {z | |z.re| < 1 ∧ 3 / 4 < z.im}

end

end MatrixLinearNs610.K

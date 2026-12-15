module
public import Proofs.ArtinGalois.CurvesDefsMatrixLinearNs232

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430
open Polynomial

def IsCoeffEqZeroPred2 (G : ℚ[X][X]) (r : ℕ) : Prop := ∀ i j, r < i + j → (G.coeff i).coeff j = 0

def IsCoeffAbsExistsPred2 (G : ℚ[X][X]) (A : ℝ) : Prop :=
  ∀ i j, ∃ c : ℤ, (G.coeff i).coeff j = c ∧ |(c : ℝ)| ≤ A

def matrixLinearDef_1402 (G : ℚ[X][X]) (r : ℕ) (u v : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (r + 1), ((G.coeff i).coeff (r - i) : ℝ) * u ^ (r - i) * v ^ i

def IsPolynomialRingsNeZeroPred50 (G : ℚ[X][X]) (r : ℕ) : Prop := ∀ u v : ℝ, (u, v) ≠ 0 → matrixLinearDef_1402 G r u v ≠ 0

def IsAbsEqZeroPred36 (G : ℚ[X][X]) (X : ℝ) : Set (ℤ × ℤ) :=
  {p | |(p.1 : ℝ)| ≤ X ∧ |(p.2 : ℝ)| ≤ X ∧ G.evalEval (p.1 : ℚ) (p.2 : ℚ) = 0}

def IsAbsEqZeroPred10 (G : ℚ[X][X]) (a b : ℤ) (N : ℝ) : Set (ℤ × ℤ) :=
  {p | a ≤ p.1 ∧ ((p.1 - a : ℤ) : ℝ) ≤ N ∧ b ≤ p.2 ∧ ((p.2 - b : ℤ) : ℝ) ≤ N ∧ G.evalEval (p.1 : ℚ) (p.2 : ℚ) = 0}

def IsIrredEqPred (G : ℚ[X][X]) : Prop := Irreducible (G.map (mapRingHom (algebraMap ℚ ℂ)))

def IsFinrankEventuallyPred (G : ℚ[X][X]) (g : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (t y : K),
    Corollaries.Curves.IsModel G t y ∧ Corollaries.Curves.MatrixLinearNs232 ℚ K ∧ Corollaries.Curves.genus ℚ K = g

def shift (G : ℚ[X][X]) (a b : ℚ) : ℚ[X][X] := (G.map (compRingHom (X + C a))).comp (X + C (C b))

end Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430

module
public import Proofs.PolynomialRings.CoreArithmeticNs2430CoeffEqZero

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430
open Polynomial Matrix

def CombinatoricsGraphNs722 : Prop := ∀ (r : ℕ) (G H : ℚ[X][X]), Irreducible G → ¬ G ∣ H → IsCoeffEqZeroPred2 G r →
  IsCoeffEqZeroPred2 H r → {p : ℚ × ℚ | G.evalEval p.1 p.2 = 0 ∧ H.evalEval p.1 p.2 = 0}.encard ≤ (2 * r ^ 3 : ℕ)

def IsMatrixAbsExistsPred16 : Prop := ∀ (m N : ℕ) (M : Matrix (Fin m) (Fin N) ℤ) (A : ℝ), 1 ≤ A → (∀ i k, |(M i k : ℝ)| ≤ A) →
  (∃ v : Fin N → ℚ, v ≠ 0 ∧ (M.map (Int.cast : ℤ → ℚ)) *ᵥ v = 0) →
    ∃ w : Fin N → ℤ, w ≠ 0 ∧ M *ᵥ w = 0 ∧ ∀ k, |(w k : ℝ)| ≤ (N.factorial : ℝ) * A ^ N

def polynomialRingsDef_350 (r : ℕ) : ℕ := 16 * r ^ 3 + ((r + 1) ^ 2).factorial + 2 * r * (r + 1) ^ 2

def ArtinGaloisNs1062 : Prop := ∀ (r : ℕ) (G : ℚ[X][X]) (X : ℝ), Irreducible G → IsCoeffEqZeroPred2 G r → 1 ≤ X →
  (polynomialRingsDef_350 r : ℝ) < (IsAbsEqZeroPred36 G X).ncard → ∃ c : ℚ, c ≠ 0 ∧
    IsCoeffAbsExistsPred2 (C (C c) * G) (polynomialRingsDef_350 r * (X + 1) ^ polynomialRingsDef_350 r)

def ArtinGaloisNs862 : Prop := ∀ G : ℚ[X][X], Irreducible G → 0 < G.natDegree →
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (t y : K), Corollaries.Curves.IsModel G t y

def IsPolynomialRingsExistsPred224 : Prop := ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K),
  IsIrredEqPred G → Corollaries.Curves.IsModel G t y → ∀ x : K, IsAlgebraic ℚ x → ∃ c : ℚ, algebraMap ℚ K c = x

def IsPolynomialRingsExistsPred330 : Prop := ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K),
  Corollaries.Curves.IsModel G t y → (∀ x : K, IsAlgebraic ℚ x → ∃ c : ℚ, algebraMap ℚ K c = x) →
    Corollaries.Curves.MatrixLinearNs232 ℚ K

def PolynomialRingsNs1626 : Prop := ∀ G : ℚ[X][X], IsIrredEqPred G → Irreducible G

def IsIrredNcardAbsExistsPred : Prop := ∀ r : ℕ, ∃ B : ℕ, ∀ G : ℚ[X][X], Irreducible G → IsCoeffEqZeroPred2 G r →
  (∃ g, 2 ≤ g ∧ IsFinrankEventuallyPred G g) → {p : ℤ × ℤ | G.evalEval (p.1 : ℚ) (p.2 : ℚ) = 0}.encard ≤ B

def IsExpNcardExistsPred4 : Prop := ∀ (r : ℕ) (A δ : ℝ), 0 < δ → ∃ J₀ : ℝ, ∀ J, J₀ ≤ J →
  ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K), IsCoeffEqZeroPred2 G r →
    IsCoeffAbsExistsPred2 G (Real.exp (A * J)) → Corollaries.Curves.IsModel G t y → Corollaries.Curves.MatrixLinearNs232 ℚ K →
      Corollaries.Curves.genus ℚ K = 0 → IsPolynomialRingsNeZeroPred50 G r → ((IsAbsEqZeroPred36 G (Real.exp J)).ncard : ℝ) ≤ Real.exp (δ * J)

def IsExpNcardExistsPred : Prop := ∀ (r : ℕ) (A δ : ℝ), 0 < δ → ∃ J₀ : ℝ, ∀ J, J₀ ≤ J →
  ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K), IsCoeffEqZeroPred2 G r →
    IsCoeffAbsExistsPred2 G (Real.exp (A * J)) → Corollaries.Curves.IsModel G t y → Corollaries.Curves.MatrixLinearNs232 ℚ K →
      Corollaries.Curves.genus ℚ K = 1 → ((IsAbsEqZeroPred36 G (Real.exp J)).ncard : ℝ) ≤ Real.exp (δ * J)

def IsPolynomialRingsEqPred402 : Prop := ∀ (G : ℚ[X][X]) (a b x y : ℚ), (shift G a b).evalEval x y = G.evalEval (x + a) (y + b)

def IsPolynomialRingsEqPred686 : Prop := ∀ (G : ℚ[X][X]) (a b : ℚ) (r : ℕ), IsCoeffEqZeroPred2 G r → IsCoeffEqZeroPred2 (shift G a b) r

def CoreArithmeticNs478 : Prop := ∀ (G : ℚ[X][X]) (a b : ℚ), IsIrredEqPred G → IsIrredEqPred (shift G a b)

def ArtinGaloisNs358 : Prop := ∀ (G : ℚ[X][X]) (a b : ℚ) (g : ℕ), IsFinrankEventuallyPred G g → IsFinrankEventuallyPred (shift G a b) g

def CoreArithmeticContinuityNs : Prop := ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ (G : ℚ[X][X]) (X : ℝ), IsIrredEqPred G →
  IsCoeffEqZeroPred2 G r → IsPolynomialRingsNeZeroPred50 G r → 1 ≤ X → ((IsAbsEqZeroPred36 G X).ncard : ℝ) ≤ C * X ^ ε

def IsNcardExistsPred16 : Prop := ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ (G : ℚ[X][X]) (a b : ℤ) (N : ℝ),
  IsIrredEqPred G → IsCoeffEqZeroPred2 G r → (∃ g, 1 ≤ g ∧ IsFinrankEventuallyPred G g) → 1 ≤ N →
    ((IsAbsEqZeroPred10 G a b N).ncard : ℝ) ≤ C * N ^ ε

def IsWittSubspaceEqPred954 : Prop :=
  PolynomialRingsNs1626 → ArtinGaloisNs862 → IsPolynomialRingsExistsPred224 → IsPolynomialRingsExistsPred330 →
    ∀ G : ℚ[X][X], IsIrredEqPred G → 0 < G.natDegree → ∃ g, IsFinrankEventuallyPred G g

def MatrixLinearNs154 : Prop := CombinatoricsGraphNs722 → IsMatrixAbsExistsPred16 → ArtinGaloisNs1062

def IsPolynomialRingsEqPred1518 : Prop := Corollaries.Curves.IsFinrankNcardAbsExistsPred4 → IsIrredNcardAbsExistsPred

def IsNatDegExistsPred22 : Prop := PolynomialRingsNs1626 → (∀ G : ℚ[X][X], IsIrredEqPred G → 0 < G.natDegree → ∃ g, IsFinrankEventuallyPred G g) →
  ArtinGaloisNs1062 → IsIrredNcardAbsExistsPred → IsExpNcardExistsPred4 → IsExpNcardExistsPred → CoreArithmeticContinuityNs

def IsPolynomialRingsEqPred796 : Prop := PolynomialRingsNs1626 → IsPolynomialRingsEqPred402 → IsPolynomialRingsEqPred686 → CoreArithmeticNs478 → ArtinGaloisNs358 →
  ArtinGaloisNs1062 → IsIrredNcardAbsExistsPred → IsExpNcardExistsPred → IsNcardExistsPred16

end Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430

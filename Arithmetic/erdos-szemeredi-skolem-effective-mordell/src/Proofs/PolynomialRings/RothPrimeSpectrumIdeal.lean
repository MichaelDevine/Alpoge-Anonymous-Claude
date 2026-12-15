module
public import Proofs.PolynomialRings.RothSum52

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open MvPolynomial

def IsPrimeSpectrumIdealNormIdealLtPred4 (r : ℕ) (m : ℤ) : ℝ :=
  ∑ l ∈ m.natAbs.primeFactors, ((min r (m.natAbs.factorization l) : ℕ) : ℝ) * Real.log l

def logSumDef_20 (S : Finset ℕ) (m : ℤ) : ℝ :=
  ∑ l ∈ m.natAbs.primeFactors \ S, (m.natAbs.factorization l : ℝ) * Real.log l

def logSum (S : Finset ℕ) : ℝ := ∑ l ∈ S, Real.log l

def IsMvpolyPolySqrtLePred (n d : ℕ) (κ : ℝ) : Prop := IsPolynomialRingsLePred96 n d κ ∨ (n = 2 ∧ Real.sqrt (2 * d) ≤ κ)

def IsLogCoprimeMvpolyNeZeroPred (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, IsCoprime x y → polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y ≠ 0 → C * (1 + Real.log (PolynomialRingsNs2010 F)) ≤ Real.log (mvpolyPolyAbsDef_56 x y) →
    ((d : ℝ) - κ - 2 * β) * Real.log (mvpolyPolyAbsDef_56 x y) < IsPrimeSpectrumIdealNormIdealLtPred4 (n - 1) (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y)

def IsMvpolyPolyExistsPred38 : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, IsMvpolyPolySqrtLePred n d κ → ∀ F : MvPolynomial (Fin 2) ℤ, WittSubspaceNs82 d F → IsLogCoprimeMvpolyNeZeroPred n d κ β C F

def IsMvpolyPolyLePred22 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, IsMvpolyPolySqrtLePred n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, WittSubspaceNs82 d F → IsLogCoprimeMvpolyNeZeroPred n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def IsMvpolyPolyComputableExistsPred6 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ IsMvpolyPolyLePred22 fun n d t => C (n, d, t)

def IsLogPrimeCoprimeNeZeroPred (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∀ x y : ℤ, IsCoprime x y → polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y ≠ 0 →
    C * (1 + Real.log (PolynomialRingsNs2010 F)) ≤ Real.log (mvpolyPolyAbsDef_56 x y) →
      ((d : ℝ) - κ - 2 * β) * Real.log (mvpolyPolyAbsDef_56 x y) < logSumDef_20 S (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) + ((n - 1 : ℕ) : ℝ) * logSum S

def IsMvpolyPolyExistsPred316 : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, IsMvpolyPolySqrtLePred n d κ → ∀ F : MvPolynomial (Fin 2) ℤ, WittSubspaceNs82 d F → IsLogPrimeCoprimeNeZeroPred n d κ β C F

def IsMvpolyPolyLePred14 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, IsMvpolyPolySqrtLePred n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, WittSubspaceNs82 d F → IsLogPrimeCoprimeNeZeroPred n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def IsMvpolyPolyComputableExistsPred8 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ IsMvpolyPolyLePred14 fun n d t => C (n, d, t)

def IsLogPrimeCoprimeNeZeroPred2 (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∀ x y : ℤ, IsCoprime x y → polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y ≠ 0 →
    (∀ l : ℕ, l.Prime → l ∣ (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y).natAbs → l ∈ S) →
      Real.log (mvpolyPolyAbsDef_56 x y) < C * (1 + Real.log (PolynomialRingsNs2010 F)) ∨
        ((d : ℝ) - κ - 2 * β) * Real.log (mvpolyPolyAbsDef_56 x y) < ((n - 1 : ℕ) : ℝ) * logSum S

def IsMvpolyPolyExistsPred326 : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, IsMvpolyPolySqrtLePred n d κ → ∀ F : MvPolynomial (Fin 2) ℤ, WittSubspaceNs82 d F → IsLogPrimeCoprimeNeZeroPred2 n d κ β C F

def IsMvpolyPolyLePred8 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, IsMvpolyPolySqrtLePred n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, WittSubspaceNs82 d F → IsLogPrimeCoprimeNeZeroPred2 n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def IsComputableExistsPred108 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ IsMvpolyPolyLePred8 fun n d t => C (n, d, t)

def RidoutBound (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) →
      ∀ x y : ℤ, x ≠ 0 → 0 < y → IsCoprime x y → C * (1 + Real.log (coefficientNorm f) + logSum S) ≤ Real.log y →
        (y : ℝ) ^ (-2 - ε) < |α - x / y| * ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)

def IsPolynomialRingsExistsPred374 : Prop := ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C : ℝ, RidoutBound d ε C

def RidoutWith (C : ℕ → ℕ → ℕ) : Prop := ∀ d t : ℕ, 2 ≤ d → RidoutBound d (1 / ((t : ℝ) + 1)) (C d t)

def IsComputableExistsPred162 : Prop := ∃ C : ℕ × ℕ → ℕ, Computable C ∧ RidoutWith fun d t => C (d, t)

def IsLogSqrtCoprimeLePred (ε C : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c → C ≤ Real.log c →
    (c : ℝ) < ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 / (3 - Real.sqrt 6) + ε)

def IsPolynomialRingsExistsPred30 : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, IsLogSqrtCoprimeLePred ε C

def IsPolynomialRingsLePred164 (C : ℕ → ℕ) : Prop := ∀ t : ℕ, IsLogSqrtCoprimeLePred (1 / ((t : ℝ) + 1)) (C t)


theorem mvpoly_poly_sqrt_le_lem : IsMvpolyPolySqrtLePred 2 3 (5 / 2) ∧ 2 * (1 / ((19 : ℕ) + 1 : ℝ)) ≤ (3 : ℕ) - (5 / 2 : ℝ) := by
  refine ⟨Or.inr ⟨rfl, ?_⟩, by norm_num⟩
  rw [show (5 / 2 : ℝ) = Real.sqrt ((5 / 2) ^ 2) by rw [Real.sqrt_sq]; norm_num]
  exact Real.sqrt_le_sqrt (by norm_num)

theorem mvpoly_poly_coprime_eq_lem_2 :
    (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 ∧
      IsCoprime (1 : ℤ) 2 ∧ polynomial_rings_eq_of_mvpoly_poly_lem_288 (X 0 * X 1 * (X 0 + X 1)) 1 2 = 6 := by
  refine ⟨((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).mul
    ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)), isCoprime_one_left, ?_⟩
  norm_num [polynomial_rings_eq_of_mvpoly_poly_lem_288]

end Arithmetic2.Roth

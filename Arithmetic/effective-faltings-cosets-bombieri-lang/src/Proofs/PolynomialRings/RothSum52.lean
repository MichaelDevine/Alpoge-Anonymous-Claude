module
public import Proofs.PolynomialRings.RothPolynomialRingsEqPart4

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open MvPolynomial

def sumDef_52 (n : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, ((2 * n - 1).choose (n + i) : ℝ) * s ^ (n + i) * (1 - s) ^ (n - 1 - i)

def IsPolynomialRingsLePred96 (n d : ℕ) (κ : ℝ) : Prop := 2 ≤ κ ∧ (d : ℝ) * sumDef_52 n (1 / κ) ≤ 1

def mvpolyPolyAbsDef_56 (x y : ℤ) : ℝ := max |(x : ℝ)| |(y : ℝ)|

def WittSubspaceNs82 (d : ℕ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  F.IsHomogeneous d ∧ Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)

def IsSumEventuallyPred2 (d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, IsCoprime x y → polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y ≠ 0 → C * (1 + Real.log (PolynomialRingsNs2010 F)) ≤ Real.log (mvpolyPolyAbsDef_56 x y) →
    ((d : ℝ) - κ - β) * Real.log (mvpolyPolyAbsDef_56 x y) < Real.log |(polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y : ℝ)|

def IsMvpolyPolyExistsPred46 : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, IsPolynomialRingsLePred96 n d κ → β ≤ d - κ → ∀ F : MvPolynomial (Fin 2) ℤ, WittSubspaceNs82 d F → IsSumEventuallyPred2 d κ β C F

def IsMvpolyPolyLePred16 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, IsPolynomialRingsLePred96 n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, WittSubspaceNs82 d F → IsSumEventuallyPred2 d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def IsComputableExistsPred20 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ IsMvpolyPolyLePred16 fun n d t => C (n, d, t)

def IsPolynomialRingsLePred90 (n d : ℕ) (κ : ℝ) : Prop := 2 ≤ κ ∧ (d : ℝ) * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)

def IsMvpolyPolyLePred28 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, IsPolynomialRingsLePred90 n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, WittSubspaceNs82 d F → IsSumEventuallyPred2 d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def IsPolyLogIrredEqZeroPred (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → C * (1 + Real.log (coefficientNorm f)) ≤ Real.log y →
      (y : ℝ) ^ (-2 - ε) < |α - x / y|

def IsPolynomialRingsExistsPred236 : Prop := ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C : ℝ, IsPolyLogIrredEqZeroPred d ε C

def IsPolynomialRingsLePred4 (C : ℕ → ℕ → ℕ) : Prop := ∀ d t : ℕ, 2 ≤ d → IsPolyLogIrredEqZeroPred d (1 / ((t : ℝ) + 1)) (C d t)

def IsComputableExistsPred14 : Prop := ∃ C : ℕ × ℕ → ℕ, Computable C ∧ IsPolynomialRingsLePred4 fun d t => C (d, t)

theorem polynomial_rings_le_lem_1834 : IsPolynomialRingsLePred96 2 3 (11 / 4) ∧ 1 / ((4 : ℕ) + 1 : ℝ) ≤ (3 : ℕ) - (11 / 4 : ℝ) := by
  refine ⟨⟨by norm_num, ?_⟩, by norm_num⟩
  simp [sumDef_52, Finset.sum_range_succ, Nat.choose]
  norm_num

theorem mvpoly_poly_coprime_eq_lem_4 : IsPolynomialRingsLePred90 15 3 (11 / 4) := by
  refine ⟨by norm_num, ?_⟩
  norm_num

theorem mvpoly_poly_coprime_eq_lem :
    (X 0 ^ 3 - C 2 * X 1 ^ 3 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 ∧
      IsCoprime (5 : ℤ) 4 ∧ polynomial_rings_eq_of_mvpoly_poly_lem_288 (X 0 ^ 3 - C 2 * X 1 ^ 3) 5 4 = -3 := by
  have h2 : (C 2 * X 1 ^ 3 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 := by
    simpa using (isHomogeneous_C (Fin 2) (2 : ℤ)).mul (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) 3)
  refine ⟨(isHomogeneous_X_pow _ _).sub h2, ?_, ?_⟩
  · exact ⟨1, -1, by norm_num⟩
  · norm_num [polynomial_rings_eq_of_mvpoly_poly_lem_288]

end Arithmetic2.Roth

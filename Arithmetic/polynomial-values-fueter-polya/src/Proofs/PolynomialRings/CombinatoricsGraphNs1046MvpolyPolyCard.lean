module
public import Proofs.AbelianHeights.ConvexMeasureNs20MvpolyPolyNat
public import Proofs.ArtinGalois.CurvesDefsMatrixLinearNs232

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.CombinatoricsGraphNs1046
open MvPolynomial Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128

def IsMvpolyPolyCardExistsPred56 (K : ℕ → ℕ) : Prop := ∀ n D : ℕ, D ≤ n → ∀ X ≥ (1 : ℝ), ∀ (q : MvPolynomial (Fin 2) ℤ) (h : ℤ)
  (T : Finset (Fin 2 → ℤ)), q.IsHomogeneous D → h ≠ 0 → (∀ a, |(q.coeff a : ℝ)| ≤ X) →
    (¬ ∃ c a b : ℚ, map (Int.castRingHom ℚ) q = C c * (C a * MvPolynomial.X 0 + C b * MvPolynomial.X 1) ^ D) →
    (∀ z ∈ T, (∀ i, |(z i : ℝ)| ≤ X) ∧ eval z q = h) → (T.card : ℝ) ≤ K n * X ^ (1 / (n + 1) : ℝ)

def IsCardAbsNeZeroPred2 (K : ℕ → ℕ) : Prop := ∀ n : ℕ, ∀ X ≥ (1 : ℝ), ∀ (a b : ℤ) (T : Finset (ℚ × ℚ)),
  4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → |(a : ℝ)| ≤ X → |(b : ℝ)| ≤ X →
    (∀ z ∈ T, |(z.1.num : ℝ)| ≤ X ∧ (z.1.den : ℝ) ≤ X ∧ z.2 ^ 2 = z.1 ^ 3 + a * z.1 + b) →
      (T.card : ℝ) ≤ K n * X ^ (1 / (n + 1) : ℝ)

def IsPolyNcardAbsEqZeroPred (U : ℕ → ℕ) : Prop := ∀ (n : ℕ) (K : Type) [Field K] [Algebra ℚ K] (P : Polynomial (Polynomial ℚ))
  (t y : K), Corollaries.Curves.MatrixLinearNs232 ℚ K → 2 ≤ Corollaries.Curves.genus ℚ K → Corollaries.Curves.IsModel P t y →
    Corollaries.Curves.DegreeLe P n → P.IsPrimitive → {p : ℚ × ℚ | P.evalEval p.1 p.2 = 0}.encard ≤ U n

section IsMeasurableExistsPred4
variable {m : ℕ}

def IsCardLePred84 (N : ℕ) (S : Finset (Fin m → ℤ)) : Prop := S.card ≤ N

def IsMvpolyPolyCardExistsPred42 (N g : ℕ) (X : ℝ) (S : Finset (Fin m → ℤ)) : Prop :=
  ∃ (D : ℕ) (q : MvPolynomial (Fin 2) ℤ) (H : Finset ℤ) (φ : (Fin m → ℤ) → Fin 2 → ℤ), D ≤ N ∧
    q.IsHomogeneous D ∧ (∀ a, |(q.coeff a : ℝ)| ≤ X ^ N) ∧
    (¬ ∃ c a b : ℚ, map (Int.castRingHom ℚ) q = C c * (C a * MvPolynomial.X 0 + C b * MvPolynomial.X 1) ^ D) ∧ 0 ∉ H ∧
    (H.card : ℝ) ≤ N * X ^ (1 / (2 * (g + 1)) : ℝ) ∧
    (∀ x ∈ S, (∀ i, |(φ x i : ℝ)| ≤ X ^ N) ∧ eval (φ x) q ∈ H) ∧ ∀ w, (S.filter fun x => φ x = w).card ≤ N

def IsCardAbsExistsPred20 (N : ℕ) (X : ℝ) (S : Finset (Fin m → ℤ)) : Prop :=
  ∃ (a b : ℤ) (φ : (Fin m → ℤ) → ℚ × ℚ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 ∧ |(a : ℝ)| ≤ X ^ N ∧ |(b : ℝ)| ≤ X ^ N ∧
    (∀ x ∈ S, |((φ x).1.num : ℝ)| ≤ X ^ N ∧ ((φ x).1.den : ℝ) ≤ X ^ N ∧
      (φ x).2 ^ 2 = (φ x).1 ^ 3 + a * (φ x).1 + b) ∧ ∀ w, (S.filter fun x => φ x = w).card ≤ N

def PolyCardStruct (N : ℕ) (S : Finset (Fin m → ℤ)) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (P : Polynomial (Polynomial ℚ)) (t y : K) (φ : (Fin m → ℤ) → ℚ × ℚ),
    Corollaries.Curves.MatrixLinearNs232 ℚ K ∧ 2 ≤ Corollaries.Curves.genus ℚ K ∧ Corollaries.Curves.IsModel P t y ∧
    Corollaries.Curves.DegreeLe P N ∧ P.IsPrimitive ∧ (∀ x ∈ S, P.evalEval (φ x).1 (φ x).2 = 0) ∧
    ∀ w, (S.filter fun x => φ x = w).card ≤ N

end IsMeasurableExistsPred4

def IsMvpolyPolyIdealExistsPred156 (M : ℕ → ℕ) : Prop := ∀ n m : ℕ, m ≤ n → ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ n) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ ConvexMeasureNs20.IsMvpolyPolyNatDegExistsPred8 I x) →
    ∃ P : Fin (M n) → Finset (Fin m → ℤ), T ⊆ Finset.univ.biUnion P ∧ ∀ j,
      IsCardLePred84 (M n) (P j) ∨ IsMvpolyPolyCardExistsPred42 (M n) n X (P j) ∨ IsCardAbsExistsPred20 (M n) X (P j) ∨ PolyCardStruct (M n) (P j)

def coreArithmeticDef_2294 (M K₀ K₁ U : ℕ → ℕ) (n : ℕ) : ℕ :=
  M n * (M n + M n * (M n * K₀ (2 * (n + 1) * M n)) + M n * K₁ ((n + 1) * M n) + M n * U (M n))

def PolynomialRingsNs2210 : Prop := ∀ (K₀ : ℕ → ℕ) (m N g : ℕ) (X : ℝ) (S : Finset (Fin m → ℤ)), IsMvpolyPolyCardExistsPred56 K₀ →
  1 ≤ X → IsMvpolyPolyCardExistsPred42 N g X S → (S.card : ℝ) ≤ N * (N * K₀ (2 * (g + 1) * N)) * X ^ (1 / (g + 1) : ℝ)

def CombinatoricsGraphNs688 : Prop := ∀ (K₁ : ℕ → ℕ) (m N g : ℕ) (X : ℝ) (S : Finset (Fin m → ℤ)), IsCardAbsNeZeroPred2 K₁ →
  1 ≤ X → IsCardAbsExistsPred20 N X S → (S.card : ℝ) ≤ N * K₁ ((g + 1) * N) * X ^ (1 / (g + 1) : ℝ)

def CombinatoricsGraphNs456 : Prop := ∀ (U : ℕ → ℕ) (m N : ℕ) (S : Finset (Fin m → ℤ)), IsPolyNcardAbsEqZeroPred U →
  PolyCardStruct N S → S.card ≤ N * U N

def IsPolynomialRingsEqPred658 : Prop := ∀ M K₀ K₁ U : ℕ → ℕ, IsMvpolyPolyIdealExistsPred156 M → IsMvpolyPolyCardExistsPred56 K₀ →
  IsCardAbsNeZeroPred2 K₁ → IsPolyNcardAbsEqZeroPred U → ConvexMeasureNs20.PolynomialRingsNs1882 (coreArithmeticDef_2294 M K₀ K₁ U)

def IsPolynomialRingsEqPred824 : Prop := ∀ G G', Lift G G' → IsWittSubspaceEqPred96 G → IsMvpolyPolyCardExistsPred56 G'

def IsPolynomialRingsEqPred614 : Prop := ∀ G G', Lift G G' → IsWittSubspaceEqPred96 G → IsCardAbsNeZeroPred2 G'

end Arithmetic2.TorusFourierNs28.CombinatoricsGraphNs1046

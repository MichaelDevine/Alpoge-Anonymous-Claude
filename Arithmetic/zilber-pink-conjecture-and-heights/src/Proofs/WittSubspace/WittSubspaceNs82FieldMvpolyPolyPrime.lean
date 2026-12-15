module
public import Proofs.WittSubspace.WittSubspaceNs82TargetCoeffSum4

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Arithmetic2.WittSubspaceNs70

def MvpolyPolyPrimeStruct16 : Prop :=
  ∀ q s l m κ d r k : ℕ, IsWittMvpolyPolyExistsPred10 q s l m κ → 1 ≤ d → 3 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → IsCardLePred44 d q r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ L : SchemesCurvesNs564 p (MatrixLinearNs370.AlgClosureLoc6 p) d q, ∀ τ : CoreArithmeticNs2806 r → ℝ, (∀ x, 0 ≤ τ x) →
      ∃ e : Fin d → ℕ, IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (∏ i, X (CoreArithmeticNs2806.coreArithmeticDef_472, i) ^ e i) ∈
        submoduleWittMvpolyDef_10 p (MatrixLinearNs370.AlgClosureLoc6 p) d r m k (L.primePrimeDef r (wittSubspaceDef_242 q m)) τ (absDef_528 d q r s l m κ τ)
          (absDef_218 d q s l m κ) (d + 1)


def polyMvpolyPolyDef_2 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R := aeval ![1, Polynomial.X] G

def WittSubspaceWittNs4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (q : ℕ) (G : MvPolynomial (Fin 2) (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))), 1 ≤ q →
    G.IsHomogeneous q → IsUnit (coeffSumDef_4 G 0 1) →
    ∀ (h_step_hyp_61374 : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (u w : Polynomial (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))), IsUnit h_step_hyp_61374 →
      u * polyMvpolyPolyDef_2 G + w * Polynomial.derivative (polyMvpolyPolyDef_2 G) = Polynomial.C h_step_hyp_61374 →
      ∃ θ : Fin q → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p), Function.Injective (fun v => (θ v).coeff 0) ∧
        G = C (coeffSumDef_4 G 0 1) * ∏ v, (X 1 - C (θ v) * X 0)

section Field
variable {F : Type} [Field F] [NumberField F]

structure MvpolyPolyStruct354 (d q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ : 𝓞 F) (h o A N : ℝ)
    (z : CoreArithmeticNs2806 r → 𝓞 F) : Prop where
  rel : ∀ i, eval z (mvpolyPolyAbsDef_2 (𝓞 F) r K' G s₀ n₀ M i) = 0
  IsMvpolyPolySuppLePred16 : G.IsHomogeneous q
  coeff : ∀ i, logHeightFinrankDef_2 (G.coeff i) ≤ o
  matrix_linear_eq_lem_10600 : ∃ (h_step_hyp_61374 : 𝓞 F) (u w : Polynomial (𝓞 F)), Δ = coeffSumDef_4 G 0 1 * h_step_hyp_61374 ∧
    u * polyMvpolyPolyDef_2 G + w * Polynomial.derivative (polyMvpolyPolyDef_2 G) = Polynomial.C h_step_hyp_61374
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ Δ ≠ 0 ∧ z CoreArithmeticNs2806.coreArithmeticDef_472 ≠ 0
  const : r * artinGaloisDef s₀ ≤ o ∧ artinGaloisDef n₀ ≤ o ∧ artinGaloisDef M ≤ o ∧ logHeightFinrankDef_2 Δ ≤ o
  small : 0 ≤ o ∧ o ≤ h
  point : logHeightFinrankDef_2 (z CoreArithmeticNs2806.coreArithmeticDef_472) ≤ h + o ∧ logHeightFinrankDef_2 (z CoreArithmeticNs2806.mvpolyPolyDerivDef) ≤ h + o
  norm_a : d * (h - o) ≤ artinGaloisDef (Algebra.norm ℤ (z CoreArithmeticNs2806.coreArithmeticDef_472))
  mean : 0 ≤ A ∧ A ≤ q * h + o
  beta : logHeightFinrankDef_2 (z CoreArithmeticNs2806.beta) ≤ (q * h - A + o) / r
  core : logHeightFinrankDef_2 (z CoreArithmeticNs2806.matrix_linear_prop_of_matrix_lem) ≤ A + o
  lead : d * (K' * (h - o) + (1 - 2 / (r : ℝ)) * A - N - o) ≤ artinGaloisDef (Algebra.norm ℤ (z CoreArithmeticNs2806.lead))
  all : ∀ x, logHeightFinrankDef_2 (z x) ≤ (2 * K' + 9 * d * q) * h

end Field

def IsFinrankLePred54 (cF : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d q r K' : ℕ), Module.finrank ℚ F = d → 3 ≤ q → 2 ≤ r →
    ∀ G : MvPolynomial (Fin 2) (𝓞 F), G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) →
    ∀ B : ℝ, 0 ≤ B → (∀ i, logHeightFinrankDef_2 (G.coeff i) ≤ B) → ∀ a b : 𝓞 F, b ≠ 0 → coeffSumDef_4 G a b ≠ 0 →
      cF d q r * (discrLogAbsDef_6 F + B) ≤ AbcStatement.ht ((a : F) / b) →
      ∃ (h : ℝ) (G' : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ : 𝓞 F) (A : ℝ) (z : CoreArithmeticNs2806 r → 𝓞 F),
        AbcStatement.ht ((a : F) / b) ≤ h ∧
        MvpolyPolyStruct354 d q r K' G' s₀ n₀ M Δ h (cF d q r * (discrLogAbsDef_6 F + B)) A (IsPrimeSpectrumIdealNormIdealLtPred10 q G a b) z

end Arithmetic2.WittSubspaceNs82

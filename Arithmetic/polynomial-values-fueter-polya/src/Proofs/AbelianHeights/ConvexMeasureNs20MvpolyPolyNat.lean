module
public import Proofs.WittSubspace.Frames2PadicNormLog
public import Mathlib.RingTheory.KrullDimension.Basic

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.ConvexMeasureNs20
open MvPolynomial Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128 Arithmetic2.TorusFourierNs28.Frames2

def IsMvpolyPolyNatDegExistsPred8 {m : ℕ} (I : Set (MvPolynomial (Fin m) ℚ)) (x : Fin m → ℤ) : Prop :=
  ∃ p : Fin m → Polynomial ℚ, (∃ i, 0 < (p i).natDegree) ∧ (∀ i, (p i).eval 0 = x i) ∧
    ∀ F ∈ I, aeval p F = 0

def PolynomialRingsNs1882 (V : ℕ → ℕ) : Prop := ∀ n m : ℕ, m ≤ n → ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ n) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, aeval (fun i => (x i : ℚ)) F = 0) ∧ ¬ IsMvpolyPolyNatDegExistsPred8 I x) →
      (T.card : ℝ) ≤ V n * X ^ (1 / (n + 1) : ℝ)

variable {Z : Type} {r s : ℕ}

def mvpolyPolyIdealDef_128 (ρ : Fin s → MvPolynomial (Z ⊕ (Fin r ⊕ Fin s)) ℤ) (z : Z → ℚ) (H : MvPolynomial (Fin r) ℚ) :
    Set (MvPolynomial (Fin (r + s)) ℚ) :=
  insert (rename (fun a => finSumFinEquiv (.inl a)) H)
    (Set.range fun i => rename finSumFinEquiv (aeval (Sum.elim (fun j => C (z j)) X) (ρ i)))

def polynomialRingsDef_674 (G : ℕ → ℕ) (g : ℕ) (z : Z → ℚ) [Fintype Z] (m : ℕ) (X : ℝ) : ℝ :=
  (1 / (g + 1) : ℝ) * (∑ j, Height.logHeight₁ (z j) + m * Real.log X) + G (g + 1)

def IsMvpolyPolyPrimeExistsPred8 : Prop := ∀ (G V : ℕ → ℕ), IsWittSubspaceEqPred96 G → PolynomialRingsNs1882 V → ∀ (g r s : ℕ) (Z : Type) [Fintype Z]
  (ρ : Fin s → MvPolynomial (Z ⊕ (Fin r ⊕ Fin s)) ℤ) (z : Z → ℚ) (X : ℝ) (T : Finset (Fin r ⊕ Fin s → ℤ)),
    Fintype.card (Z ⊕ (Fin r ⊕ Fin s)) ≤ g → (∀ i, Bounded2 g (ρ i)) → 1 ≤ X →
    (∀ x ∈ T, ∀ l, |(x l : ℝ)| ≤ X) → (∀ x ∈ T, ∃ v, IsMatrixLinearEqZeroPred40 ρ z (fun l => (x l : ℚ)) v) →
    (∀ x ∈ T, ∀ v, IsMatrixLinearEqZeroPred40 ρ z (fun l => (x l : ℚ)) v → ∃ (I : Fin r → Fin r ⊕ Fin s)
      (b : Nat.Primes → Fin r → Fin r ⊕ Fin s), matrixDetDef_4 (fun l => (x l : ℚ)) v I ≠ 0 ∧
        (∀ q, matrixDetDef_4 (fun l => (x l : ℚ)) v (b q) ≠ 0) ∧
        polynomialRingsDef_674 G g z (r + s) X < IsPadicNormLogPrimeExistsPred z (fun l => (x l : ℚ)) v I b) →
    (∀ H : MvPolynomial (Fin r) ℚ, H ≠ 0 → H.totalDegree ≤ G g →
      ringKrullDim (MvPolynomial (Fin (r + s)) ℚ ⧸ Ideal.span (mvpolyPolyIdealDef_128 ρ z H)) ≤ 1 ∧
      ∀ x ∈ T, eval (fun a => (x (.inl a) : ℚ)) H = 0 →
        ¬ IsMvpolyPolyNatDegExistsPred8 (mvpolyPolyIdealDef_128 ρ z H) fun m => x (finSumFinEquiv.symm m)) →
      (T.card : ℝ) ≤ V (G g + g) * X ^ (1 / (G g + g + 1) : ℝ)

def AbelianHeightsNs68 : Prop := PrimeStruct18 → IsMvpolyPolyPrimeExistsPred8

end Arithmetic2.TorusFourierNs28.ConvexMeasureNs20

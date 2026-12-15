module
public import Proofs.PolynomialRings.CoreArithmeticNs2430CombinatoricsGraphNs722
public import Mathlib.RingTheory.KrullDimension.Basic

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430
open Polynomial

def IsMvpolyPolyNatDegExistsPred8 {m : ℕ} (I : Set (MvPolynomial (Fin m) ℚ)) (x : Fin m → ℤ) : Prop :=
  ∃ p : Fin m → ℚ[X], (∃ i, 0 < (p i).natDegree) ∧ (∀ i, (p i).eval 0 = x i) ∧ ∀ F ∈ I, MvPolynomial.aeval p F = 0

def PolynomialRingsNs1882 (V : ℕ → ℕ) : Prop := ∀ g m : ℕ, m ≤ g → ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ g) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ IsMvpolyPolyNatDegExistsPred8 I x) →
      (T.card : ℝ) ≤ V g * X ^ (1 / (g + 1) : ℝ)

def zmodDef_404 (G : ℚ[X][X]) : MvPolynomial (Fin 2) ℚ :=
  G.eval₂ (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

def PolynomialRingsNs766 : Prop := ∀ (S : Type) [CommRing S] [Algebra ℚ S] (G : ℚ[X][X]) (s t : S),
  MvPolynomial.aeval ![s, t] (zmodDef_404 G) = G.eval₂ (eval₂RingHom (algebraMap ℚ S) s) t

def PolynomialRingsNs682 : Prop := ∀ (G : ℚ[X][X]) (r : ℕ), IsCoeffEqZeroPred2 G r → (zmodDef_404 G).totalDegree ≤ r

def PolynomialRingsNs880 : Prop := ∀ G : ℚ[X][X], G ≠ 0 →
  ringKrullDim (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {zmodDef_404 G}) ≤ 1

def ArtinGaloisEmbeddingNs : Prop := ∀ (G : ℚ[X][X]) (g : ℕ) (p q : ℚ[X]), IsIrredEqPred G → IsFinrankEventuallyPred G g → 1 ≤ g →
  G.eval₂ (eval₂RingHom (algebraMap ℚ ℚ[X]) p) q = 0 → p.natDegree = 0 ∧ q.natDegree = 0

def IsNatDegEqZeroPred2 : Prop := ∀ (G : ℚ[X][X]) (r : ℕ) (p q : ℚ[X]), IsCoeffEqZeroPred2 G r →
  IsPolynomialRingsNeZeroPred50 G r → G.eval₂ (eval₂RingHom (algebraMap ℚ ℚ[X]) p) q = 0 → p.natDegree = 0 ∧ q.natDegree = 0

def IsNcardExistsPred36 (V : ℕ → ℕ) : Prop := ∀ (r g : ℕ), r ≤ g → 2 ≤ g → ∀ (G : ℚ[X][X]) (a b : ℤ) (N : ℝ),
  IsIrredEqPred G → IsCoeffEqZeroPred2 G r → (∃ e, 1 ≤ e ∧ IsFinrankEventuallyPred G e) → 1 ≤ N →
    ((IsAbsEqZeroPred10 G a b N).ncard : ℝ) ≤ V g * N ^ (1 / (g + 1) : ℝ)

def IsNcardNeZeroPred (V : ℕ → ℕ) : Prop := ∀ (r g : ℕ), r ≤ g → 2 ≤ g → ∀ (G : ℚ[X][X]) (X : ℝ), G ≠ 0 →
  IsCoeffEqZeroPred2 G r → IsPolynomialRingsNeZeroPred50 G r → 1 ≤ X → ((IsAbsEqZeroPred36 G X).ncard : ℝ) ≤ V g * X ^ (1 / (g + 1) : ℝ)

def PolynomialRingsNs2124 : Prop := ∀ V : ℕ → ℕ, PolynomialRingsNs1882 V → IsPolynomialRingsEqPred402 → IsPolynomialRingsEqPred686 → CoreArithmeticNs478 →
  ArtinGaloisNs358 → PolynomialRingsNs766 → PolynomialRingsNs682 → PolynomialRingsNs880 → ArtinGaloisEmbeddingNs → IsNcardExistsPred36 V

def IsPolynomialRingsEqPred368 : Prop := ∀ V : ℕ → ℕ, PolynomialRingsNs1882 V → PolynomialRingsNs766 → PolynomialRingsNs682 → PolynomialRingsNs880 →
  IsNatDegEqZeroPred2 → IsNcardNeZeroPred V

def IsPolynomialRingsEqPred786 : Prop := ∀ V : ℕ → ℕ, IsNcardExistsPred36 V → IsNcardExistsPred16

def IsPolynomialRingsEqPred196 : Prop := ∀ V : ℕ → ℕ, IsNcardNeZeroPred V → CoreArithmeticContinuityNs

def IsPolynomialRingsExistsPred120 : Prop := ∀ m r : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ r) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ IsMvpolyPolyNatDegExistsPred8 I x) →
      (T.card : ℝ) ≤ C * X ^ ε

def IsPolynomialRingsEqPred536 : Prop := ∀ V : ℕ → ℕ, PolynomialRingsNs1882 V → IsPolynomialRingsExistsPred120

end Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430

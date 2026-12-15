import Proofs.AbelianHeights.AbelianHeightsNs210AlgebraicNumbers

namespace WittSubspaceNs454

open Finset Height MvPolynomial AbelianHeightsNs210 Module

def ev {A R : Type} [Zero A] [Semiring R] (c : A → R) (g : List (List A)) (x y : R) : R :=
  ∑ j ∈ range g.length, ∑ i ∈ range (g.getD j []).length, c ((g.getD j []).getD i 0) * x ^ i * y ^ j

def polynomialRingsDef_916 (B : ℕ) : Finset ℚ := (range (2 * B + 1) ×ˢ range B).image fun z => (z.1 - B) / (z.2 + 1)

def matrixDef_758 (B : ℕ) (g : List (List ℤ)) : Finset (ℚ × ℚ) :=
  (polynomialRingsDef_916 B ×ˢ polynomialRingsDef_916 B).filter fun P => ev Int.cast g P.1 P.2 = 0

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def matrixDef (v : Fin n → ℚ) : Matrix (Fin n) (Fin n) ℚ := ∑ i, v i • (T i).map Int.cast

def box (B : ℕ) : Finset (Fin n → ℚ) := Fintype.piFinset fun _ =>
  polynomialRingsDef_916 (n.factorial * (n * ((∑ i, ∑ j, ∑ k, (T i j k).natAbs) + B ^ 2) ^ 2) ^ n * B)

def points_2 (B : ℕ) (g : List (List (Fin n → ℚ))) : Finset ((Fin n → ℚ) × (Fin n → ℚ)) :=
  (box T B ×ˢ box T B).filter fun P => ev (matrixDef T) g (matrixDef T P.1) (matrixDef T P.2) = 0

def PolynomialRingsNs34 : Prop :=
  (∀ (B : ℕ) (g : List (List ℤ)), (∀ x y : ℚ, aeval ![x, y] (tensor_liouville_eq_lem_910 g) = 0 → mulHeight₁ x ≤ B ∧ mulHeight₁ y ≤ B) →
    ∀ x y : ℚ, (x, y) ∈ matrixDef_758 B g ↔ aeval ![x, y] (tensor_liouville_eq_lem_910 g) = 0) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (b : Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ),
    (∀ i j, b i * b j = ∑ k, T i k j • b k) → ∀ (B : ℕ) (g : List (List (Fin n → ℚ))) (G : MvPolynomial (Fin 2) K),
      G = tensor_liouville_eq_lem_910 (g.map fun r => r.map fun v => ∑ i, v i • b i) →
      (∀ x y : K, eval ![x, y] G = 0 → mulHeight₁ x ≤ B ∧ mulHeight₁ y ≤ B) →
        ∀ u v, (u, v) ∈ points_2 T B g ↔ eval ![∑ i, u i • b i, ∑ i, v i • b i] G = 0) ∧
  ∀ (K : Type) [Field K] [NumberField K], ∃ (n : ℕ) (b : Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ),
    ∀ i j, b i * b j = ∑ k, T i k j • b k

end WittSubspaceNs454

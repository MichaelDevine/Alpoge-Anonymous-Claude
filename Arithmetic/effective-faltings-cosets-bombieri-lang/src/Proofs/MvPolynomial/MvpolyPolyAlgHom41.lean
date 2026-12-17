module
public import Proofs.MvPolynomial.MvpolyPolyPrime5

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs5030

open Polynomial Finset Real Filter Topology

def polyDef_135 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    polyDef_27 f k

def auxDef_11114 : Prop := polyEvalDef_38 → polyDef_135

def polyPrimeEvalDef_12 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (0 < polyPrimeIInfDef f k ↔ ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m)

def polyPrimeEvalDef_9 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) →
      {m : ℤ | primeDef_10 k (f.eval m)}.Infinite

def auxDef_3574 : Prop := polyEvalDef_38 → polyPrimeEvalDef_9

open scoped Classical in
def auxDef_1942 : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N H : ℕ, N₀ ≤ N → (N : ℝ) ^ η ≤ H → H ≤ N →
    |(#{m ∈ Ioc N (N + H) | Squarefree m} : ℝ) - 6 / π ^ 2 * H| ≤ δ * H

def auxDef_9840 : Prop := polyEvalDef_38 → auxDef_1942

def mvpolyDef_345 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (F.map (Int.castRingHom ℚ)) →
    ∀ k : ℕ, 2 ≤ k → mvpolyDef_233 F k

def auxDef_13929 : Prop := auxDef_11699 → mvpolyDef_345

def mvpolyTendstoNhdsDef : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k : ℕ),
    Tendsto (fun z => mvpolyPrimeProdDef F k z) atTop (𝓝 (mvpolyIInfDef F k))

def mvpolyPrimeEvalDef_5 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k z : ℕ),
    ((#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℤ) - 1) |
        ∀ p ∈ (range (z + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ MvPolynomial.eval x F} : ℕ) : ℝ) =
      ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℝ) ^ n * mvpolyPrimeProdDef F k z

open scoped Classical in
def auxDef_13074 : Prop :=
  ∀ (n : ℕ) (P : (Fin n → ℤ) → Prop) (Q : ℕ), 0 < Q →
    (∀ (x : Fin n → ℤ) (i : Fin n), P (x + Pi.single i (Q : ℤ)) ↔ P x) →
    ∀ (a b : Fin n → ℤ) (L : ℝ), 0 < L → (∀ i, L ≤ ((b i - a i : ℤ) : ℝ)) →
      |(#{x ∈ Icc a b | P x} : ℝ) -
          #(Icc a b) * (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (Q : ℤ) - 1) | P x} : ℝ) / (Q : ℝ) ^ n|
        ≤ 2 * n * Q / L * #(Icc a b)

def mvpolyDef_236 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k : ℕ), 2 ≤ k → mvpolyDef_279 F → mvpolyDef_233 F k

def auxDef_5663 : Prop :=
  mvpolyTendstoNhdsDef → mvpolyPrimeEvalDef_5 → auxDef_13074 → mvpolyDef_236

def polyAlgHomDef_19 : Prop :=
  ∀ (R K : Type) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (f : R[X]), (f.map (algebraMap R K)).Separable →
      ∃ (u v : R[X]) (D : R), D ≠ 0 ∧ u * f + v * derivative f = Polynomial.C D

def polyPrimeDef_3 : Prop :=
  ∀ (f u v : ℤ[X]) (D : ℤ) (p k : ℕ), p.Prime → 1 ≤ k →
    u * f + v * derivative f = Polynomial.C D → ¬ (p : ℤ) ∣ D →
      polyEvalDef_5 f (p ^ k) ≤ f.natDegree

open scoped Classical in
def polyPrimeEvalDef_5 : Prop :=
  ∀ (f u v : ℤ[X]) (D : ℤ), u * f + v * derivative f = Polynomial.C D →
    ∀ (a : ℤ) (H z : ℕ), 1 ≤ z →
      (#{m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧ ¬ (p : ℤ) ∣ D ∧
          (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ 3 * f.natDegree * H / z

def auxDef_3083 : Prop := polyPrimeDef_3 → polyPrimeEvalDef_5

def finsetDef_18 : Prop :=
  ∀ (S : Finset ℤ) (a : ℤ) (H l J j : ℕ), 0 < l → S ⊆ Ioc a (a + H) →
    J * #S ≤ j * (H + J * l) +
      J * #{m ∈ Ioc (a - ((J * l : ℕ) : ℤ)) (a + (H : ℤ)) |
        j < #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S}}

open scoped Classical in
def polyPrimeEvalDef : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ l : ℕ, 0 < l ∧ ∀ J : ℕ, ∃ C : ℝ,
    ∀ (m : ℤ) (P : ℝ), 1 ≤ P → (∀ i < J, f.eval (m + (i * l : ℕ)) ≠ 0) →
      P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ (p : ℤ) ^ 2 ∣ f.eval (m + (i * l : ℕ))} ≤
        C * (|(m : ℝ)| + 1) ^ 2

def auxDef_3797 : Prop := polyEvalDef_38 → polyPrimeEvalDef

def polyDef_31 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → polyPrimeEvalDef_10 f

def auxDef_7181 : Prop :=
  polyAlgHomDef_19 → polyPrimeEvalDef_5 → finsetDef_18 → polyPrimeEvalDef → polyDef_31

def polyDef_133 : Prop :=
  ∀ f : ℤ[X], (polyPrimeEvalDef_10 f → mvpolyDef_279 (mvpolyPolyAevalDef_14 f)) ∧
    ∀ k : ℕ, 1 ≤ k → mvpolyDef_233 (mvpolyPolyAevalDef_14 f) k → polyDef_27 f k

def auxDef_10337 : Prop :=
  polyAlgHomDef_19 → polyPrimeDef_3 → polyPrimeEvalDef_12

def auxDef_3187 : Prop := polyPrimeIInfDef X 2 = 6 / π ^ 2

def auxDef_8722 : Prop :=
  mvpolyDef_236 → polyDef_133 → polyDef_31 → polyDef_135

def auxDef_12448 : Prop :=
  polyDef_135 → polyPrimeEvalDef_12 → polyPrimeEvalDef_9

def auxDef_5607 : Prop :=
  polyDef_135 → auxDef_3187 → auxDef_1942

end AuxNs3019.AuxNs5030

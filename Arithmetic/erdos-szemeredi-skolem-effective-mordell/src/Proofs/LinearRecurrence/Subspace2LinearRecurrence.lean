module
public import Proofs.WittSubspace.Subspace2DiscrLogAbs
public import Proofs.WittSubspace.Subspace2WittSubspace416

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

def IsLinearRecurrence {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  ∀ m, u (m + k) = ∑ i : Fin k, a i * u (m + i)

def recurrenceCharPoly {k : ℕ} (a : Fin k → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ k - ∑ i : Fin k, Polynomial.C (a i : ℚ) * Polynomial.X ^ (i : ℕ)

def IsSimpleRecurrence (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  IsLinearRecurrence a u ∧ (recurrenceCharPoly a).Separable ∧ (recurrenceCharPoly a).coeff 0 ≠ 0 ∧
    (∀ i, |a i| ≤ H) ∧ ∀ i < k, |u i| ≤ H

def sumDef_274 {n : ℕ} (e z : Fin n → ℂ) (m : ℕ) : ℂ := ∑ s, e s * z s ^ m

def normSumDef_4 {n : ℕ} (e z : Fin n → ℂ) (R : ℝ) (m : ℕ) : ℂ :=
  ∑ s ∈ Finset.univ.filter (fun s => ‖z s‖ = R), e s * z s ^ m

def IsNormEqPred {n : ℕ} (x : Fin n → ℂ) : Prop := ∀ j, ‖x j‖ = 1

def prodDef_58 {n : ℕ} (x : Fin n → ℂ) (b : Fin n → ℤ) : ℂ := ∏ j, x j ^ b j

def sumDef_626 {s m : ℕ} (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ) (x : Fin s → ℂ) : ℂ :=
  ∑ i, c i * prodDef_58 x (e i)

def sumDef_182 {s : ℕ} (D : ℕ) (x : Fin s → ℂ) : ℝ :=
  ∑ j, (x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re

def linearRecurrenceDef_52 (d h : ℕ) : ℕ := 2 * 3 ^ (d * (4 * h + 1))

def linearRecurrenceDef_144 (d : ℕ) : ℕ := 4 * d ^ 2 * (2 ^ (d + 2) + 1) ^ (d + 1)

def linearRecurrenceDef_194 (n d h : ℕ) : ℕ := (n * h * linearRecurrenceDef_144 d + 2 * n + 2) ^ n + 1

def linearRecurrenceDef_158 (n β : ℕ) : ℕ := n.factorial * (β + 1) ^ n

def linearRecurrenceDef_128 (n k : ℕ) : ℕ := 16 * (n + 1) ^ 2 * k ^ 4

def linearRecurrenceDef_210 (n k κ : ℕ) : ℕ := 4 * κ * (2 * linearRecurrenceDef_128 n k + 1) ^ n + 1

def linearRecurrenceDef_132 (s D₀ : ℕ) : ℕ := 2 * s * D₀ + 1

def IsMatrixLinearLePred90 {s : ℕ} (D : ℕ) (b : Fin s → Fin (2 * D)) : Fin s → ℤ := fun j => (b j : ℤ) - D

def linearRecurrenceDef_234 (s D₀ : ℕ) : ℕ := (s * (2 * s * D₀ + 2 * D₀ + 1) + 1) * (s + 1)

def polyMatrixDef (s m D₀ h : ℕ) : ℕ :=
  m * ((m + 1) ^ linearRecurrenceDef_234 s D₀ * (linearRecurrenceDef_234 s D₀ * (h + D₀ + 1) + 1) + h + 1)

def polyPolyMatrixDef {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (Polynomial R)) : Polynomial (Polynomial R) :=
  Matrix.det (Matrix.of fun a b =>
    (if a = b then Polynomial.C Polynomial.X else 0) - (A a b).map Polynomial.C)

def linearRecurrenceDef_114 (N T hA : ℕ) : ℕ := N.factorial * (T + 2) ^ N * (N * hA + 1)

def linearRecurrenceDef_18 (d s m D₀ h : ℕ) : ℕ :=
  ((2 * linearRecurrenceDef_132 s D₀) ^ s + 1) *
    3 ^ (2 * d * linearRecurrenceDef_114 ((2 * linearRecurrenceDef_132 s D₀) ^ s) (linearRecurrenceDef_234 s D₀) (polyMatrixDef s m D₀ h))

def torsionBound (d : ℕ) : ℕ := (2 * d) ^ (d + 1)

def linearRecurrenceDef_124 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n d h D : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup (fun n' => A n' 0 d (2 * linearRecurrenceDef_52 d h * n * h)) *
      (1 + 2 * n * h + D) + 2 * linearRecurrenceDef_52 d h * (n + 2 * d * h) + 1

def linearRecurrenceDef_178 (n d h : ℕ) : ℕ :=
  let Lt := torsionBound d
  let hν := 2 * h * Lt
  let hc := 2 * h + 2 * h * Lt + 2
  let δ := linearRecurrenceDef_18 d n (2 * n) (linearRecurrenceDef_158 n (linearRecurrenceDef_194 n d hν)) hc
  let k := 2 * n * 3 ^ (d * hc) * δ + 1
  2 * Lt * (linearRecurrenceDef_210 n k (3 ^ (d * (n * linearRecurrenceDef_128 n k * hν + 1))) + 2)

def linearRecurrenceDef_94 (k H : ℕ) : ℕ := 8 * k ^ 3 * (H + 1)

def linearRecurrenceDef_160 (k H d : ℕ) : ℕ := k * (linearRecurrenceDef_94 k H + torsionBound d * H + 1)

def linearRecurrenceDef_170 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  (Finset.range (k.factorial + 1)).sup fun d => torsionBound d *
    ((Finset.range (k + 1)).sup (fun n => linearRecurrenceDef_124 A n d (linearRecurrenceDef_160 k H d) (C k d * (1 + k * H))) + 1)

def linearRecurrenceDef_22 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  (Finset.range (k.factorial + 1)).sup fun d => torsionBound d *
    ((Finset.range (k + 1)).sup (fun n => linearRecurrenceDef_124 A n d (linearRecurrenceDef_160 k H d) (C k d * (1 + k * H)) +
      linearRecurrenceDef_178 n d (linearRecurrenceDef_160 k H d)) + 1)

end Arithmetic2.Roth.Subspace2

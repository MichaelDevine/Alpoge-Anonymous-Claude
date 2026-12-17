module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace87
public import Proofs.NumberField.NumberFieldPlaceFinrank48

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

def SatisfiesIntegerRecurrence {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  ∀ m, u (m + k) = ∑ i : Fin k, a i * u (m + i)

def recurrenceCharPoly_2 {k : ℕ} (a : Fin k → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ k - ∑ i : Fin k, Polynomial.C (a i : ℚ) * Polynomial.X ^ (i : ℕ)

def IsSimpleRecurrenceInternal (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  SatisfiesIntegerRecurrence a u ∧ (recurrenceCharPoly_2 a).Separable ∧ (recurrenceCharPoly_2 a).coeff 0 ≠ 0 ∧
    (∀ i, |a i| ≤ H) ∧ ∀ i < k, |u i| ≤ H

def complexSumDef_30 {n : ℕ} (e z : Fin n → ℂ) (m : ℕ) : ℂ := ∑ s, e s * z s ^ m

def complexNormFinsetDef_7 {n : ℕ} (e z : Fin n → ℂ) (R : ℝ) (m : ℕ) : ℂ :=
  ∑ s ∈ Finset.univ.filter (fun s => ‖z s‖ = R), e s * z s ^ m

def complexNormDef_5 {n : ℕ} (x : Fin n → ℂ) : Prop := ∀ j, ‖x j‖ = 1

def complexProdDef_11 {n : ℕ} (x : Fin n → ℂ) (b : Fin n → ℤ) : ℂ := ∏ j, x j ^ b j

def complexSumDef_74 {s m : ℕ} (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ) (x : Fin s → ℂ) : ℂ :=
  ∑ i, c i * complexProdDef_11 x (e i)

def complexSumDef_22 {s : ℕ} (D : ℕ) (x : Fin s → ℂ) : ℝ :=
  ∑ j, (x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re

def auxDef_3594 (d h : ℕ) : ℕ := 2 * 3 ^ (d * (4 * h + 1))

def auxDef_8740 (d : ℕ) : ℕ := 4 * d ^ 2 * (2 ^ (d + 2) + 1) ^ (d + 1)

def auxDef_11550 (n d h : ℕ) : ℕ := (n * h * auxDef_8740 d + 2 * n + 2) ^ n + 1

def auxDef_9929 (n β : ℕ) : ℕ := n.factorial * (β + 1) ^ n

def auxDef_7292 (n k : ℕ) : ℕ := 16 * (n + 1) ^ 2 * k ^ 4

def auxDef_12223 (n k κ : ℕ) : ℕ := 4 * κ * (2 * auxDef_7292 n k + 1) ^ n + 1

def auxDef_7611 (s D₀ : ℕ) : ℕ := 2 * s * D₀ + 1

def auxDef_7119 {s : ℕ} (D : ℕ) (b : Fin s → Fin (2 * D)) : Fin s → ℤ := fun j => (b j : ℤ) - D

def auxDef_13713 (s D₀ : ℕ) : ℕ := (s * (2 * s * D₀ + 2 * D₀ + 1) + 1) * (s + 1)

def auxDef_1522 (s m D₀ h : ℕ) : ℕ :=
  m * ((m + 1) ^ auxDef_13713 s D₀ * (auxDef_13713 s D₀ * (h + D₀ + 1) + 1) + h + 1)

def polyMatrixDetDef_5 {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (Polynomial R)) : Polynomial (Polynomial R) :=
  Matrix.det (Matrix.of fun a b =>
    (if a = b then Polynomial.C Polynomial.X else 0) - (A a b).map Polynomial.C)

def auxDef_6472 (N T hA : ℕ) : ℕ := N.factorial * (T + 2) ^ N * (N * hA + 1)

def auxDef_1116 (d s m D₀ h : ℕ) : ℕ :=
  ((2 * auxDef_7611 s D₀) ^ s + 1) *
    3 ^ (2 * d * auxDef_6472 ((2 * auxDef_7611 s D₀) ^ s) (auxDef_13713 s D₀) (auxDef_1522 s m D₀ h))

def auxDef_661 (d : ℕ) : ℕ := (2 * d) ^ (d + 1)

def finsetDef_235 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n d h D : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup (fun n' => A n' 0 d (2 * auxDef_3594 d h * n * h)) *
      (1 + 2 * n * h + D) + 2 * auxDef_3594 d h * (n + 2 * d * h) + 1

def auxDef_10772 (n d h : ℕ) : ℕ :=
  let Lt := auxDef_661 d
  let hν := 2 * h * Lt
  let hc := 2 * h + 2 * h * Lt + 2
  let δ := auxDef_1116 d n (2 * n) (auxDef_9929 n (auxDef_11550 n d hν)) hc
  let k := 2 * n * 3 ^ (d * hc) * δ + 1
  2 * Lt * (auxDef_12223 n k (3 ^ (d * (n * auxDef_7292 n k * hν + 1))) + 2)

def auxDef_5308 (k H : ℕ) : ℕ := 8 * k ^ 3 * (H + 1)

def auxDef_9933 (k H d : ℕ) : ℕ := k * (auxDef_5308 k H + auxDef_661 d * H + 1)

def finsetDef_329 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  (Finset.range (k.factorial + 1)).sup fun d => auxDef_661 d *
    ((Finset.range (k + 1)).sup (fun n => finsetDef_235 A n d (auxDef_9933 k H d) (C k d * (1 + k * H))) + 1)

def finsetDef_59 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  (Finset.range (k.factorial + 1)).sup fun d => auxDef_661 d *
    ((Finset.range (k + 1)).sup (fun n => finsetDef_235 A n d (auxDef_9933 k H d) (C k d * (1 + k * H)) +
      auxDef_10772 n d (auxDef_9933 k H d)) + 1)

end aux_sym_5167.AuxNs191.AuxNs380

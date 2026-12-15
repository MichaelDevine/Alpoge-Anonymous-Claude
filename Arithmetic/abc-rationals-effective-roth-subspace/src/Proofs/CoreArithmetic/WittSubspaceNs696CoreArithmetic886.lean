import Proofs.MatrixLinear.WittSubspaceNs696MatrixLinearNs966
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
def coreArithmeticDef_886 (N t : ℕ) : ℕ := 8 * N * (t + 1) + 1
def coreArithmeticDef_474 (N q : ℕ) : ℕ := 2 * (Nat.log 2 (q * N) + 4)
def coreArithmeticDef_2596 (N q t : ℕ) : ℕ := coreArithmeticDef_886 N t ^ 2 * coreArithmeticDef_474 N q - 1
def coreArithmeticDef_2504 (N q t : ℕ) : ℕ := coreArithmeticDef_886 N t ^ 2 * coreArithmeticDef_474 N q - coreArithmeticDef_886 N t * coreArithmeticDef_474 N q - 1
def coreArithmeticDef_1920 (N q t : ℕ) : ℕ := 3 * coreArithmeticDef_886 N t * coreArithmeticDef_474 N q + 1
def coreArithmeticDef_70 (N q d t : ℕ) : ℕ := 2 * d * N ^ 2 * (coreArithmeticDef_2504 N q t + coreArithmeticDef_1920 N q t) + 1
def coreArithmeticDef_228 (N q d t : ℕ) : ℕ := 4 * coreArithmeticDef_2596 N q t + 8 * coreArithmeticDef_70 N q d t + 5
def coreArithmeticDef_776 (N q d t : ℕ) : ℕ := d * (N * (coreArithmeticDef_2504 N q t + coreArithmeticDef_1920 N q t) ^ 2 + 1)
def coreArithmeticDef_138 (N q d t : ℕ) : ℕ := N * (coreArithmeticDef_2504 N q t + coreArithmeticDef_1920 N q t) * coreArithmeticDef_228 N q d t
def polynomialRingsDef_772 (N q t : ℕ) : ℕ := 16 * N * coreArithmeticDef_2596 N q t * (t + 1)
def matrixLinearDef_1192 (N q t : ℕ) : ℕ := (polynomialRingsDef_772 N q t - coreArithmeticDef_2596 N q t) * coreArithmeticDef_2504 N q t
def coreArithmeticDef_226 (N q d t : ℕ) : ℕ := (2 * coreArithmeticDef_138 N q d t) ^ 4 ^ coreArithmeticDef_2596 N q t + (coreArithmeticDef_2596 N q t + 1) * coreArithmeticDef_138 N q d t
def absDef_306 (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * coreArithmeticDef_228 N q d t * (2 * coreArithmeticDef_70 N q d t * coreArithmeticDef_776 N q d t + 2 * coreArithmeticDef_70 N q d t) + coreArithmeticDef_228 N q d t +
    2 * coreArithmeticDef_226 N q d t * N)
def absDef_442 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * coreArithmeticDef_226 N q d t
  | j + 2 => absDef_442 N q d t u (j + 1) + coreArithmeticDef_226 N q d t +
      (d - 1) * (4 * (absDef_442 N q d t u (j + 1) + coreArithmeticDef_226 N q d t) + 2 + absDef_306 N q d t u)
def absDef_570 (N q d t u j : ℕ) : ℕ := 4 * (absDef_442 N q d t u (j - 1) + coreArithmeticDef_226 N q d t) + 2 + absDef_306 N q d t u
def absDef_432 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => coreArithmeticDef_228 N q d t
  | j + 1 => absDef_570 N q d t u (j + 2)
def coreArithmeticDef_2558 (N q d t : ℕ) : ℕ :=
  4 * coreArithmeticDef_70 N q d t * coreArithmeticDef_776 N q d t + matrixLinearDef_1192 N q t * q * N + 4 * coreArithmeticDef_70 N q d t + 4 * N + 4
def polynomialRingsDef_150 (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + coreArithmeticDef_2596 N q t + polynomialRingsDef_772 N q t + coreArithmeticDef_70 N q d t + coreArithmeticDef_228 N q d t + coreArithmeticDef_776 N q d t + matrixLinearDef_1192 N q t + coreArithmeticDef_138
      N q d t +
    coreArithmeticDef_226 N q d t + absDef_306 N q d t u + absDef_442 N q d t u (d + 1) + absDef_570 N q d t u (d +
        1) + coreArithmeticDef_2558 N q d t + 10) ^ 8

def absSumDef_6 (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : MatrixLinearNs966 N q d → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * coreArithmeticDef_70 N q d t + 1 / (2 * coreArithmeticDef_776 N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * coreArithmeticDef_70 N q d t + c ρ i + 1 / (2 * coreArithmeticDef_776 N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * coreArithmeticDef_70 N q d t - (coreArithmeticDef_2504 N q t * ∑ i, c ρ i + N * coreArithmeticDef_1920 N q t) + 1 / (2 * coreArithmeticDef_776 N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * coreArithmeticDef_70 N q d t : ℝ), (2 * coreArithmeticDef_70 N q d t + 1 / (2 * coreArithmeticDef_776 N q d t)) * coreArithmeticDef_776 N q d t + 2 * coreArithmeticDef_70 N q d
        t, coreArithmeticDef_2558 N q d t,
      (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, coreArithmeticDef_2558 N q d t, coreArithmeticDef_2558 N q d t] : Fin 8 → ℝ) k
  | _ => coreArithmeticDef_2558 N q d t

def absDef_352 (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * coreArithmeticDef_70 N q d t * coreArithmeticDef_776 N q d t + coreArithmeticDef_70 N q d t + 1) * coreArithmeticDef_228 N q d t
  | j + 1 => d * (coreArithmeticDef_228 N q d t * ((2 * coreArithmeticDef_70 N q d t + 1 / (2 * coreArithmeticDef_776 N q d t)) * coreArithmeticDef_776 N q d t + 2 * coreArithmeticDef_70 N q
      d t) +
      coreArithmeticDef_226 N q d t * N) + (1 + 1 / (4 * d)) * h' * absDef_442 N q d t u (j + 2)

end ExplicitBounds.WittSubspaceNs696

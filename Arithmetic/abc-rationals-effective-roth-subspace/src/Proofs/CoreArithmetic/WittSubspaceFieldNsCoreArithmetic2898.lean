import Proofs.PolynomialRings.WittSubspaceFieldNsMvpolyPolyProd
import Proofs.CoreArithmetic.WittSubspaceNs696Kappa4

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2

def coreArithmeticDef_2898 (N t : ℕ) : ℕ := 64 * N * (t + 1)
def coreArithmeticDef_1244 (N q t : ℕ) : ℕ := coreArithmeticDef_2898 N t ^ 2 * (2 * kappa6 N q) - 1
def prod_eq_lem_196 (N q t : ℕ) : ℕ := 48 * N * (coreArithmeticDef_1244 N q t + 1) * (t + 1)
def coreArithmeticDef_2268 (N q d t : ℕ) : ℕ := (4 * coreArithmeticDef_1244 N q t + 4) * (coreArithmeticDef_1244 N q t + 1) * (prod_eq_lem_196 N q t + 1) + 8 * kappa11 N
    q d t + 5
def coreArithmeticDef_430 (N q d t : ℕ) : ℕ := d * ((coreArithmeticDef_1244 N q t + 1) * N * (kappa9 N q t + kappa8 N q) + 1)
def coreArithmeticDef_1994 (N q d t : ℕ) : ℕ := N * (kappa9 N q t + kappa8 N q) * coreArithmeticDef_2268 N q d t
def coreArithmeticDef_2922 (N q t : ℕ) : ℕ := (prod_eq_lem_196 N q t - coreArithmeticDef_1244 N q t) * kappa9 N q t
def coreArithmeticDef_1526 (N q t : ℕ) : ℕ := kappa9 N q t * N * prod_eq_lem_196 N q t
def coreArithmeticDef_2502 (N q d t : ℕ) : ℕ := wittSubspaceDef_302 (coreArithmeticDef_1244 N q t) (coreArithmeticDef_1994 N q d t)
def absDef_366 (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * coreArithmeticDef_2268 N q d t * (2 * kappa11 N q d t * coreArithmeticDef_430 N q d t + 2 * kappa11 N q d t) + coreArithmeticDef_2268
      N q d t +
    2 * coreArithmeticDef_2502 N q d t * N)
def absDef_60 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * coreArithmeticDef_2502 N q d t
  | j + 2 => absDef_60 N q d t u (j + 1) + coreArithmeticDef_2502 N q d t +
      (d - 1) * (4 * (absDef_60 N q d t u (j + 1) + coreArithmeticDef_2502 N q d t) + 2 + absDef_366 N q d t u)
def absDef_54 (N q d t u j : ℕ) : ℕ := 4 * (absDef_60 N q d t u (j - 1) + coreArithmeticDef_2502 N q d t) + 2 + absDef_366 N q d t u
def absDef_64 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => coreArithmeticDef_2268 N q d t
  | j + 1 => absDef_54 N q d t u (j + 2)
def coreArithmeticDef_166 (N q _t : ℕ) : ℕ := q * N
def coreArithmeticDef_1408 (N q t : ℕ) : ℕ := 8 * N * prod_eq_lem_196 N q t * (t + 1)
def coreArithmeticDef_2932 (N q d t : ℕ) : ℕ :=
  4 * kappa11 N q d t * coreArithmeticDef_430 N q d t + 4 * kappa11 N q d t + coreArithmeticDef_1526 N q t * coreArithmeticDef_166 N q t * (8 * d * N + 8) +
      4 * N + 4
def polynomialRingsDef_92 (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + coreArithmeticDef_1244 N q t + prod_eq_lem_196 N q t + kappa11 N q d t + coreArithmeticDef_2268 N q d t + coreArithmeticDef_430 N q d t + coreArithmeticDef_1526 N q t +
    coreArithmeticDef_1994 N q d t + coreArithmeticDef_2502 N q d t + absDef_366 N q d t u + absDef_60 N q d t u (d + 1) + absDef_54 N q d t u (d + 1) +
    coreArithmeticDef_2932 N q d t + coreArithmeticDef_166 N q t + 10) ^ 8

def absSumDef_10 (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : MatrixLinearNs966 N q d → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * kappa11 N q d t + 1 / (2 * coreArithmeticDef_430 N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * kappa11 N q d t + c ρ i + 1 / (2 * coreArithmeticDef_430 N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * kappa11 N q d t - (kappa9 N q t * ∑ i, c ρ i + N * kappa8 N q) + 1 / (2 * coreArithmeticDef_430 N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * kappa11 N q d t : ℝ), (2 * kappa11 N q d t + 1 / (2 * coreArithmeticDef_430 N q d t)) * coreArithmeticDef_430 N q d t + 2 * kappa11
        N q d t,
      coreArithmeticDef_2932 N q d t, (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, coreArithmeticDef_2932 N q d t, coreArithmeticDef_2932 N q d t] :
              Fin 8 → ℝ) k
  | _ => coreArithmeticDef_2932 N q d t

def IsAbsLePred74 (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * kappa11 N q d t * coreArithmeticDef_430 N q d t + kappa11 N q d t + 1) * coreArithmeticDef_2268 N q d t
  | j + 1 => d * (coreArithmeticDef_2268 N q d t * ((2 * kappa11 N q d t + 1 / (2 * coreArithmeticDef_430 N q d t)) * coreArithmeticDef_430 N q d t + 2 * kappa11 N
      q d t) +
      coreArithmeticDef_2502 N q d t * N) + (1 + 1 / (4 * d)) * h' * absDef_60 N q d t u (j + 2)

theorem abs_le_lem_216 {N : ℕ} (q t : ℕ) (hN : 1 ≤ N) : coreArithmeticDef_2922 N q t ≤ coreArithmeticDef_1526 N q t :=
  (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans <| (mul_comm _ _).trans_le <|
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hN)

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs

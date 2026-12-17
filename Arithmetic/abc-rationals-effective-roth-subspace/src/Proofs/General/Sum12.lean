import Proofs.MvPolynomial.MvpolyMatrixFinset12
import Proofs.General.LogSum3

noncomputable section
namespace aux_sym_4781.AuxNs4098.AuxNs2724
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380

def auxDef_14030 (N t : ℕ) : ℕ := 64 * N * (t + 1)
def aux_sym_4757 (N q t : ℕ) : ℕ := auxDef_14030 N t ^ 2 * (2 * aux_sym_949 N q) - 1
def aux_sym_4307 (N q t : ℕ) : ℕ := 48 * N * (aux_sym_4757 N q t + 1) * (t + 1)
def aux_sym_8498 (N q d t : ℕ) : ℕ := (4 * aux_sym_4757 N q t + 4) * (aux_sym_4757 N q t + 1) * (aux_sym_4307 N q t + 1) + 8 * aux_sym_5748 N
    q d t + 5
def aux_sym_1682 (N q d t : ℕ) : ℕ := d * ((aux_sym_4757 N q t + 1) * N * (aux_sym_9521 N q t + aux_decl_901 N q) + 1)
def auxDef_9536 (N q d t : ℕ) : ℕ := N * (aux_sym_9521 N q t + aux_decl_901 N q) * aux_sym_8498 N q d t
def aux_sym_10916 (N q t : ℕ) : ℕ := (aux_sym_4307 N q t - aux_sym_4757 N q t) * aux_sym_9521 N q t
def auxDef_7243 (N q t : ℕ) : ℕ := aux_sym_9521 N q t * N * aux_sym_4307 N q t
def auxDef_12147 (N q d t : ℕ) : ℕ := auxDef_3779 (aux_sym_4757 N q t) (auxDef_9536 N q d t)
def auxDef_8862 (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * aux_sym_8498 N q d t * (2 * aux_sym_5748 N q d t * aux_sym_1682 N q d t + 2 * aux_sym_5748 N q d t) + aux_sym_8498
      N q d t +
    2 * auxDef_12147 N q d t * N)
def auxDef_985 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * auxDef_12147 N q d t
  | j + 2 => auxDef_985 N q d t u (j + 1) + auxDef_12147 N q d t +
      (d - 1) * (4 * (auxDef_985 N q d t u (j + 1) + auxDef_12147 N q d t) + 2 + auxDef_8862 N q d t u)
def auxDef_873 (N q d t u j : ℕ) : ℕ := 4 * (auxDef_985 N q d t u (j - 1) + auxDef_12147 N q d t) + 2 + auxDef_8862 N q d t u
def auxDef_1114 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => aux_sym_8498 N q d t
  | j + 1 => auxDef_873 N q d t u (j + 2)
def auxDef_528 (N q _t : ℕ) : ℕ := q * N
def auxDef_6751 (N q t : ℕ) : ℕ := 8 * N * aux_sym_4307 N q t * (t + 1)
def aux_sym_10959 (N q d t : ℕ) : ℕ :=
  4 * aux_sym_5748 N q d t * aux_sym_1682 N q d t + 4 * aux_sym_5748 N q d t + auxDef_7243 N q t * auxDef_528 N q t * (8 * d * N + 8) +
      4 * N + 4
def aux_sym_825 (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + aux_sym_4757 N q t + aux_sym_4307 N q t + aux_sym_5748 N q d t + aux_sym_8498 N q d t + aux_sym_1682 N q d t + auxDef_7243 N q t +
    auxDef_9536 N q d t + auxDef_12147 N q d t + auxDef_8862 N q d t u + auxDef_985 N q d t u (d + 1) + auxDef_873 N q d t u (d + 1) +
    aux_sym_10959 N q d t + auxDef_528 N q t + 10) ^ 8

def sumDef_113 (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : AuxNs2444 N q d → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * aux_sym_5748 N q d t + 1 / (2 * aux_sym_1682 N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * aux_sym_5748 N q d t + c ρ i + 1 / (2 * aux_sym_1682 N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * aux_sym_5748 N q d t - (aux_sym_9521 N q t * ∑ i, c ρ i + N * aux_decl_901 N q) + 1 / (2 * aux_sym_1682 N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * aux_sym_5748 N q d t : ℝ), (2 * aux_sym_5748 N q d t + 1 / (2 * aux_sym_1682 N q d t)) * aux_sym_1682 N q d t + 2 * aux_sym_5748
        N q d t,
      aux_sym_10959 N q d t, (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, aux_sym_10959 N q d t, aux_sym_10959 N q d t] :
              Fin 8 → ℝ) k
  | _ => aux_sym_10959 N q d t

def aux_sym_4089 (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * aux_sym_5748 N q d t * aux_sym_1682 N q d t + aux_sym_5748 N q d t + 1) * aux_sym_8498 N q d t
  | j + 1 => d * (aux_sym_8498 N q d t * ((2 * aux_sym_5748 N q d t + 1 / (2 * aux_sym_1682 N q d t)) * aux_sym_1682 N q d t + 2 * aux_sym_5748 N
      q d t) +
      auxDef_12147 N q d t * N) + (1 + 1 / (4 * d)) * h' * auxDef_985 N q d t u (j + 2)

theorem aux_le_lem_832 {N : ℕ} (q t : ℕ) (hN : 1 ≤ N) : aux_sym_10916 N q t ≤ auxDef_7243 N q t :=
  (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans <| (mul_comm _ _).trans_le <|
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hN)

end aux_sym_4781.AuxNs4098.AuxNs2724

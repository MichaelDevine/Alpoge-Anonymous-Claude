module
public import Proofs.MvPolynomial.MvpolyMatrixDet151
public import Proofs.WittVector.WittMvpolyMatrix46

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380

def aux_decl_895 (N t : ℕ) : ℕ := 24 * N * (N + 1) * (t + 1)
def aux_decl_916 (N t : ℕ) : ℕ := aux_decl_895 N t ^ 2
def aux_sym_949 (N q : ℕ) : ℕ := Nat.log 2 (8 * (q + 1) * N) + 1
def aux_decl_749 (N q : ℕ) : ℕ := N + (aux_sym_949 N q + 1) * N + aux_sym_949 N q
def aux_decl_901 (N q : ℕ) : ℕ := aux_sym_949 N q + 2 * aux_decl_749 N q + 4
def aux_sym_9521 (N q t : ℕ) : ℕ := 16 * N * aux_decl_901 N q * (t + 1)
def aux_sym_10064 (N q t : ℕ) : ℕ := 4 ^ ((aux_sym_9521 N q t + 3 + aux_sym_949 N q + 1) / 2) - 1
def aux_sym_5748 (N q d t : ℕ) : ℕ := 2 * d * N ^ 2 * (aux_sym_9521 N q t + aux_decl_901 N q) + 1
def aux_decl_672 (N q d t : ℕ) : ℕ := (4 * aux_sym_10064 N q t + 1) * (aux_sym_10064 N q t + 1) * (aux_decl_916 N t + 1) + 8 * aux_sym_5748 N q d t + 5
def aux_sym_9509 (N q d t : ℕ) : ℕ := d * ((aux_sym_10064 N q t + 1) * N * (aux_sym_9521 N q t + aux_decl_901 N q) + 1)
def aux_decl_663 (N q d t : ℕ) : ℕ := N * (aux_sym_9521 N q t + aux_decl_901 N q) * aux_decl_672 N q d t
def sumDef_151 (N q t : ℕ) (g : auxDef_1885 N q (aux_decl_916 N t)) : ℕ :=
  aux_sym_9521 N q t * ((∑ i, (g.2 i : ℕ)) - 1) - aux_decl_901 N q
def aux_decl_847 (N q t : ℕ) : ℕ := aux_sym_9521 N q t * N * aux_decl_916 N t
def aux_decl_701 (N q d t : ℕ) : ℕ := aux_decl_681 (aux_sym_10064 N q t) (aux_decl_663 N q d t)
def aux_decl_753 (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * aux_decl_672 N q d t * (2 * aux_sym_5748 N q d t * aux_sym_9509 N q d t + 2 * aux_sym_5748 N q d t) + aux_decl_672 N q d t +
    2 * aux_decl_701 N q d t * N)
def aux_decl_731 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * aux_decl_701 N q d t
  | j + 2 => aux_decl_731 N q d t u (j + 1) + aux_decl_701 N q d t +
      (d - 1) * (4 * (aux_decl_731 N q d t u (j + 1) + aux_decl_701 N q d t) + 2 + aux_decl_753 N q d t u)
def aux_decl_1010 (N q d t u j : ℕ) : ℕ := 4 * (aux_decl_731 N q d t u (j - 1) + aux_decl_701 N q d t) + 2 + aux_decl_753 N q d t u
def auxDef_11008 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => aux_decl_672 N q d t
  | j + 1 => aux_decl_1010 N q d t u (j + 2)
def aux_decl_917 (N q t : ℕ) : ℕ := q * (aux_decl_916 N t + 1) ^ N
def aux_sym_10538 (N q d t : ℕ) : ℕ :=
  4 * aux_sym_5748 N q d t * aux_sym_9509 N q d t + 4 * aux_sym_5748 N q d t + aux_decl_847 N q t * aux_decl_917 N q t * (8 * d * N + 8) + 4 * N + 4
def aux_decl_965 (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + aux_sym_10064 N q t + aux_decl_916 N t + aux_sym_5748 N q d t + aux_decl_672 N q d t + aux_sym_9509 N q d t + aux_decl_847 N q t +
    aux_decl_663 N q d t + aux_decl_701 N q d t + aux_decl_753 N q d t u + aux_decl_731 N q d t u (d + 1) + aux_decl_1010 N q d t u (d + 1) +
    aux_sym_10538 N q d t + aux_decl_917 N q t + 10) ^ 8

def sumDef_52 (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : AuxNs4022 N q d (aux_decl_916 N t) → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * aux_sym_5748 N q d t + 1 / (2 * aux_sym_9509 N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * aux_sym_5748 N q d t + c ρ i + 1 / (2 * aux_sym_9509 N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * aux_sym_5748 N q d t - (aux_sym_9521 N q t * ∑ i, c ρ i + N * aux_decl_901 N q) + 1 / (2 * aux_sym_9509 N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * aux_sym_5748 N q d t : ℝ), (2 * aux_sym_5748 N q d t + 1 / (2 * aux_sym_9509 N q d t)) * aux_sym_9509 N q d t + 2 * aux_sym_5748 N q d t,
      aux_sym_10538 N q d t, (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, aux_sym_10538 N q d t, aux_sym_10538 N q d t] : Fin 8 → ℝ) k
  | _ => aux_sym_10538 N q d t

def aux_sym_3734 (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * aux_sym_5748 N q d t * aux_sym_9509 N q d t + aux_sym_5748 N q d t + 1) * aux_decl_672 N q d t
  | j + 1 => d * (aux_decl_672 N q d t * ((2 * aux_sym_5748 N q d t + 1 / (2 * aux_sym_9509 N q d t)) * aux_sym_9509 N q d t + 2 * aux_sym_5748 N q d t) +
      aux_decl_701 N q d t * N) + (1 + 1 / (4 * d)) * h' * aux_decl_731 N q d t u (j + 2)

end aux_sym_5167.AuxNs191.AuxNs380

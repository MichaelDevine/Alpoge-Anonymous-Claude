module
public import Proofs.MvPolynomial.MvpolyMatrixDet150

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380

def auxDef_4183 (N t : ℕ) : ℕ := 8 * N * (t + 1) + 1
def logDef_24 (N q : ℕ) : ℕ := 2 * (Nat.log 2 (q * N) + 4)
def aux_sym_9827 (N q t : ℕ) : ℕ := auxDef_4183 N t ^ 2 * logDef_24 N q - 1
def aux_sym_9436 (N q t : ℕ) : ℕ := auxDef_4183 N t ^ 2 * logDef_24 N q - auxDef_4183 N t * logDef_24 N q - 1
def auxDef_9169 (N q t : ℕ) : ℕ := 3 * auxDef_4183 N t * logDef_24 N q + 1
def auxDef_192 (N q d t : ℕ) : ℕ := 2 * d * N ^ 2 * (aux_sym_9436 N q t + auxDef_9169 N q t) + 1
def aux_sym_826 (N q d t : ℕ) : ℕ := 4 * aux_sym_9827 N q t + 8 * auxDef_192 N q d t + 5
def aux_sym_2954 (N q d t : ℕ) : ℕ := d * (N * (aux_sym_9436 N q t + auxDef_9169 N q t) ^ 2 + 1)
def auxDef_418 (N q d t : ℕ) : ℕ := N * (aux_sym_9436 N q t + auxDef_9169 N q t) * aux_sym_826 N q d t
def aux_sym_6686 (N q t : ℕ) : ℕ := 16 * N * aux_sym_9827 N q t * (t + 1)
def aux_sym_8122 (N q t : ℕ) : ℕ := (aux_sym_6686 N q t - aux_sym_9827 N q t) * aux_sym_9436 N q t
def auxDef_842 (N q d t : ℕ) : ℕ := (2 * auxDef_418 N q d t) ^ 4 ^ aux_sym_9827 N q t + (aux_sym_9827 N q t + 1) * auxDef_418 N q d t
def auxDef_7277 (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * aux_sym_826 N q d t * (2 * auxDef_192 N q d t * aux_sym_2954 N q d t + 2 * auxDef_192 N q d t) + aux_sym_826 N q d t +
    2 * auxDef_842 N q d t * N)
def auxDef_10616 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * auxDef_842 N q d t
  | j + 2 => auxDef_10616 N q d t u (j + 1) + auxDef_842 N q d t +
      (d - 1) * (4 * (auxDef_10616 N q d t u (j + 1) + auxDef_842 N q d t) + 2 + auxDef_7277 N q d t u)
def auxDef_13917 (N q d t u j : ℕ) : ℕ := 4 * (auxDef_10616 N q d t u (j - 1) + auxDef_842 N q d t) + 2 + auxDef_7277 N q d t u
def auxDef_10505 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => aux_sym_826 N q d t
  | j + 1 => auxDef_13917 N q d t u (j + 2)
def auxDef_12441 (N q d t : ℕ) : ℕ :=
  4 * auxDef_192 N q d t * aux_sym_2954 N q d t + aux_sym_8122 N q t * q * N + 4 * auxDef_192 N q d t + 4 * N + 4
def aux_sym_1369 (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + aux_sym_9827 N q t + aux_sym_6686 N q t + auxDef_192 N q d t + aux_sym_826 N q d t + aux_sym_2954 N q d t + aux_sym_8122 N q t + auxDef_418 N q d t +
    auxDef_842 N q d t + auxDef_7277 N q d t u + auxDef_10616 N q d t u (d + 1) + auxDef_13917 N q d t u (d + 1) + auxDef_12441 N q d t + 10) ^ 8

def sumDef_63 (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : AuxNs2444 N q d → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * auxDef_192 N q d t + 1 / (2 * aux_sym_2954 N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * auxDef_192 N q d t + c ρ i + 1 / (2 * aux_sym_2954 N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * auxDef_192 N q d t - (aux_sym_9436 N q t * ∑ i, c ρ i + N * auxDef_9169 N q t) + 1 / (2 * aux_sym_2954 N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * auxDef_192 N q d t : ℝ), (2 * auxDef_192 N q d t + 1 / (2 * aux_sym_2954 N q d t)) * aux_sym_2954 N q d t + 2 * auxDef_192 N q d t, auxDef_12441 N q d t,
      (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, auxDef_12441 N q d t, auxDef_12441 N q d t] : Fin 8 → ℝ) k
  | _ => auxDef_12441 N q d t

def aux_sym_6627 (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * auxDef_192 N q d t * aux_sym_2954 N q d t + auxDef_192 N q d t + 1) * aux_sym_826 N q d t
  | j + 1 => d * (aux_sym_826 N q d t * ((2 * auxDef_192 N q d t + 1 / (2 * aux_sym_2954 N q d t)) * aux_sym_2954 N q d t + 2 * auxDef_192 N q d t) +
      auxDef_842 N q d t * N) + (1 + 1 / (4 * d)) * h' * auxDef_10616 N q d t u (j + 2)

end aux_sym_5167.AuxNs191.AuxNs380

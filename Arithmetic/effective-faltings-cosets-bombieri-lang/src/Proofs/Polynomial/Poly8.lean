module
public import Proofs.Polynomial.PolyPrimeLog4

@[expose] public section

namespace aux_sym_5167.AuxNs6011.AuxNs3439
open Polynomial

def aux_sym_8815 (r H : ℕ) : ℕ := (2 * r).factorial * (r * H + 1) ^ (2 * r)

def auxDef_6022 (r H k : ℕ) : ℕ := (aux_sym_8815 r H * H) ^ k

def auxDef_12130 (r M : ℕ) : ℕ := (r + 1) ^ ((r + 1) ^ M)

def auxDef_394 (r H N : ℕ) : ℕ := auxDef_12130 2 (4 * r * N) * ((r + 1) * (H + 1))

def auxDef_12077 (r H k N Cb : ℕ) : ℕ :=
  r + auxDef_394 r H N * (Cb + 5 * (auxDef_6022 r H 2 * auxDef_12130 r 100)) +
    5 * (auxDef_6022 r H k * auxDef_12130 r 100)

end aux_sym_5167.AuxNs6011.AuxNs3439

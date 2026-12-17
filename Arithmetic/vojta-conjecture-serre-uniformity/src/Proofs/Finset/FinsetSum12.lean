module
public import Proofs.General.AuxLemmas601
public import Proofs.Galois.GaloisNumberFieldMvpoly3

@[expose] public section

namespace aux_sym_5167.aux_sym_10678.AuxNs3439

def auxDef_9015 (d : ℕ) : ℕ := 6 * d * d.factorial ^ 2

def auxDef_5015 (d : ℕ) : ℕ := (auxDef_9015 d + 1) ^ d

def auxDef_3667 (d : ℕ) : ℕ := 2 * (d + 2 * auxDef_9015 d + 2 * d + d * d + 1 + 3 * auxDef_5015 d)

def aux_sym_7746 (b : ℕ) : ℕ :=
  (b + 2) ^ (b + 2) * (2 + 2 * auxDef_3667 b + auxDef_5015 b) + auxDef_3667 b + auxDef_5015 b + 2 * b

def aux_sym_8097 : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ aux_sym_8097 k

def auxDef_2302 (b : ℕ) : ℕ := aux_sym_8097 (b + 16)

def aux_decl_972 (aux_sym_10288 : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b + 1), (aux_sym_10288 (aux_sym_7746 i) + auxDef_2302 i + 100 * (i + 1) ^ 5)

def auxDef_4844 (G : ℕ → ℕ) (aux_sym_7575 : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => G b
  | s + 1, b => aux_sym_7575 (G b) (2 * auxDef_4844 G aux_sym_7575 s (G^[4] b)) + 4 * auxDef_4844 G aux_sym_7575 s (G^[4] b) + 2 * G (G b)

def auxDef_2885 (G : ℕ → ℕ) (aux_sym_7575 : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := auxDef_4844 G aux_sym_7575 d (d + 2 * n + 5)

def auxDef_2738 (aux_sym_10288 : ℕ → ℕ) (aux_sym_7575 : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  auxDef_2885 (aux_decl_972 aux_sym_10288) (fun b m => 2 * aux_sym_5167.aux_sym_10678.AuxNs239.auxDef_7485 aux_sym_7746 aux_sym_7575 b m) d n

open aux_sym_5167.aux_sym_10678.AuxNs6472 in
def auxDef_9867 : Prop :=
  ∀ (d : ℕ) (G : ℕ → ℕ) (aux_sym_7575 : ℕ → ℕ → ℕ), Monotone G → (∀ b, 100 * (b + 1) ^ 5 ≤ G b) →
    AuxNs3049 G → numberFieldFinrankLogDef_69 G → numberFieldFinrankLogDef_93 G → galoisNumberFieldMatrixDef G → numberFieldSumDef_15 d G aux_sym_7575 → AuxNs4039 → numberFieldAlgHomDef_10 →
    ∀ n : ℕ, aux_sym_4157.SharpInequalityAtInternal d (1 / (n + 1)) (auxDef_2885 G aux_sym_7575 d n)

def AuxNs4698 (G₀ : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G : ℕ → ℕ, Monotone G → (∀ b, G₀ b ≤ G b) → P G

end aux_sym_5167.aux_sym_10678.AuxNs3439

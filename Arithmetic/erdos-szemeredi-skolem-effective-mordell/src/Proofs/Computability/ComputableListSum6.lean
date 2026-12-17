module
public import Mathlib

@[expose] public section

namespace aux_sym_5167.AuxNs191.AuxNs380

def recStep_2 (N : ℕ) (c : Fin N → ℤ) (s : Fin N → ℤ) : Fin N → ℤ :=
  fun j => if h : j.val + 1 < N then s ⟨j.val + 1, h⟩ else ∑ i : Fin N, c i * s (Fin.rev i)

def recSeq_2 (N : ℕ) (c u0 : Fin N → ℤ) (k : ℕ) : ℤ :=
  if h : 0 < N then (recStep_2 N c)^[k] u0 ⟨0, h⟩ else 0

def SkolemBoundInternal (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    (∃ k, recSeq_2 N c u0 k = 0) → ∃ k ≤ B N M, recSeq_2 N c u0 k = 0

def computableDef_4 : Prop := ∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ SkolemBoundInternal B

def recSeqList_2 (c u0 : List ℤ) (k : ℕ) : ℤ :=
  recSeq_2 c.length (fun i => c.get i) (fun i => u0.getD i 0) k

def SkolemDecidableInternal : Prop := ComputablePred fun p : List ℤ × List ℤ => ∃ k, recSeqList_2 p.1 p.2 k = 0

def SkolemZeroSetInternal : Prop :=
  ∃ Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ), Computable Z ∧ ∀ (p : List ℤ × List ℤ) (k : ℕ),
    recSeqList_2 p.1 p.2 k = 0 ↔ k ∈ (Z p).1 ∨ ∃ aux_sym_1168 ∈ (Z p).2, aux_sym_1168.1 ≤ k ∧ k % aux_sym_1168.2 = aux_sym_1168.1 % aux_sym_1168.2

end aux_sym_5167.AuxNs191.AuxNs380

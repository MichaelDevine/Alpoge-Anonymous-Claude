module
public import Proofs.Finset.ExpLogNnreal12

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

namespace aux_sym_9833

variable {g : aux_sym_6503} {Lp : ℕ}

theorem AuxStruct14.aux_le_lem_416 (t : AuxStruct14 g Lp) {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ t.n) :
    ∃ l : ℕ, (∀ i, l ≤ i → i < l + Lp → (t.trunc r).f i = (t.trunc (r - 1)).f i + 1) ∧
      ∀ i, (i < l ∨ l + Lp ≤ i) → (t.trunc r).f i = (t.trunc (r - 1)).f i := by
  classical
  have hex : ∃ i, t.aux_sym_8806 i < r := ⟨g.K, by rw [t.zero g.K le_rfl]; omega⟩
  have hlt : ∀ i, i < Nat.find hex → r ≤ t.aux_sym_8806 i := fun i hi => not_lt.mp (Nat.find_min hex hi)
  have aux_sym_1561 : ∀ i, Nat.find hex ≤ i → t.aux_sym_8806 i < r := fun i hi =>
    lt_of_le_of_lt (t.anti hi) (Nat.find_spec hex)
  have hn : t.n = t.aux_sym_8806 0 := rfl
  have hLp : Lp ≤ Nat.find hex := by
    by_contra h
    push_neg at h
    have h1 := aux_sym_1561 (Nat.find hex) le_rfl
    have h2 := t.flat (Nat.find hex) h
    omega
  refine ⟨Nat.find hex - Lp, fun i h1 h2 => ?_, fun i h => ?_⟩
  · have a1 := hlt i (by omega)
    have a2 := aux_sym_1561 (i + Lp) (by omega)
    simp only [AuxStruct14.trunc, Nat.min_def]
    split_ifs <;> omega
  · rcases h with h | h
    · have a1 := hlt i (by omega)
      have a2 := hlt (i + Lp) (by omega)
      simp only [AuxStruct14.trunc, Nat.min_def]
      split_ifs <;> omega
    · have a1 := aux_sym_1561 i (by omega)
      have a2 : t.aux_sym_8806 (i + Lp) ≤ t.aux_sym_8806 i := t.anti (by omega)
      simp only [AuxStruct14.trunc, Nat.min_def]
      split_ifs <;> omega

theorem AuxStruct14.aux_le_lem_4793 (t : AuxStruct14 g Lp) (r i : ℕ) : (t.trunc r).f i ≤ r := by
  simp only [AuxStruct14.trunc]
  omega

theorem AuxStruct14.aux_eq_zero_lem_270 (t : AuxStruct14 g Lp) (i : ℕ) : (t.trunc 0).f i = 0 := by
  simp only [AuxStruct14.trunc]
  omega

end aux_sym_9833

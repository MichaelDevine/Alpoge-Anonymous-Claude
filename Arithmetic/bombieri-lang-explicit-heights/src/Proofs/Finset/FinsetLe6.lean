import Proofs.NumberField.NumberFieldMvpolyFinset15

namespace aux_sym_5167.AuxNs409.AuxNs279
open aux_sym_5167.AuxNs409

private theorem aux_le_lem_3391 (e : ℕ → ℕ) (n : ℕ) : n ≤ aux_sym_6938 e n := by
  unfold aux_sym_6938
  omega

private theorem aux_le_lem_8266 (e : ℕ → ℕ) (U j : ℕ) : auxDef_12808 e U j ≤ auxDef_12808 e U (j + 1) := by
  unfold auxDef_12808
  rw [Function.iterate_succ_apply']
  exact aux_le_lem_3391 e _

private theorem aux_mono_lem_99 (e : ℕ → ℕ) (U : ℕ) : Monotone (auxDef_12808 e U) :=
  monotone_nat_of_le_succ (aux_le_lem_8266 e U)

private theorem aux_le_lem_5542 (e : ℕ → ℕ) (U j : ℕ) : U ≤ auxDef_12808 e U j := by
  have h := aux_mono_lem_99 e U (Nat.zero_le j)
  simpa [auxDef_12808] using h

private theorem aux_le_lem_8902 {a b : ℕ} (h : a ≤ b) : auxDef_10462 a ≤ auxDef_10462 b := by
  unfold auxDef_10462
  calc (a + 2) ^ (2 * (a + 2) ^ 2) ≤ (b + 2) ^ (2 * (a + 2) ^ 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (2 * (b + 2) ^ 2) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))

private theorem aux_le_lem_82 (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d j : ℕ) (hj : j ≤ auxDef_4517 n) :
    B (auxDef_12808 e (auxDef_4517 n) j) d ≤ lift e B n d := by
  unfold lift finsetDef_171
  exact Finset.le_sup (f := fun j => B (auxDef_12808 e (auxDef_4517 n) j) d) (Finset.mem_range.2 (by omega))

private theorem aux_le_lem_1252 (n : ℕ) : n + 3 ≤ auxDef_4517 n := by
  unfold auxDef_4517
  omega

theorem aux_lem_3891 : AuxNs4279 :=
  ⟨aux_le_lem_5542, fun e U _ _ h => aux_mono_lem_99 e U h, fun _ _ h => aux_le_lem_8902 h, aux_le_lem_82,
    aux_le_lem_1252⟩

end aux_sym_5167.AuxNs409.AuxNs279

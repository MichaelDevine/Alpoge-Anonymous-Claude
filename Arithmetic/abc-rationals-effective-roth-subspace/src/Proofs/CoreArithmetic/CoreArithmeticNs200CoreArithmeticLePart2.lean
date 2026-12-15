import Proofs.MatrixLinear.CoreArithmeticNs200PrimeStruct82

section

namespace ExplicitBounds.CoreArithmeticNs200

private theorem core_arithmetic_le_lem_6090 {l M M' : ℕ} (hM : M ≤ M') :
    Arithmetic2.ConstantTuple.absDef_420 l M ≤ Arithmetic2.ConstantTuple.absDef_420 l M' := by
  induction l generalizing M M' with
  | zero => exact le_rfl
  | succ l ih => exact add_le_add (by omega) (ih (by gcongr))

private theorem mono_le_lem_94 (M : ℕ) : Monotone fun l => Arithmetic2.ConstantTuple.absDef_420 l M :=
  monotone_nat_of_le_succ fun l =>
    (core_arithmetic_le_lem_6090 (by nlinarith)).trans (Nat.le_add_left _ (2 * M))

theorem core_arithmetic_le_lem_5532 {l l' M M' : ℕ} (hl : l ≤ l') (hM : M ≤ M') :
    Arithmetic2.ConstantTuple.absDef_420 l M ≤ Arithmetic2.ConstantTuple.absDef_420 l' M' :=
  (core_arithmetic_le_lem_6090 hM).trans (mono_le_lem_94 M' hl)

theorem abs_ne_zero_lem_184 (l M : ℕ) : Arithmetic2.ConstantTuple.absDef_420 l M ≤ (8 * M + 8) ^ (3 ^ l) := by
  induction l generalizing M with
  | zero => exact Nat.zero_le _
  | succ l ih =>
    have hk : 3 ^ l ≠ 0 := by positivity
    calc Arithmetic2.ConstantTuple.absDef_420 (l + 1) M = 2 * M + Arithmetic2.ConstantTuple.absDef_420 l (8 * (2 * M + 1) ^ 2) := rfl
      _ ≤ (2 * M) ^ 3 ^ l + (8 * (8 * (2 * M + 1) ^ 2) + 8) ^ 3 ^ l :=
        add_le_add (Nat.le_self_pow hk _) (ih _)
      _ ≤ (2 * M + (8 * (8 * (2 * M + 1) ^ 2) + 8)) ^ 3 ^ l :=
        pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) hk
      _ ≤ ((8 * M + 8) ^ 3) ^ 3 ^ l := by gcongr; nlinarith
      _ = (8 * M + 8) ^ 3 ^ (l + 1) := by rw [pow_succ' 3 l, pow_mul]

end ExplicitBounds.CoreArithmeticNs200

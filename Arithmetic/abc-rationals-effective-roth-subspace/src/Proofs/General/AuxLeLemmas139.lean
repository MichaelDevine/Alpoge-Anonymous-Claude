import Proofs.MvPolynomial.MvpolySubmoduleAlgHom14

section

namespace aux_sym_4781.aux_sym_319

private theorem aux_le_lem_9594 {l M M' : ℕ} (hM : M ≤ M') :
    aux_sym_5167.aux_sym_10514.auxDef_10321 l M ≤ aux_sym_5167.aux_sym_10514.auxDef_10321 l M' := by
  induction l generalizing M M' with
  | zero => exact le_rfl
  | succ l ih => exact add_le_add (by omega) (ih (by gcongr))

private theorem aux_mono_lem_117 (M : ℕ) : Monotone fun l => aux_sym_5167.aux_sym_10514.auxDef_10321 l M :=
  monotone_nat_of_le_succ fun l =>
    (aux_le_lem_9594 (by nlinarith)).trans (Nat.le_add_left _ (2 * M))

theorem aux_le_lem_8674 {l l' M M' : ℕ} (hl : l ≤ l') (hM : M ≤ M') :
    aux_sym_5167.aux_sym_10514.auxDef_10321 l M ≤ aux_sym_5167.aux_sym_10514.auxDef_10321 l' M' :=
  (aux_le_lem_9594 hM).trans (aux_mono_lem_117 M' hl)

theorem aux_le_lem_5905 (l M : ℕ) : aux_sym_5167.aux_sym_10514.auxDef_10321 l M ≤ (8 * M + 8) ^ (3 ^ l) := by
  induction l generalizing M with
  | zero => exact Nat.zero_le _
  | succ l ih =>
    have hk : 3 ^ l ≠ 0 := by positivity
    calc aux_sym_5167.aux_sym_10514.auxDef_10321 (l + 1) M = 2 * M + aux_sym_5167.aux_sym_10514.auxDef_10321 l (8 * (2 * M + 1) ^ 2) := rfl
      _ ≤ (2 * M) ^ 3 ^ l + (8 * (8 * (2 * M + 1) ^ 2) + 8) ^ 3 ^ l :=
        add_le_add (Nat.le_self_pow hk _) (ih _)
      _ ≤ (2 * M + (8 * (8 * (2 * M + 1) ^ 2) + 8)) ^ 3 ^ l :=
        pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) hk
      _ ≤ ((8 * M + 8) ^ 3) ^ 3 ^ l := by gcongr; nlinarith
      _ = (8 * M + 8) ^ 3 ^ (l + 1) := by rw [pow_succ' 3 l, pow_mul]

end aux_sym_4781.aux_sym_319

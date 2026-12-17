import Proofs.General.AuxLemmas1320
import Proofs.General.ExpLe6
import Proofs.General.Card28

namespace aux_sym_4781
open aux_sym_5167 aux_sym_5167.E

def auxDef_9532 (k : ℕ) : ℕ := 2 ^ (k + 2) ^ 80

theorem aux_le_lem_10518 {s n k : ℕ} (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) :
    AuxNs6095.auxDef_10945 AuxNs6095.auxDef_3990 k s n k ≤ auxDef_9532 k := by
  have aux_sym_8728 : k + 2 ≤ (k + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
  have prod : k + 2 ≤ (k + 2) * n := Nat.le_mul_of_pos_right _ hn
  refine (AuxNs6095.aux_le_lem_9840 (P := k + 2) (by omega) (by omega) (by omega) hn
    (le_trans (by omega) Nat.lt_two_pow_self.le) (le_trans (by omega) Nat.lt_two_pow_self.le)).trans
    (Nat.pow_le_pow_right two_pos ?_)
  have h₁ : n ≤ k + 2 := by omega
  have h₂ : 2 ^ 85 ≤ (k + 2) ^ 70 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (show 3 ≤ k + 2 by omega) 70)
  generalize k + 2 = x at h₁ h₂
  exact (Nat.mul_le_mul h₂ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ 2))
      h₁)).trans_eq (by ring)

theorem aux_lem_18504 : cardDef_25 auxDef_9532 :=
  fun ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs =>
  (AuxNs6095.aux_lem_26819 ι κ φ n s k k hι hκ hφ (hn.trans_le hnk) le_rfl hn hnk hs).mono
    (aux_le_lem_10518 hn hnk hs) (aux_le_lem_10518 hn hnk hs)

theorem aux_lem_9545 : aux_sym_10678.Core.cardDef_28 := fun ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs =>
  ⟨_, _, aux_lem_18504 ι κ φ n s k hι hκ hφ hn hnk hs⟩

theorem aux_mono_lem_138 : Monotone auxDef_9532 := fun _ _ h =>
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _)

theorem computable_lem_538 : Primrec auxDef_9532 :=
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  pow.comp (.const 2) (pow.comp (Primrec.nat_add.comp .id (.const 2)) (.const 80))

theorem aux_lem_29801 {h y k : ℕ} (hy : 20 ≤ y) (hk : AuxNs6786.AuxNs1162 h y 0 k) :
    AuxNs6786.AuxNs1162 (h + 1) y 130 (auxDef_9532 k) :=
  ((hk.add (AuxNs6786.aux_lem_2205 hy 2)).pow 80).exp.mono (by decide)

theorem aux_lem_8240 {h y k : ℕ} (hy : 20 ≤ y) (hk : AuxNs6786.AuxNs1162 h y 0 k) :
    AuxNs6786.AuxNs1162 (h + 6) y 130 (auxDef_9532 k) :=
  (aux_lem_29801 hy hk).up.up.up.up.up

end aux_sym_4781

import Proofs.CoreArithmetic.Arithmetic2Prime
import Proofs.CoreArithmetic.EAbsLe2044
import Proofs.CoreArithmetic.CoreCardExistsPred32

namespace Arithmetic2.CoreArithmeticNs200
open E

def artinGaloisDef_10 (k : ℕ) : ℕ := 2 ^ (k + 2) ^ 80

theorem core_arithmetic_le_lem_2634 {s n k : ℕ} (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) :
    EffectiveAbcEngine.coreArithmeticDef_2280 EffectiveAbcEngine.coreArithmeticDef_850 k s n k ≤ artinGaloisDef_10 k := by
  have convexMeasureDef_696 : k + 2 ≤ (k + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
  have prod : k + 2 ≤ (k + 2) * n := Nat.le_mul_of_pos_right _ hn
  refine (EffectiveAbcEngine.core_arithmetic_le_lem_6270 (P := k + 2) (by omega) (by omega) (by omega) hn
    (le_trans (by omega) Nat.lt_two_pow_self.le) (le_trans (by omega) Nat.lt_two_pow_self.le)).trans
    (Nat.pow_le_pow_right two_pos ?_)
  have h₁ : n ≤ k + 2 := by omega
  have h₂ : 2 ^ 85 ≤ (k + 2) ^ 70 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 3 ≤ k + 2 by omega) 70)
  generalize k + 2 = x at h₁ h₂
  exact (Nat.mul_le_mul h₂ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ 2)) h₁)).trans_eq (by ring)

theorem core_arithmetic_eq_lem_12952 : IsCardLePred14 artinGaloisDef_10 := fun ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs =>
  (EffectiveAbcEngine.core_arithmetic_eq_lem_20718 ι κ φ n s k k hι hκ hφ (hn.trans_le hnk) le_rfl hn hnk hs).mono
    (core_arithmetic_le_lem_2634 hn hnk hs) (core_arithmetic_le_lem_2634 hn hnk hs)

theorem mono_eq_lem_92 : WittSubspaceWeightNs10.Core.IsCardExistsPred32 := fun ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs =>
  ⟨_, _, core_arithmetic_eq_lem_12952 ι κ φ n s k hι hκ hφ hn hnk hs⟩

theorem core_arithmetic_le_lem_3676 : Monotone artinGaloisDef_10 := fun _ _ h =>
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _)

theorem core_arithmetic_eq_lem_7730 : Primrec artinGaloisDef_10 :=
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  pow.comp (.const 2) (pow.comp (Primrec.nat_add.comp .id (.const 2)) (.const 80))

theorem core_arithmetic_prop_lem_2190 {h y k : ℕ} (hy : 20 ≤ y) (hk : CoreArithmeticNs3956.Below h y 0 k) :
    CoreArithmeticNs3956.Below (h + 1) y 130 (artinGaloisDef_10 k) :=
  ((hk.add (CoreArithmeticNs3956.core_arithmetic_eq_lem_1576 hy 2)).pow 80).exp.mono (by decide)

end Arithmetic2.CoreArithmeticNs200

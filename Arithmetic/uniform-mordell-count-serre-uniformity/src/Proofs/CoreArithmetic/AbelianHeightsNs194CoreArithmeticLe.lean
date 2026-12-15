import Proofs.AbelianHeights.AbelianHeightsNs194AbelianHeightsEqPart3

namespace Arithmetic2.CoreArithmeticNs202.AbelianHeightsNs194

open Corollaries

def IsCoreArithmeticLePred308 (d D : ℕ) : ℕ := 2 ^ 2 ^ (252500 * 2 ^ d + 8) * (2 + Nat.log 2 D) ^ 120

theorem core_arithmetic_le_lem_356 {T K c d A L : ℕ} (hT : T ≤ A) (hK : K ≤ A) (hc : c ≤ A) (hd : 120 * d + 1 ≤ A)
    (hA : 202 ≤ A) (hL : 1 ≤ L) :
    T + 120 * d + 1 + K + c * (2 * (d + 100 * A * L)) ^ 120 ≤ A ^ 256 * L ^ 120 := by
  have h_le_hyp_11758 : A ≤ A * L := Nat.le_mul_of_pos_right _ hL
  have h1 : 2 * (d + 100 * A * L) ≤ A ^ 2 * L := by
    have : 202 * (A * L) ≤ A * (A * L) := Nat.mul_le_mul_right _ hA
    calc 2 * (d + 100 * A * L) = 2 * d + 200 * (A * L) := by ring
      _ ≤ A * (A * L) := by omega
      _ = A ^ 2 * L := by ring
  have h2 : c * (2 * (d + 100 * A * L)) ^ 120 ≤ A ^ 241 * L ^ 120 :=
    calc _ ≤ A * (A ^ 2 * L) ^ 120 := Nat.mul_le_mul hc (Nat.pow_le_pow_left h1 _)
      _ = A ^ 241 * L ^ 120 := by ring
  have h3 : A ≤ A ^ 241 * L ^ 120 :=
    (Nat.le_self_pow (by norm_num) A).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hL))
  have h4 : 4 * (A ^ 241 * L ^ 120) ≤ A ^ 15 * (A ^ 241 * L ^ 120) :=
    Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.le_self_pow (by norm_num) A))
  calc _ ≤ 4 * (A ^ 241 * L ^ 120) := by omega
    _ ≤ A ^ 15 * (A ^ 241 * L ^ 120) := h4
    _ = A ^ 256 * L ^ 120 := by ring

def abelianHeightsDef_180 (k : ℕ) : ℕ := 2 ^ 2 ^ k

theorem prime_le_lem_72 {m n : ℕ} (h : m ≤ n) : abelianHeightsDef_180 m ≤ abelianHeightsDef_180 n :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

theorem abelian_heights_le_lem_1152 : abelianHeightsDef_732 = abelianHeightsDef_180 2170 := rfl

theorem core_arithmetic_le_lem_794 {c d D E : ℕ} (hK : (c * 2 ^ 120 * (42 * 120) ^ (21 * 120)) ^ 2 ≤ abelianHeightsDef_180 17)
    (hc : c ≤ abelianHeightsDef_180 17) (hE : 2170 ≤ E) (hd : 120 * d + 1 ≤ E) :
    linearRecurrenceDef_70 c 120 d (abelianHeightsDef_180 E) D ≤ abelianHeightsDef_180 (E + 8) * (2 + Nat.log 2 D) ^ 120 := by
  have h_le_hyp_4630 := prime_le_lem_72 (show 17 ≤ E by omega)
  have h_step_hyp_336 : E ≤ abelianHeightsDef_180 E := (Nat.lt_two_pow_self (n := E)).le.trans Nat.lt_two_pow_self.le
  have h_dvd_hyp_98 : abelianHeightsDef_180 (E + 8) = abelianHeightsDef_180 E ^ 256 := by
    unfold abelianHeightsDef_180
    rw [pow_add 2 E 8, pow_mul]
    norm_num
  rw [h_dvd_hyp_98]
  exact core_arithmetic_le_lem_356 (abelian_heights_le_lem_1152.le.trans (prime_le_lem_72 hE)) (hK.trans h_le_hyp_4630) (hc.trans h_le_hyp_4630)
    (hd.trans h_step_hyp_336) (le_trans (le_trans (by norm_num) hE) h_step_hyp_336) (le_trans one_le_two (Nat.le_add_right _ _))

theorem core_arithmetic_le_lem_258 (d D : ℕ) : bound d D ≤ IsCoreArithmeticLePred308 d D := by
  have hd : d < 2 ^ d := Nat.lt_two_pow_self
  have hA : abelianHeightsDef_384 d 99 = abelianHeightsDef_180 (252500 * 2 ^ d) :=
    congrArg abelianHeightsDef_180 (by ring : 2500 * 2 ^ d * (99 + 2) = 252500 * 2 ^ d)
  unfold bound
  rw [hA]
  exact core_arithmetic_le_lem_794 (by decide +kernel) (by decide +kernel) (by omega) (by omega)

theorem core_arithmetic_eq_lem_7058 : DiscrFinrankPrimeStruct8 IsCoreArithmeticLePred308 := fun F _ _ W p hΔ h_step_hyp_39844 hp hB hD =>
  core_arithmetic_eq_lem_23374 F W p hΔ h_step_hyp_39844 hp ((core_arithmetic_le_lem_258 _ _).trans_lt hB) hD

end Arithmetic2.CoreArithmeticNs202.AbelianHeightsNs194

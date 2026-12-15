import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmetic850Part2

namespace ExplicitBounds.CurveHeights
open Arithmetic2
open EffectiveAbcEngine

structure Below (X e a : ℕ) : Prop where
  le : a ≤ X ^ e

namespace Below
variable {X e e' a b : ℕ}

theorem mono (hX : 2 ≤ X) (h : Below X e a) (he : e ≤ e') : Below X e' a :=
  ⟨h.le.trans (Nat.pow_le_pow_right (by omega) he)⟩
theorem core_arithmetic_le_lem_78 (h : Below X e a) (hb : b ≤ a) : Below X e b := ⟨hb.trans h.le⟩
theorem mul (h : Below X e a) (h' : Below X e' b) : Below X (e + e') (a * b) :=
  ⟨(Nat.mul_le_mul h.le h'.le).trans_eq (pow_add _ _ _).symm⟩
theorem pow (h : Below X e a) (b : ℕ) : Below X (e * b) (a ^ b) :=
  ⟨(Nat.pow_le_pow_left h.le b).trans_eq (pow_mul _ _ _).symm⟩
theorem add (hX : 2 ≤ X) (h : Below X e a) (h' : Below X e b) : Below X (e + 1) (a + b) :=
  ⟨(Nat.add_le_add h.le h'.le).trans (by rw [pow_succ, ← mul_two]; exact Nat.mul_le_mul_left _ hX)⟩
theorem computable_eq_lem_30 (hX : 2 ≤ X) (h : Below X e a) : Below X (e + 1) (a + 1) :=
  h.add hX ⟨Nat.one_le_pow _ _ (by omega)⟩
theorem const (hX : 30 ≤ X) (e : ℕ) (h : a ≤ 30 ^ e) : Below X e a :=
  ⟨h.trans (Nat.pow_le_pow_left hX e)⟩
end Below

variable {X d : ℕ}

theorem core_arithmetic_le_lem_4188 (hd : 1 ≤ d) (hX : 30 * d ≤ X) :
    Below X 22 (2 ^ coreArithmeticDef_2584 (50 * d * 2) ^ 2) := by
  have h_le_hyp_10858 : 30 ≤ X := by omega
  have h₁ : coreArithmeticDef_2584 (50 * d * 2) ^ 2 ≤ Nat.log 2 (6 * (50 * d * 2)) * 8 + 26 := by
    unfold coreArithmeticDef_2584
    have h := Nat.sqrt_le' (Nat.log 2 (6 * (50 * d * 2)) + 1)
    generalize Nat.sqrt (Nat.log 2 (6 * (50 * d * 2)) + 1) = s at h ⊢
    generalize Nat.log 2 (6 * (50 * d * 2)) = l at h ⊢
    zify at h ⊢
    nlinarith [sq_nonneg (2 * (s : ℤ) - 3)]
  have h₂ : Below X 2 (2 ^ Nat.log 2 (6 * (50 * d * 2))) :=
    ⟨(Nat.pow_log_le_self 2 (by omega)).trans (by nlinarith)⟩
  refine ((h₂.pow 8).mul (Below.const (a := 2 ^ 26) h_le_hyp_10858 6 (by norm_num))).core_arithmetic_le_lem_78 ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right two_pos h₁

theorem core_arithmetic_prop_lem_2716 (hd : 1 ≤ d) (hX : 30 * d ≤ X) {E : ℕ} (hE : Below X 4608 E) :
    Below X (1860000 * d) (coreArithmeticDef_2604 (50 * d) 2 E) := by
  have h_le_hyp_10858 : 30 ≤ X := by omega
  have hc := core_arithmetic_le_lem_4188 hd hX
  have hc' : Below X 22 (coreArithmeticDef_2584 (50 * d * 2) ^ 2) := hc.core_arithmetic_le_lem_78 Nat.lt_two_pow_self.le
  have hb : Below X 2 (50 * d * 2) := ⟨by nlinarith⟩
  have hl : Nat.log 2 2 = 1 := Nat.log_eq_one_iff'.2 ⟨le_rfl, by norm_num⟩
  unfold coreArithmeticDef_2604
  rw [hl, mul_comm (50 * d * (1 + 2) * 2 ^ 2), pow_mul 2]
  refine (((Below.const (a := 4) h_le_hyp_10858 1 (by norm_num)).mul (hc.pow _)).mul
    (((((Below.const (a := 128 * 2 ^ 3) h_le_hyp_10858 3 (by norm_num)).mul hc').mul (hb.pow 4)).mul
        (hE.pow 4)).pow _)).mono
    (by omega) ?_
  omega

end ExplicitBounds.CurveHeights

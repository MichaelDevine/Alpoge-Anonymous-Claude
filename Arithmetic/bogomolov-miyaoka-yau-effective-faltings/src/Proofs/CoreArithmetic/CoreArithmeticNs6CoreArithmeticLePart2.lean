import Proofs.CoreArithmetic.FlatSlopeTwoExplicit
import Proofs.CoreArithmetic.FlatCoreArithmeticLe
import Proofs.CoreArithmetic.FlatCoreArithmeticStruct50

namespace Arithmetic2.Flat.CoreArithmeticNs6
open E.CoreArithmeticNs3956 Arithmetic2.AllDegreesForm.CoreArithmeticNs6
open CoreArithmeticNs128 (core_arithmetic_le_lem_4556)

def IsCoreArithmeticLePred94 : ℕ → ℕ := wittSubspaceDef_248 fun a => wittSubspaceDef_1022 (coreArithmeticDef_1014 2 (5 * a ^ 2))

theorem core_arithmetic_exists_lem_364 (t : ℕ) : IsCoreArithmeticLePred94 t ≤ 2 ^ (4096 * (t + 1)) ^ 864 := by
  obtain ⟨y, hy⟩ : ∃ y, y = Nat.log 2 (t + 1) := ⟨_, rfl⟩
  have t₁ : t + 1 ≤ 2 ^ (y + 1) := hy ▸ (Nat.lt_pow_succ_log_self one_lt_two _).le
  have t₂ : 2 ^ y ≤ t + 1 := hy ▸ Nat.pow_log_le_self 2 t.succ_ne_zero
  have hr : IsConvexMeasureLePred64 t + 1 ≤ 2 ^ (y + 6) := by
    rw [IsConvexMeasureLePred64, pow_add] at *
    omega
  have ha : wittSubspaceDef_764 (IsConvexMeasureLePred64 t) ≤ 2 ^ (24 * y + 264) :=
    calc _ ≤ (2 ^ 20 * (IsConvexMeasureLePred64 t + 1) ^ 4) ^ 6 := Nat.pow_le_pow_left (by
            have : 0 < (IsConvexMeasureLePred64 t + 1) ^ 3 := by positivity
            rw [power_2, wittSubspaceDef_864, pow_succ _ 3]
            nlinarith [Nat.zero_le (IsConvexMeasureLePred64 t * (IsConvexMeasureLePred64 t + 1) ^ 3)]) 6
      _ ≤ (2 ^ 20 * (2 ^ (y + 6)) ^ 4) ^ 6 := by gcongr
      _ = _ := by rw [← pow_mul, ← pow_add, ← pow_mul, show (20 + (y + 6) * 4) * 6 = 24 * y + 264 by ring]
  unfold IsCoreArithmeticLePred94 wittSubspaceDef_248 wittSubspaceDef_1022
  generalize wittSubspaceDef_764 (IsConvexMeasureLePred64 t) = a at ha
  generalize hx : 24 * y + 264 = x at ha
  have c := @core_arithmetic_eq_lem_1576 0 (2 * x + 100) (by omega)
  have up : ∀ {v i : ℕ}, v ≤ 2 ^ i → i ≤ 2 * x + 100 → Below 0 (2 * x + 100) 0 v := fun h hi =>
    core_arithmetic_le_lem_2822 (h.trans (Nat.pow_le_pow_right two_pos hi))
  have hk : Below 0 (2 * x + 100) 16 (wittSubspaceDef_548 a) := ((c 1000).mul ((up ha (by omega)).pow 4)).mono (by decide)
  have hb : 5 * a ^ 2 ≤ 2 ^ (2 * x + 6) := by
    rw [pow_add, mul_comm, mul_comm 2 x, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left ha 2) (by norm_num)
  have F := core_arithmetic_prop_lem_3190 (by omega) two_pos (Nat.le_self_pow (by omega) 2) hb hk
  have c' := @core_arithmetic_eq_lem_1576 0 (36 * x + 430) (by omega)
  have m := core_arithmetic_le_lem_4556 (up ((Nat.le_succ _).trans hr) (by omega)) (show _ ≤ 36 * x + 430 by omega)
  refine le_trans (Below.mono (c' := 20) ((((((c' 100).mul (core_arithmetic_le_lem_4556 hk (by omega))).mul (F.add (c' 1))).pow 2).add
    ((c' 40).mul (m.pow 2)))) (by decide)) (Nat.pow_le_pow_right two_pos ?_)
  calc 2 ^ (36 * x + 430 + 20) ≤ 2 ^ ((12 + y) * 864) := Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ _ := by
      rw [pow_mul, pow_add]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ t₂) _

theorem finrank_log_le_lem_8 (h : SlopeTwoWith IsCoreArithmeticLePred94 (polynomialRingsDef_530 2)) : SlopeTwoExplicit := fun t F _ _ x h₀ h₁ =>
  have one : 1 ≤ 1 + Real.log (Module.finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  (h t F x h₀ h₁).trans (add_le_add le_rfl (mul_le_mul (Nat.cast_le.2 (core_arithmetic_exists_lem_364 t))
    (pow_le_pow_right₀ one (by decide)) (by positivity) (Nat.cast_nonneg _)))

end Arithmetic2.Flat.CoreArithmeticNs6

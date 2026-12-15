module
public import Proofs.CombinatoricsGraph.CurveReductionCardCardAbsLe

@[expose] public section

namespace Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170
variable {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) {i k l n b x : ℕ}
include h

theorem core_arithmetic_le_lem_5392 (hx : x ≤ EffectiveForm.jump^[k] G b) (artin_galois_exists_lem_838 : k ≤ l) : x ≤ EffectiveForm.jump^[l] G b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le artin_galois_exists_lem_838
  exact hx.trans (h.core_arithmetic_le_lem_2706 k j b)

theorem core_arithmetic_le_lem_6656 (artin_galois_exists_lem_838 : k ≤ l) (hx : x ≤ EffectiveForm.jump^[k] G ((EffectiveForm.jump^[l] G)^[i] b)) : x ≤ (EffectiveForm.jump^[l] G)^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.core_arithmetic_le_lem_5392 hx artin_galois_exists_lem_838

theorem core_arithmetic_le_lem_386 (hn : n ≤ 10 ^ 9) (hx : x ≤ G^[n] b) : x ≤ EffectiveForm.jump G b :=
  hx.trans (h.core_arithmetic_le_lem_3712 (hn.trans (h.up (h.core_arithmetic_le_lem_134 b) (by norm_num))))

theorem core_arithmetic_le_lem_1664 (hn : n ≤ 10 ^ 9) (hx : x ≤ (EffectiveForm.jump^[k] G)^[n] b) : x ≤ EffectiveForm.jump^[k + 1] G b := by
  rw [Function.iterate_succ_apply']
  exact (h.abs_le_lem_2052 k).core_arithmetic_le_lem_386 hn hx

theorem computable_le_lem_6 (k : ℕ) (hx : x ≤ b) : x ≤ EffectiveForm.jump^[k] G b := hx.trans ((h.abs_le_lem_2052 k).core_arithmetic_le_lem_36 b).le

end Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm

theorem computable_eq_lem_1100 {G : ℕ → ℕ} (hG : Computable G) : Computable (jump G) := by
  have core_arithmetic_le_of_exp_norm_lem : ∀ {n x : ℕ → ℕ}, Computable n → Computable x → Computable fun b => G^[n b] (x b) := by
    intro n x hn hx
    refine (Computable.nat_rec hn hx (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun b => ?_
    induction n b with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ← ih]
  exact core_arithmetic_le_of_exp_norm_lem (core_arithmetic_le_of_exp_norm_lem (Computable.const 99) Computable.id) Computable.id

theorem computable_abs_eq_lem_2 {G : ℕ → ℕ} (hG : Computable G) (k : ℕ) : Computable (jump^[k] G) := by
  induction k with
  | zero => exact hG
  | succ k ih => rw [Function.iterate_succ_apply']; exact computable_eq_lem_1100 ih

end Arithmetic2.CurveReduction

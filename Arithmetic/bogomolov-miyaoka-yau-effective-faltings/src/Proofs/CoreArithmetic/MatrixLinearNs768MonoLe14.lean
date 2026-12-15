module
public import Proofs.WittSubspace.MatrixLinearNs768MatrixLinearNs82
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

namespace Arithmetic2.V.MatrixLinearNs768
open Arithmetic2.V.EffectiveForm

namespace CoreArithmeticNs2412

private theorem mono_le_lem_14 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : G b ≤ tac_step_30 G b := by
  simpa [tac_step_30] using hG.core_arithmetic_le_lem_2706 0 (4 * b + 8) b

private theorem mono_eq_lem_132 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) : Monotone (tac_step_30 G) := by
  intro b b' hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  calc jump^[4 * b + 8] G b ≤ jump^[4 * b + 8] G (b + k) := (hG.abs_le_lem_2052 _).1 hb
    _ ≤ jump^[4 * b + 8 + 4 * k] G (b + k) := hG.core_arithmetic_le_lem_2706 _ _ _
    _ = tac_step_30 G (b + k) := by rw [tac_step_30, show 4 * b + 8 + 4 * k = 4 * (b + k) + 8 by ring]

private theorem core_arithmetic_le_lem_6526 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) : CoreArithmeticNs3170 (tac_step_30 G) :=
  ⟨mono_eq_lem_132 hG, fun b => (hG.2 b).trans (mono_le_lem_14 hG b)⟩

private theorem core_arithmetic_le_lem_3306 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {s b : ℕ} (finrank_le_lem_260 : s ≤ b) :
    (jump^[4 * s + 4] G)^[3] b ≤ tac_step_30 G b := by
  have hH := hG.abs_le_lem_2052 (4 * s + 4)
  calc (jump^[4 * s + 4] G)^[3] b ≤ jump (jump^[4 * s + 4] G) b :=
        hH.core_arithmetic_le_lem_3712 (le_trans (by omega) (hH.artin_galois_le_lem_3310 99 b))
    _ = jump^[4 * s + 5] G b := by rw [← Function.iterate_succ_apply' jump]
    _ ≤ jump^[4 * s + 5 + (4 * (b - s) + 3)] G b := hG.core_arithmetic_le_lem_2706 _ _ _
    _ = tac_step_30 G b := by rw [tac_step_30, show 4 * s + 5 + (4 * (b - s) + 3) = 4 * b + 8 by omega]

end CoreArithmeticNs2412

open CoreArithmeticNs2412 in
theorem artin_galois_eq_lem_6778 : CoreArithmeticNs2412 := by
  intro h_step_hyp_34918 G hG
  refine ⟨core_arithmetic_le_lem_6526 hG, mono_le_lem_14 hG, fun h_step_hyp_46974 G' hG' => ?_⟩
  intro X E Φ g J _ h_eq_hyp_3882 h_eq_hyp_8428
  have hs : X.s ≤ g := by have := h_eq_hyp_3882.1.card_le; omega
  refine h_step_hyp_46974 X.s X E Φ g J le_rfl ?_ h_eq_hyp_8428
  refine h_step_hyp_34918 (jump^[4 * X.s + 4] G) G' X g g 0 J (hG.abs_le_lem_2052 _) le_rfl (by simp) (fun b hb => ?_) h_eq_hyp_3882
  exact (core_arithmetic_le_lem_3306 hG (hs.trans hb)).trans (hG' b)

end Arithmetic2.V.MatrixLinearNs768

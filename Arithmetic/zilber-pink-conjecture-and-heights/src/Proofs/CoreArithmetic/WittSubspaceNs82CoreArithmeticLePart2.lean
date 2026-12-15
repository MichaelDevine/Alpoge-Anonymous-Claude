module
public import Proofs.WittSubspace.WittSubspaceNs82WittSubspace336

@[expose] public section

namespace Arithmetic2.WittSubspaceNs82

namespace CoreArithmeticNs2504

theorem core_arithmetic_le_lem_5304 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by
  nlinarith

theorem core_arithmetic_le_lem_270 {d q s l m κ j : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) (hj : j ≤ d + 1) :
    absDef_218 d q s l m κ j ≤ wittSubspaceDef_772 q s l m + absDef_218 d q s l m κ (d + 1) := by
  cases j with
  | zero =>
    have h : wittSubspaceDef_852 s l m ≤ wittSubspaceDef_242 q m * wittSubspaceDef_852 s l m :=
      Nat.le_mul_of_pos_left _ (by unfold wittSubspaceDef_242; positivity)
    simp only [absDef_218, wittSubspaceDef_772]
    omega
  | succ i =>
    have h : (8 * d) ^ (i + 1) ≤ (8 * d) ^ (d + 1) := Nat.pow_le_pow_right (by omega) hj
    simp only [absDef_218]
    exact le_add_left (Nat.mul_le_mul_right _ h)

theorem core_arithmetic_le_lem_2996 {d q s l m κ : ℕ} (hd : 1 ≤ d) : 8 * d ≤ absDef_218 d q s l m κ (d + 1) := by
  have h₁ : 8 * d ≤ (8 * d) ^ (d + 1) := Nat.le_self_pow (by omega) _
  have h₂ : 1 ≤ absDef_384 q s l m κ := by unfold absDef_384; omega
  simp only [absDef_218]
  calc 8 * d ≤ (8 * d) ^ (d + 1) := h₁
    _ ≤ (8 * d) ^ (d + 1) * absDef_384 q s l m κ := Nat.le_mul_of_pos_right _ h₂

end CoreArithmeticNs2504

open CoreArithmeticNs2504 in
theorem core_arithmetic_le_lem_840 : CoreArithmeticNs2504 := by
  intro s m κ d q t hd hq
  have hr : 18 ≤ wittSubspaceDef_336 q t := by unfold wittSubspaceDef_336; nlinarith
  have hl : 5 * s + 2 ≤ wittSubspaceDef_312 s q t := by
    have h : 5 ≤ 6 * (t + 1) * (q + 1) := by nlinarith
    have h' := Nat.mul_le_mul_right (s + 1) h
    unfold wittSubspaceDef_312
    omega
  have hK : 12 ≤ wittSubspaceDef_242 q m := by unfold wittSubspaceDef_242; nlinarith
  have hlast := core_arithmetic_le_lem_2996 (q := q) (s := s) (l := wittSubspaceDef_312 s q t) (m := m) (κ := κ) hd
  have hC : matrixLinearDef_290 s m κ d q t = 100 * d * q * wittSubspaceDef_336 q t ^ 4 *
      (wittSubspaceDef_242 q m + wittSubspaceDef_902 s (wittSubspaceDef_312 s q t) m + wittSubspaceDef_772 q s (wittSubspaceDef_312 s q t) m +
        absDef_218 d q s (wittSubspaceDef_312 s q t) m κ (d + 1)) := rfl
  generalize wittSubspaceDef_336 q t = r at hr hC ⊢
  generalize wittSubspaceDef_312 s q t = l at hl hC hlast ⊢
  generalize hS : wittSubspaceDef_242 q m + wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m + absDef_218 d q s l m κ (d + 1) = S at hC
  have hSK : wittSubspaceDef_242 q m + absDef_218 d q s l m κ (d + 1) ≤ S := by omega
  have h_le_hyp_4488 : ∀ j ≤ d, absDef_218 d q s l m κ j ≤ S := fun j hj => by
    have := core_arithmetic_le_lem_270 (s := s) (l := l) (m := m) (κ := κ) (by omega : 1 ≤ q) hd (by omega : j ≤ d + 1)
    omega
  have h_step_hyp_51420 : r ^ 2 + 10 ≤ r ^ 4 := by nlinarith [pow_le_pow_left₀ (by omega : 0 ≤ 18) hr 2]
  generalize hR : r ^ 4 = R at hC h_step_hyp_51420 ⊢
  have hS1 : 1 ≤ S := by omega
  have hR1 : 1 ≤ R := by omega
  have h_diff_hyp_96 : 1 ≤ d * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h_step_hyp_16228 : 1 ≤ q * R := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hP : 100 * R ≤ 100 * d * q * R := by
    rw [show 100 * d * q * R = 100 * R * (d * q) by ring]; exact Nat.le_mul_of_pos_right _ h_diff_hyp_96
  have h_eq_hyp_4996 : 100 * d ≤ 100 * d * q * R := by
    rw [show 100 * d * q * R = 100 * d * (q * R) by ring]; exact Nat.le_mul_of_pos_right _ h_step_hyp_16228
  have h_eq_hyp_1520 : 100 * d * q ≤ 100 * d * q * R := Nat.le_mul_of_pos_right _ hR1
  have h_step_hyp_36616 : 100 * d * q * R ≤ matrixLinearDef_290 s m κ d q t := by rw [hC]; exact Nat.le_mul_of_pos_right _ hS1
  have hSC : S ≤ matrixLinearDef_290 s m κ d q t := by rw [hC]; exact Nat.le_mul_of_pos_left _ (by nlinarith)
  refine ⟨fun j hj => (h_le_hyp_4488 j hj).trans hSC, ?_, by omega, by omega, ?_, ?_, by omega, hl, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · have : m + 1 ≤ wittSubspaceDef_242 q m := by unfold wittSubspaceDef_242; nlinarith
    omega
  · have h := core_arithmetic_le_lem_5304 (a := 100 * d * q * R) (b := S) (by nlinarith) hS1
    rw [← hC] at h
    nlinarith
  · have h : 100 * d * q * R * (wittSubspaceDef_242 q m + 8 * d) ≤ matrixLinearDef_290 s m κ d q t := by
      rw [hC]; exact Nat.mul_le_mul_left _ (by omega)
    nlinarith

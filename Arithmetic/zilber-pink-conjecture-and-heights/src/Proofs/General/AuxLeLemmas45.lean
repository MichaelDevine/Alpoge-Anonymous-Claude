module
public import Proofs.WittVector.WittNumberFieldMvpoly23

@[expose] public section

namespace aux_sym_5167.AuxNs477

namespace AuxNs4279

theorem aux_le_lem_8239 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by
  nlinarith

theorem aux_le_lem_330 {d q s l m κ j : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) (hj : j ≤ d + 1) :
    auxDef_4798 d q s l m κ j ≤ auxDef_10147 q s l m + auxDef_4798 d q s l m κ (d + 1) := by
  cases j with
  | zero =>
    have h : auxDef_11499 s l m ≤ auxDef_2895 q m * auxDef_11499 s l m :=
      Nat.le_mul_of_pos_left _ (by unfold auxDef_2895; positivity)
    simp only [auxDef_4798, auxDef_10147]
    omega
  | succ i =>
    have h : (8 * d) ^ (i + 1) ≤ (8 * d) ^ (d + 1) := Nat.pow_le_pow_right (by omega) hj
    simp only [auxDef_4798]
    exact le_add_left (Nat.mul_le_mul_right _ h)

theorem aux_le_lem_4566 {d q s l m κ : ℕ} (hd : 1 ≤ d) : 8 * d ≤ auxDef_4798 d q s l m κ (d + 1) := by
  have h₁ : 8 * d ≤ (8 * d) ^ (d + 1) := Nat.le_self_pow (by omega) _
  have h₂ : 1 ≤ auxDef_9390 q s l m κ := by unfold auxDef_9390; omega
  simp only [auxDef_4798]
  calc 8 * d ≤ (8 * d) ^ (d + 1) := h₁
    _ ≤ (8 * d) ^ (d + 1) * auxDef_9390 q s l m κ := Nat.le_mul_of_pos_right _ h₂

end AuxNs4279

open AuxNs4279 in
theorem aux_lem_3891 : AuxNs4279 := by
  intro s m κ d q t hd hq
  have hr : 18 ≤ auxDef_4097 q t := by unfold auxDef_4097; nlinarith
  have hl : 5 * s + 2 ≤ auxDef_3824 s q t := by
    have h : 5 ≤ 6 * (t + 1) * (q + 1) := by nlinarith
    have h' := Nat.mul_le_mul_right (s + 1) h
    unfold auxDef_3824
    omega
  have hK : 12 ≤ auxDef_2895 q m := by unfold auxDef_2895; nlinarith
  have hlast := aux_le_lem_4566 (q := q) (s := s) (l := auxDef_3824 s q t) (m := m) (κ := κ) hd
  have hC : auxDef_2581 s m κ d q t = 100 * d * q * auxDef_4097 q t ^ 4 *
      (auxDef_2895 q m + auxDef_12073 s (auxDef_3824 s q t) m + auxDef_10147 q s (auxDef_3824 s q t) m +
        auxDef_4798 d q s (auxDef_3824 s q t) m κ (d + 1)) := rfl
  generalize auxDef_4097 q t = r at hr hC ⊢
  generalize auxDef_3824 s q t = l at hl hC hlast ⊢
  generalize hS : auxDef_2895 q m + auxDef_12073 s l m + auxDef_10147 q s l m + auxDef_4798 d q s l m κ (d + 1) = S at hC
  have hSK : auxDef_2895 q m + auxDef_4798 d q s l m κ (d + 1) ≤ S := by omega
  have h_step_16336 : ∀ j ≤ d, auxDef_4798 d q s l m κ j ≤ S := fun j hj => by
    have := aux_le_lem_330 (s := s) (l := l) (m := m) (κ := κ) (by omega : 1 ≤ q) hd (by omega : j ≤ d + 1)
    omega
  have h_step_45546 : r ^ 2 + 10 ≤ r ^ 4 := by nlinarith [pow_le_pow_left₀ (by omega : 0 ≤ 18) hr 2]
  generalize hR : r ^ 4 = R at hC h_step_45546 ⊢
  have hS1 : 1 ≤ S := by omega
  have hR1 : 1 ≤ R := by omega
  have h_step_49406 : 1 ≤ d * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h_step_14299 : 1 ≤ q * R := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hP : 100 * R ≤ 100 * d * q * R := by
    rw [show 100 * d * q * R = 100 * R * (d * q) by ring]; exact Nat.le_mul_of_pos_right _ h_step_49406
  have h_step_28935 : 100 * d ≤ 100 * d * q * R := by
    rw [show 100 * d * q * R = 100 * d * (q * R) by ring]; exact Nat.le_mul_of_pos_right _ h_step_14299
  have h_step_8840 : 100 * d * q ≤ 100 * d * q * R := Nat.le_mul_of_pos_right _ hR1
  have h_step_32314 : 100 * d * q * R ≤ auxDef_2581 s m κ d q t := by rw [hC]; exact Nat.le_mul_of_pos_right _ hS1
  have hSC : S ≤ auxDef_2581 s m κ d q t := by rw [hC]; exact Nat.le_mul_of_pos_left _ (by nlinarith)
  refine ⟨fun j hj => (h_step_16336 j hj).trans hSC, ?_, by omega, by omega, ?_, ?_, by omega, hl, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · have : m + 1 ≤ auxDef_2895 q m := by unfold auxDef_2895; nlinarith
    omega
  · have h := aux_le_lem_8239 (a := 100 * d * q * R) (b := S) (by nlinarith) hS1
    rw [← hC] at h
    nlinarith
  · have h : 100 * d * q * R * (auxDef_2895 q m + 8 * d) ≤ auxDef_2581 s m κ d q t := by
      rw [hC]; exact Nat.mul_le_mul_left _ (by omega)
    nlinarith

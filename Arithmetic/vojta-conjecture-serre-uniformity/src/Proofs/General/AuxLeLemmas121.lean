module
public import Proofs.MvPolynomial.MvpolyLogAeval
import Proofs.General.AuxLeLemmas76

public section

namespace aux_sym_5167.AuxNs1827.AuxNs6192
open aux_sym_4157 aux_sym_5167.AuxNs5494 aux_sym_5167.AuxNs5494.AuxNs535

private theorem aux_le_lem_4941 (g r κ : ℕ) (hκ : κ ≤ g) :
    10 ^ 25 * (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 + 5 ≤ 10 ^ 27 * (g + r + 1) ^ 4 := by
  have h_step_27920 : κ * r ≤ g * r := Nat.mul_le_mul_right r hκ
  have h1 : 4 * (g + 1) ^ 2 + κ * r + 1 ≤ 9 * (g + r + 1) ^ 2 := by nlinarith
  have h2 : (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 ≤ 81 * (g + r + 1) ^ 4 :=
    calc _ ≤ (9 * (g + r + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 81 * (g + r + 1) ^ 4 := by ring
  have h3 : 1 ≤ (g + r + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  generalize (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 = u at h2 ⊢
  generalize (g + r + 1) ^ 4 = s at h2 h3 ⊢
  omega

private theorem aux_le_lem_9090 (g κ r : ℕ) :
    3 * (g + 2) ^ 3 ≤ 10 ^ 25 * (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 := by
  have h1 : (g + 1) ^ 2 ≤ 4 * (g + 1) ^ 2 + κ * r + 1 := by omega
  have h2 : ((g + 1) ^ 2) ^ 2 ≤ (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : (g + 2) ^ 3 ≤ 8 * ((g + 1) ^ 2) ^ 2 := by
    have h4 : (g + 2) ^ 3 ≤ (2 * (g + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h5 : (g + 1) ^ 3 ≤ ((g + 1) ^ 2) ^ 2 := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    calc (g + 2) ^ 3 ≤ (2 * (g + 1)) ^ 3 := h4
      _ = 8 * (g + 1) ^ 3 := by ring
      _ ≤ 8 * ((g + 1) ^ 2) ^ 2 := Nat.mul_le_mul_left 8 h5
  generalize (g + 2) ^ 3 = a at h3 ⊢
  generalize ((g + 1) ^ 2) ^ 2 = b at h2 h3
  generalize (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 = c at h2 ⊢
  omega

theorem aux_le_lem_15 {g a κ r : ℕ} (ha : a ≤ g) (hκ : κ ≤ g) :
    κ * auxDef_7394 (4 * (g + 1) ^ 2 + κ * r) + (g * auxDef_5204 g + (a + 1) * (g * auxDef_5204 g)) +
      auxDef_5204 g ≤ auxDef_6666 (g + r) := by
  have hY := aux_le_lem_4941 g r κ hκ
  have hG := aux_le_lem_9090 g κ r
  generalize hy : 10 ^ 25 * (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 = y at hY hG
  have hB : auxDef_7394 (4 * (g + 1) ^ 2 + κ * r) ≤ aux_sym_8097 8 y := by rw [← hy]; exact le_rfl
  have hgy : g + 2 ≤ y := by
    have : g + 2 ≤ 3 * (g + 2) ^ 3 := by nlinarith [Nat.one_le_pow 2 (g + 2) (by omega)]
    omega
  have hS : auxDef_5204 g ≤ aux_sym_8097 8 y :=
    aux_le_lem_7227 (aux_le_lem_7991 (aux_le_lem_6371 0 _)) (by norm_num) hG
  have h_step_52256 : κ ≤ aux_sym_8097 8 y := aux_le_lem_8338 (by omega)
  have h_step_9680 : g ≤ aux_sym_8097 8 y := aux_le_lem_8338 (by omega)
  have hay : a + 1 ≤ aux_sym_8097 8 y := aux_le_lem_8338 (by omega)
  have t1 : κ * auxDef_7394 (4 * (g + 1) ^ 2 + κ * r) ≤ aux_sym_8097 8 (y + 1) :=
    aux_le_lem_4157 (h := 6) h_step_52256 hB (by omega) (by omega)
  have aux_sym_569 : g * auxDef_5204 g ≤ aux_sym_8097 8 (y + 1) :=
    aux_le_lem_4157 (h := 6) h_step_9680 hS (by omega) (by omega)
  have t2 : (a + 1) * (g * auxDef_5204 g) ≤ aux_sym_8097 8 (y + 2) :=
    aux_le_lem_4157 (h := 6) hay aux_sym_569 (by omega) (by omega)
  have aux_sym_9222 := aux_le_lem_5650 (h := 7) aux_sym_569 t2 (z := y + 3) (by omega) (by omega)
  have aux_sym_8421 := aux_le_lem_5650 (h := 7) t1 aux_sym_9222 (z := y + 4) (by omega) (by omega)
  have aux_sym_9739 := aux_le_lem_5650 (h := 7) aux_sym_8421 hS (z := y + 5) (by omega) (by omega)
  exact aux_sym_9739.trans (aux_le_lem_1455 8 hY)

theorem aux_le_lem_7570 {g κ r : ℕ} (hκ : κ ≤ g) :
    auxDef_7394 (4 * (g + 1) ^ 2 + κ * r) ≤ auxDef_6666 (g + r) :=
  aux_le_lem_1455 8 ((Nat.le_add_right _ 5).trans (aux_le_lem_4941 g r κ hκ))

theorem aux_le_lem_4058 {g a κ : ℕ} (ha : a ≤ g) (hκ : κ ≤ g) :
    κ * auxDef_7394 (4 * (g + 1) ^ 2) + (g * auxDef_5204 g + (a + 1) * (g * auxDef_5204 g)) ≤
      auxDef_6666 g := by
  have h := aux_le_lem_15 (r := 0) ha hκ
  simp only [Nat.mul_zero, Nat.add_zero] at h
  exact (Nat.le_add_right _ _).trans h

theorem aux_le_lem_7416 (g : ℕ) : auxDef_7394 (4 * (g + 1) ^ 2) ≤ auxDef_6666 g := by
  have h := aux_le_lem_7570 (g := g) (κ := 0) (r := 0) (Nat.zero_le g)
  simp only [Nat.mul_zero, Nat.add_zero] at h
  exact h

theorem aux_le_lem_2737 (g : ℕ) : aux_sym_8097 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1)) ≤ auxDef_6666 g := by
  refine aux_le_lem_7227 le_rfl (by norm_num) ?_
  have h1 : (g + 1) ^ 2 ≤ (g + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 1 ≤ (g + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  generalize (g + 1) ^ 2 = u at h1 h2 ⊢
  generalize (g + 1) ^ 4 = s at h1 ⊢
  omega

theorem aux_le_lem_2479 {g g' : ℕ} (h : g ≤ g') : auxDef_6666 g ≤ auxDef_6666 g' :=
  aux_le_lem_1455 8 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4))

end aux_sym_5167.AuxNs1827.AuxNs6192

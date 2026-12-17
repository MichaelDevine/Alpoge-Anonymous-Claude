import Proofs.NumberField.NumberFieldPlaceMvpoly13

namespace aux_sym_5167.AuxNs395.AuxNs1571
open aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_4157 (aux_sym_8097)

private theorem aux_le_lem_7769 (c n : ℕ) : c ^ n ≤ 2 ^ (c * n) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := c)).le n

private theorem aux_le_lem_9268 (g : ℕ) :
    (g + 1 + g + 2) ^ (g + 1 + 11) ^ (2 * (9 ^ (2 + 1) + 9 ^ (2 + 1))) ≤
      aux_sym_8097 2 (2918 * (g + 12)) := by
  have hb : g + 1 + g + 2 ≤ (g + 12) ^ 2 := by nlinarith
  have he : (g + 1 + 11) ^ (2 * (9 ^ (2 + 1) + 9 ^ (2 + 1))) = (g + 12) ^ 2916 := by
    norm_num
  rw [he]
  calc (g + 1 + g + 2) ^ (g + 12) ^ 2916 ≤ 2 ^ ((g + 1 + g + 2) * (g + 12) ^ 2916) :=
        aux_le_lem_7769 _ _
    _ ≤ 2 ^ ((g + 12) ^ 2918) := by
        apply Nat.pow_le_pow_right (by norm_num)
        calc (g + 1 + g + 2) * (g + 12) ^ 2916 ≤ (g + 12) ^ 2 * (g + 12) ^ 2916 :=
              Nat.mul_le_mul_right _ hb
          _ = (g + 12) ^ 2918 := by rw [← pow_add]
    _ ≤ 2 ^ 2 ^ ((g + 12) * 2918) :=
        Nat.pow_le_pow_right (by norm_num) (aux_le_lem_7769 _ _)
    _ = aux_sym_8097 2 (2918 * (g + 12)) := by simp [aux_sym_8097, mul_comm]

private theorem aux_lem_28060 (h : ℕ) {x y : ℕ} (hxy : x ≤ y) : aux_sym_8097 h x ≤ aux_sym_8097 h y := by
  induction h with
  | zero => simpa [aux_sym_8097] using hxy
  | succ h ih => simpa [aux_sym_8097] using Nat.pow_le_pow_right (by norm_num) ih

private theorem aux_le_lem_10152 {c Y : ℕ} (hc : c ≤ aux_sym_8097 2 Y) :
    c * aux_sym_8097 3 Y ≤ aux_sym_8097 3 (Y + 1) := by
  have h3 : aux_sym_8097 3 Y = 2 ^ aux_sym_8097 2 Y := by simp [aux_sym_8097]
  have h_step_54981 : aux_sym_8097 3 (Y + 1) = 2 ^ 2 ^ 2 ^ (Y + 1) := by simp [aux_sym_8097]
  have h2 : aux_sym_8097 2 Y = 2 ^ 2 ^ Y := by simp [aux_sym_8097]
  rw [h3, h_step_54981]
  calc c * 2 ^ aux_sym_8097 2 Y ≤ 2 ^ c * 2 ^ aux_sym_8097 2 Y :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := c)).le
    _ = 2 ^ (c + aux_sym_8097 2 Y) := by rw [pow_add]
    _ ≤ 2 ^ 2 ^ (2 ^ Y + 1) := by
        apply Nat.pow_le_pow_right (by norm_num)
        rw [pow_succ, ← h2]; omega
    _ ≤ 2 ^ 2 ^ 2 ^ (Y + 1) := by
        apply Nat.pow_le_pow_right (by norm_num)
        apply Nat.pow_le_pow_right (by norm_num)
        rw [pow_succ]
        have := Nat.one_le_two_pow (n := Y)
        omega

private theorem aux_sym_2523 (g : ℕ) :
    10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5 ≤ 2 * 10 ^ 22 * (g + 1) ^ 60 ∧
      2918 * (g + 12) ≤ 2 * 10 ^ 22 * (g + 1) ^ 60 ∧
      2 * (2 * g + 3) ≤ aux_sym_8097 2 (2 * 10 ^ 22 * (g + 1) ^ 60) ∧
      2 * 10 ^ 22 * (g + 1) ^ 60 + 1 ≤ 10 ^ 23 * (g + 1) ^ 60 := by
  have hu : 1 ≤ (g + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h_step_14821 : g + 1 ≤ (g + 1) ^ 60 := Nat.le_self_pow (by norm_num) _
  have h1 : (2 * (g + 1) ^ 4 + 1) ^ 3 + 1 ≤ 28 * ((g + 1) ^ 4) ^ 3 := by
    have : 2 * (g + 1) ^ 4 + 1 ≤ 3 * (g + 1) ^ 4 := by omega
    have h3 := Nat.pow_le_pow_left this 3
    have : 1 ≤ ((g + 1) ^ 4) ^ 3 := Nat.one_le_pow _ _ (by omega)
    rw [mul_pow] at h3
    omega
  have h2 := Nat.pow_le_pow_left h1 5
  rw [mul_pow, ← pow_mul, ← pow_mul] at h2
  norm_num at h2
  have hY : 2 * (2 * g + 3) ≤ 2 * 10 ^ 22 * (g + 1) ^ 60 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, ?_, by nlinarith⟩
  have a1 := Nat.lt_two_pow_self (n := 2 * 10 ^ 22 * (g + 1) ^ 60)
  have a2 := Nat.lt_two_pow_self (n := 2 ^ (2 * 10 ^ 22 * (g + 1) ^ 60))
  have : aux_sym_8097 2 (2 * 10 ^ 22 * (g + 1) ^ 60) = 2 ^ 2 ^ (2 * 10 ^ 22 * (g + 1) ^ 60) := by
    simp [aux_sym_8097]
  omega

private theorem aux_le_lem_3622 {g m R e : ℕ} (hm : m ≤ g)
    (hR : R ≤ aux_sym_8097 3 (2 * 10 ^ 22 * (g + 1) ^ 60))
    (he : e ≤ aux_sym_8097 3 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1) :
    2 * (m * e + (m + 2) * R) ≤ aux_sym_8097 3 (10 ^ 23 * (g + 1) ^ 60) := by
  obtain ⟨-, -, hc, hY⟩ := aux_sym_2523 g
  set Y := 2 * 10 ^ 22 * (g + 1) ^ 60
  have hgt : g + 1 ≤ aux_sym_8097 3 Y := by
    have : aux_sym_8097 3 Y = 2 ^ aux_sym_8097 2 Y := by simp [aux_sym_8097]
    have := Nat.lt_two_pow_self (n := aux_sym_8097 2 Y)
    omega
  have h1 : 2 * (m * e + (m + 2) * R) ≤ 2 * (2 * g + 3) * aux_sym_8097 3 Y := by
    have := Nat.mul_le_mul hm he
    have := Nat.mul_le_mul (show m + 2 ≤ g + 2 by omega) hR
    nlinarith
  exact h1.trans ((aux_le_lem_10152 hc).trans (aux_lem_28060 3 hY))

private theorem aux_le_lem_6327 (aux_sym_2575 : auxDef_8382) (g : ℕ) : g ≤ (aux_sym_6031 (g + 1))^[9 ^ (2 + 1)] g ∧
    (aux_sym_6031 (g + 1))^[9 ^ (2 + 1)] g ≤ aux_sym_8097 2 (2 * 10 ^ 22 * (g + 1) ^ 60) ∧
      (aux_sym_6031 (g + 1))^[9 ^ (2 + 1)] ((aux_sym_6031 (g + 1))^[9 ^ (2 + 1)] g) ≤
        aux_sym_8097 2 (2 * 10 ^ 22 * (g + 1) ^ 60) := by
  obtain ⟨h_step_19720, hclosed, h_step_53332⟩ := aux_sym_2575 (g + 1)
  obtain ⟨h_step_25556, -⟩ := h_step_53332 (aux_sym_6031 (g + 1)) h_step_19720
  obtain ⟨-, hWY, -, -⟩ := aux_sym_2523 g
  have aux_sym_10652 : (aux_sym_6031 (g + 1))^[9 ^ (2 + 1)] ((aux_sym_6031 (g + 1))^[9 ^ (2 + 1)] g) ≤
      aux_sym_8097 2 (2 * 10 ^ 22 * (g + 1) ^ 60) := by
    rw [← Function.iterate_add_apply]
    exact (hclosed _ g).trans ((aux_le_lem_9268 g).trans (aux_lem_28060 2 hWY))
  have h_step_2469 := h_step_25556 0 (9 ^ (2 + 1)) g g (Nat.zero_le _) le_rfl
  have hS2 := h_step_25556 0 (9 ^ (2 + 1)) ((aux_sym_6031 (g + 1))^[9 ^ (2 + 1)] g)
    ((aux_sym_6031 (g + 1))^[9 ^ (2 + 1)] g) (Nat.zero_le _) le_rfl
  rw [Function.iterate_zero_apply] at h_step_2469 hS2
  exact ⟨h_step_2469, hS2.trans aux_sym_10652, aux_sym_10652⟩

private theorem aux_le_lem_8390 (g : ℕ) :
    aux_sym_8097 2 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1 ≤ aux_sym_8097 3 (10 ^ 23 * (g + 1) ^ 60) ∧
      aux_sym_8097 3 (10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5) + 1 ≤
        aux_sym_8097 3 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1 ∧
      aux_sym_8097 3 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1 ≤ aux_sym_8097 3 (10 ^ 23 * (g + 1) ^ 60) := by
  obtain ⟨hXY, -, -, -⟩ := aux_sym_2523 g
  set Y := 2 * 10 ^ 22 * (g + 1) ^ 60
  have h3 : aux_sym_8097 3 Y = 2 ^ aux_sym_8097 2 Y := by simp [aux_sym_8097]
  have h_step_10908 : aux_sym_8097 2 Y < aux_sym_8097 3 Y := by rw [h3]; exact Nat.lt_two_pow_self
  have h_step_42798 : aux_sym_8097 3 Y + 1 ≤ aux_sym_8097 3 (10 ^ 23 * (g + 1) ^ 60) := by
    have := aux_le_lem_3622 (g := g) (m := 0) (R := aux_sym_8097 3 Y) (e := 0) (Nat.zero_le _) le_rfl
      (Nat.zero_le _)
    have h1 : 1 ≤ aux_sym_8097 3 Y := by rw [h3]; exact Nat.one_le_two_pow
    omega
  exact ⟨by omega, Nat.add_le_add_right (aux_lem_28060 3 hXY) 1, h_step_42798⟩
theorem aux_le_lem_1607 (aux_sym_2575 : auxDef_8382) {g m : ℕ} (hm : m ≤ g) :
    g ≤ (aux_sym_6031 (g + 1))^[9 ^ (2 + 1)] g ∧
      (aux_sym_6031 (g + 1))^[9 ^ (2 + 1)] ((aux_sym_6031 (g + 1))^[9 ^ (2 + 1)] g) ≤ aux_sym_8097 3 (10 ^ 23 * (g + 1) ^ 60) ∧
      aux_sym_8097 3 (10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5) + 1 ≤ aux_sym_8097 3 (10 ^ 23 * (g + 1) ^ 60) ∧
      ∀ R, R ≤ 2 ^ (aux_sym_6031 (g + 1))^[9 ^ (2 + 1)] g →
        2 * (m * (aux_sym_8097 3 (10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5) + 1) + (m + 2) * R) ≤
          aux_sym_8097 3 (10 ^ 23 * (g + 1) ^ 60) := by
  obtain ⟨h_step_2469, h_step_13787, aux_sym_10652⟩ := aux_le_lem_6327 aux_sym_2575 g
  obtain ⟨h_step_44630, h_step_42058, h_step_20833⟩ := aux_le_lem_8390 g
  refine ⟨h_step_2469, aux_sym_10652.trans (by omega), h_step_42058.trans h_step_20833, fun R hR => aux_le_lem_3622 hm ?_ h_step_42058⟩
  have h3 : aux_sym_8097 3 (2 * 10 ^ 22 * (g + 1) ^ 60) = 2 ^ aux_sym_8097 2 (2 * 10 ^ 22 * (g + 1) ^ 60) := by
    simp only [aux_sym_8097]
  rw [h3]
  exact hR.trans (Nat.pow_le_pow_right (by norm_num) h_step_13787)

end aux_sym_5167.AuxNs395.AuxNs1571

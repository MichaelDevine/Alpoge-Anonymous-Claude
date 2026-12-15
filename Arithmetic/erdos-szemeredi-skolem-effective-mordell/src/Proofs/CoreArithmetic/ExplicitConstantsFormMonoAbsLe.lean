module
public import Proofs.ArtinGalois.ExplicitConstantsFormArtinGaloisLe

@[expose] public section

namespace Corollaries.SumProduct.ExplicitConstantsForm
open AbcStatement

theorem mono_abs_le_lem_16 (j x : ℕ) : tower (j + 1) x = 2 ^ tower j x := rfl

theorem core_arithmetic_le_lem_5722 (j : ℕ) {x y : ℕ} (h : x ≤ y) : tower j x ≤ tower j y := by
  induction j with
  | zero => exact h
  | succ j ih => exact Nat.pow_le_pow_right (by norm_num) ih

theorem core_arithmetic_le_lem_5170 (j x : ℕ) : x ≤ tower j x := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [mono_abs_le_lem_16]; exact ih.trans Nat.lt_two_pow_self.le

theorem mono_abs_eq_lem_14 (i j x : ℕ) : tower (i + j) x = tower i (tower j x) := by
  induction i with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.add_right_comm, mono_abs_le_lem_16, mono_abs_le_lem_16, ih]

theorem abs_eq_lem_236 {i j x y : ℕ} (hij : i ≤ j) (hxy : x ≤ y) : tower i x ≤ tower j y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_comm, mono_abs_eq_lem_14]
  exact (core_arithmetic_le_lem_5722 i hxy).trans (core_arithmetic_le_lem_5170 k _)

theorem core_arithmetic_le_lem_1638 : ∀ j, 1 ≤ j → ∀ x, 2 * tower j x ≤ tower j (x + 1)
  | 0, h, _ => absurd h (by norm_num)
  | 1, _, x => by rw [mono_abs_le_lem_16, mono_abs_le_lem_16]; exact (pow_succ' 2 x).symm.le
  | j + 2, _, x => by
    show 2 * 2 ^ tower (j + 1) x ≤ 2 ^ tower (j + 1) (x + 1)
    rw [← pow_succ']
    have h1 := core_arithmetic_le_lem_1638 (j + 1) (by omega) x
    have h2 : 1 ≤ tower (j + 1) x := by
      have := @Nat.one_le_two_pow (tower j x)
      rwa [← mono_abs_le_lem_16] at this
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem core_arithmetic_exists_lem_878 (j : ℕ) (hj : 2 ≤ j) (x : ℕ) : tower j x ^ 2 ≤ tower j (x + 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [mono_abs_le_lem_16, mono_abs_le_lem_16, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by have := core_arithmetic_le_lem_1638 i (by omega) x; omega)

theorem core_arithmetic_le_lem_2384 (j : ℕ) (hj : 2 ≤ j) {x y z : ℕ} (hy : y ≤ tower j x) (hz : z ≤ tower j x) :
    y * z ≤ tower j (x + 1) :=
  (Nat.mul_le_mul hy hz).trans ((sq _).symm.le.trans (core_arithmetic_exists_lem_878 j hj x))

private theorem core_arithmetic_le_lem_6622 (d n u g : ℕ) (hu : u = tower 3 (3 * 10 ^ 8 * (n + 1) ^ 2 + d)) (hg : g = 2000 * u ^ 5) :
    2 ^ (u + 2) ^ 3 * (10 * 2 ^ (tower 5 (10 ^ 8 * (g + 1) ^ 3) + 2) ^ g) ^ (10 * (n + 1)) ≤
      tower 9 (10 ^ 9 * (n + 1) ^ 2 + d) := by
  obtain ⟨a, ha⟩ : ∃ a, a = 3 * 10 ^ 8 * (n + 1) ^ 2 + d := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = tower 5 (10 ^ 8 * (g + 1) ^ 3) := ⟨_, rfl⟩
  rw [← ha] at hu
  rw [← hE]
  have ha' : a = 300000000 * (n + 1) ^ 2 + d := by rw [ha]; norm_num
  have hn : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hna : 10 * (n + 1) ≤ a := by omega
  have h_eq_hyp_7148 : (10 : ℕ) ^ 9 = 1000000000 := by norm_num
  refine le_trans ?_ (core_arithmetic_le_lem_5722 9 (show a + 10 ≤ 10 ^ 9 * (n + 1) ^ 2 + d by rw [h_eq_hyp_7148]; omega))
  have h_norm_lt_hyp_22 : tower 3 1 = 16 := rfl
  have h_le_hyp_14968 : 16 ≤ u := by rw [hu, ← h_norm_lt_hyp_22]; exact core_arithmetic_le_lem_5722 3 (by omega)
  have h_le_hyp_8232 : ∀ y x, y ≤ tower 3 x → y ^ 2 ≤ tower 3 (x + 1) := fun y x h =>
    (Nat.pow_le_pow_left h 2).trans (core_arithmetic_exists_lem_878 3 (by norm_num) x)
  have hu2 : u + 2 ≤ tower 3 (a + 1) := by
    have := core_arithmetic_le_lem_1638 3 (by norm_num) a
    rw [← hu] at this; omega
  have hc3 : (u + 2) ^ 3 ≤ tower 3 (a + 3) := by
    have h4 : ((u + 2) ^ 2) ^ 2 ≤ tower 3 (a + 3) := h_le_hyp_8232 _ _ (h_le_hyp_8232 _ _ hu2)
    calc (u + 2) ^ 3 ≤ ((u + 2) ^ 2) ^ 2 := by
          rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ tower 3 (a + 3) := h4
  have h_le_hyp_14442 : g + 1 ≤ tower 3 (a + 3) := by
    have h1 : 4096 ≤ u ^ 3 := (by norm_num : 4096 = 16 ^ 3).le.trans (Nat.pow_le_pow_left h_le_hyp_14968 3)
    have h2 : 1 ≤ u ^ 5 := Nat.one_le_pow _ _ (by omega)
    have h3 : 4096 * u ^ 5 ≤ u ^ 3 * u ^ 5 := Nat.mul_le_mul_right _ h1
    have h4 : ((u ^ 2) ^ 2) ^ 2 ≤ tower 3 (a + 3) := h_le_hyp_8232 _ _ (h_le_hyp_8232 _ _ (h_le_hyp_8232 _ _ hu.le))
    have h5 : u ^ 3 * u ^ 5 = ((u ^ 2) ^ 2) ^ 2 := by ring
    rw [hg]; omega
  have hV : 10 ^ 8 * (g + 1) ^ 3 ≤ tower 3 (a + 5) := by
    have h1 : 10 ^ 8 ≤ g + 1 := by
      have : 16 ^ 5 ≤ u ^ 5 := Nat.pow_le_pow_left h_le_hyp_14968 5
      have h_eq_hyp_3820 : (10 : ℕ) ^ 8 = 100000000 := by norm_num
      have h_eq_hyp_1034 : (16 : ℕ) ^ 5 = 1048576 := by norm_num
      rw [h_eq_hyp_3820, hg]; omega
    have h2 : 10 ^ 8 * (g + 1) ^ 3 ≤ ((g + 1) ^ 2) ^ 2 :=
      calc 10 ^ 8 * (g + 1) ^ 3 ≤ (g + 1) * (g + 1) ^ 3 := Nat.mul_le_mul_right _ h1
        _ = ((g + 1) ^ 2) ^ 2 := by ring
    exact h2.trans (h_le_hyp_8232 _ _ (h_le_hyp_8232 _ _ h_le_hyp_14442))
  have h_exp_hyp_182 : E ≤ tower 8 (a + 5) := by
    have := mono_abs_eq_lem_14 5 3 (a + 5)
    rw [hE]; exact (core_arithmetic_le_lem_5722 5 hV).trans this.ge
  have val_fld_1674 : E + 2 ≤ tower 8 (a + 6) := by
    have h1 : 2 * tower 8 (a + 5) ≤ tower 8 (a + 6) := core_arithmetic_le_lem_1638 8 (by norm_num) (a + 5)
    have h2 : 2 ≤ tower 8 (a + 5) := (by omega : 2 ≤ a + 5).trans (core_arithmetic_le_lem_5170 8 _)
    omega
  have h_le_hyp_9156 : g ≤ tower 7 (a + 6) := by
    have := abs_eq_lem_236 (show 3 ≤ 7 by norm_num) (show a + 3 ≤ a + 6 by omega)
    omega
  have h_le_hyp_1616 : (E + 2) ^ g ≤ tower 8 (a + 7) :=
    calc (E + 2) ^ g ≤ tower 8 (a + 6) ^ g := Nat.pow_le_pow_left val_fld_1674 g
      _ = 2 ^ (tower 7 (a + 6) * g) := by rw [show tower 8 (a + 6) = 2 ^ tower 7 (a + 6) from rfl, ← pow_mul]
      _ ≤ 2 ^ tower 7 (a + 7) := Nat.pow_le_pow_right (by norm_num) (core_arithmetic_le_lem_2384 7 (by norm_num) le_rfl h_le_hyp_9156)
      _ = tower 8 (a + 7) := rfl
  have hR : 2 ^ (E + 2) ^ g ≤ tower 9 (a + 7) := Nat.pow_le_pow_right (by norm_num) h_le_hyp_1616
  have h_step_hyp_48100 : 10 * 2 ^ (E + 2) ^ g ≤ tower 9 (a + 8) :=
    core_arithmetic_le_lem_2384 9 (by norm_num) ((by omega : 10 ≤ a + 7).trans (core_arithmetic_le_lem_5170 9 _)) hR
  have deriv_coeff_nat_deg_le_lem_6 : (10 * 2 ^ (E + 2) ^ g) ^ (10 * (n + 1)) ≤ tower 9 (a + 9) :=
    calc (10 * 2 ^ (E + 2) ^ g) ^ (10 * (n + 1)) ≤ tower 9 (a + 8) ^ (10 * (n + 1)) := Nat.pow_le_pow_left h_step_hyp_48100 _
      _ = 2 ^ (tower 8 (a + 8) * (10 * (n + 1))) := by
          rw [show tower 9 (a + 8) = 2 ^ tower 8 (a + 8) from rfl, ← pow_mul]
      _ ≤ 2 ^ tower 8 (a + 9) := Nat.pow_le_pow_right (by norm_num)
          (core_arithmetic_le_lem_2384 8 (by norm_num) le_rfl (hna.trans ((by omega : a ≤ a + 8).trans (core_arithmetic_le_lem_5170 8 _))))
      _ = tower 9 (a + 9) := rfl
  have h_eq_hyp_6100 : 2 ^ (u + 2) ^ 3 ≤ tower 9 (a + 9) :=
    (Nat.pow_le_pow_right (by norm_num) hc3).trans (abs_eq_lem_236 (show 4 ≤ 9 by norm_num) (by omega))
  exact core_arithmetic_le_lem_2384 9 (by norm_num) h_eq_hyp_6100 deriv_coeff_nat_deg_le_lem_6

private theorem core_arithmetic_le_lem_760 (h d n : ℕ) (hh : 2 ≤ h) :
    (2 * tower 9 (10 ^ 9 * (h ^ 2 * (n + 1) - 1 + 1) ^ 2 + d)) ^ h ≤
      tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1) := by
  have hpos : 0 < h ^ 2 * (n + 1) := Nat.mul_pos (pow_pos (by omega) 2) (Nat.succ_pos n)
  rw [Nat.sub_add_cancel hpos, show 10 ^ 9 * (h ^ 2 * (n + 1)) ^ 2 + d = 10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d by ring]
  obtain ⟨c, hc⟩ : ∃ c, c = 10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d := ⟨_, rfl⟩
  rw [← hc]
  have h_step_hyp_17194 : h + 1 ≤ c := by
    have h1 : h ^ 4 ≤ h ^ 4 * (n + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : h ≤ h ^ 4 := Nat.le_self_pow (by norm_num) h
    rw [hc]; nlinarith
  have h_mem_hyp_2814 : h + 1 ≤ tower 8 c := h_step_hyp_17194.trans (core_arithmetic_le_lem_5170 8 c)
  rw [show tower 9 c = 2 ^ tower 8 c from rfl, show tower 9 (c + 1) = 2 ^ tower 8 (c + 1) from rfl, ← pow_succ',
    ← pow_mul]
  refine (Nat.pow_le_pow_right (by norm_num) ?_).trans
    (Nat.pow_le_pow_right (by norm_num) (core_arithmetic_exists_lem_878 8 (by norm_num) c))
  nlinarith [Nat.mul_le_mul_left (tower 8 c) h_mem_hyp_2814]

theorem core_arithmetic_eq_lem_19448 : PolynomialRingsNs2322 :=
  ⟨fun j _ _ h => core_arithmetic_le_lem_5722 j h, core_arithmetic_le_lem_5170, core_arithmetic_le_lem_6622, core_arithmetic_le_lem_760⟩

end Corollaries.SumProduct.ExplicitConstantsForm

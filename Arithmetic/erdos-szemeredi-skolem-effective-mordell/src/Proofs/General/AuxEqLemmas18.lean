module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank19

@[expose] public section

namespace AuxNs3019.AuxNs6261.AuxNs2861
open aux_sym_4157

theorem aux_eq_lem_9961 (j x : ℕ) : aux_sym_8097 (j + 1) x = 2 ^ aux_sym_8097 j x := rfl

theorem aux_lem_28060 (j : ℕ) {x y : ℕ} (h : x ≤ y) : aux_sym_8097 j x ≤ aux_sym_8097 j y := by
  induction j with
  | zero => exact h
  | succ j ih => exact Nat.pow_le_pow_right (by norm_num) ih

theorem aux_le_lem_8039 (j x : ℕ) : x ≤ aux_sym_8097 j x := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [aux_eq_lem_9961]; exact ih.trans Nat.lt_two_pow_self.le

theorem aux_lem_29836 (i j x : ℕ) : aux_sym_8097 (i + j) x = aux_sym_8097 i (aux_sym_8097 j x) := by
  induction i with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.add_right_comm, aux_eq_lem_9961, aux_eq_lem_9961, ih]

theorem aux_le_lem_1455 {i j x y : ℕ} (hij : i ≤ j) (hxy : x ≤ y) : aux_sym_8097 i x ≤ aux_sym_8097 j y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_comm, aux_lem_29836]
  exact (aux_lem_28060 i hxy).trans (aux_le_lem_8039 k _)

theorem aux_le_lem_2391 : ∀ j, 1 ≤ j → ∀ x, 2 * aux_sym_8097 j x ≤ aux_sym_8097 j (x + 1)
  | 0, h, _ => absurd h (by norm_num)
  | 1, _, x => by rw [aux_eq_lem_9961, aux_eq_lem_9961]; exact (pow_succ' 2 x).symm.le
  | j + 2, _, x => by
    show 2 * 2 ^ aux_sym_8097 (j + 1) x ≤ 2 ^ aux_sym_8097 (j + 1) (x + 1)
    rw [← pow_succ']
    have h1 := aux_le_lem_2391 (j + 1) (by omega) x
    have h2 : 1 ≤ aux_sym_8097 (j + 1) x := by
      have := @Nat.one_le_two_pow (aux_sym_8097 j x)
      rwa [← aux_eq_lem_9961] at this
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem aux_le_lem_6694 (j : ℕ) (hj : 2 ≤ j) (x : ℕ) : aux_sym_8097 j x ^ 2 ≤ aux_sym_8097 j (x + 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [aux_eq_lem_9961, aux_eq_lem_9961, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by have := aux_le_lem_2391 i (by omega) x; omega)

theorem aux_le_lem_3596 (j : ℕ) (hj : 2 ≤ j) {x y z : ℕ} (hy : y ≤ aux_sym_8097 j x) (hz : z ≤ aux_sym_8097 j x) :
    y * z ≤ aux_sym_8097 j (x + 1) :=
  (Nat.mul_le_mul hy hz).trans ((sq _).symm.le.trans (aux_le_lem_6694 j hj x))

private theorem aux_le_lem_10381 (d n u g : ℕ) (hu : u = aux_sym_8097 3 (3 * 10 ^ 8 * (n + 1) ^ 2 + d)) (hg : g = 2000 * u ^ 5) :
    2 ^ (u + 2) ^ 3 * (10 * 2 ^ (aux_sym_8097 5 (10 ^ 8 * (g + 1) ^ 3) + 2) ^ g) ^ (10 * (n + 1)) ≤
      aux_sym_8097 9 (10 ^ 9 * (n + 1) ^ 2 + d) := by
  obtain ⟨a, ha⟩ : ∃ a, a = 3 * 10 ^ 8 * (n + 1) ^ 2 + d := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = aux_sym_8097 5 (10 ^ 8 * (g + 1) ^ 3) := ⟨_, rfl⟩
  rw [← ha] at hu
  rw [← hE]
  have ha' : a = 300000000 * (n + 1) ^ 2 + d := by rw [ha]; norm_num
  have hn : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hna : 10 * (n + 1) ≤ a := by omega
  have h_step_41109 : (10 : ℕ) ^ 9 = 1000000000 := by norm_num
  refine le_trans ?_ (aux_lem_28060 9 (show a + 10 ≤ 10 ^ 9 * (n + 1) ^ 2 + d by rw [h_step_41109]; omega))
  have h_step_17156 : aux_sym_8097 3 1 = 16 := rfl
  have h_step_54343 : 16 ≤ u := by rw [hu, ← h_step_17156]; exact aux_lem_28060 3 (by omega)
  have h_step_29568 : ∀ y x, y ≤ aux_sym_8097 3 x → y ^ 2 ≤ aux_sym_8097 3 (x + 1) := fun y x h =>
    (Nat.pow_le_pow_left h 2).trans (aux_le_lem_6694 3 (by norm_num) x)
  have hu2 : u + 2 ≤ aux_sym_8097 3 (a + 1) := by
    have := aux_le_lem_2391 3 (by norm_num) a
    rw [← hu] at this; omega
  have hc3 : (u + 2) ^ 3 ≤ aux_sym_8097 3 (a + 3) := by
    have h4 : ((u + 2) ^ 2) ^ 2 ≤ aux_sym_8097 3 (a + 3) := h_step_29568 _ _ (h_step_29568 _ _ hu2)
    calc (u + 2) ^ 3 ≤ ((u + 2) ^ 2) ^ 2 := by
          rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ aux_sym_8097 3 (a + 3) := h4
  have h_step_52225 : g + 1 ≤ aux_sym_8097 3 (a + 3) := by
    have h1 : 4096 ≤ u ^ 3 := (by norm_num : 4096 = 16 ^ 3).le.trans (Nat.pow_le_pow_left h_step_54343 3)
    have h2 : 1 ≤ u ^ 5 := Nat.one_le_pow _ _ (by omega)
    have h3 : 4096 * u ^ 5 ≤ u ^ 3 * u ^ 5 := Nat.mul_le_mul_right _ h1
    have h4 : ((u ^ 2) ^ 2) ^ 2 ≤ aux_sym_8097 3 (a + 3) := h_step_29568 _ _ (h_step_29568 _ _ (h_step_29568 _ _ hu.le))
    have h5 : u ^ 3 * u ^ 5 = ((u ^ 2) ^ 2) ^ 2 := by ring
    rw [hg]; omega
  have hV : 10 ^ 8 * (g + 1) ^ 3 ≤ aux_sym_8097 3 (a + 5) := by
    have h1 : 10 ^ 8 ≤ g + 1 := by
      have : 16 ^ 5 ≤ u ^ 5 := Nat.pow_le_pow_left h_step_54343 5
      have h_step_21636 : (10 : ℕ) ^ 8 = 100000000 := by norm_num
      have h_step_6064 : (16 : ℕ) ^ 5 = 1048576 := by norm_num
      rw [h_step_21636, hg]; omega
    have h2 : 10 ^ 8 * (g + 1) ^ 3 ≤ ((g + 1) ^ 2) ^ 2 :=
      calc 10 ^ 8 * (g + 1) ^ 3 ≤ (g + 1) * (g + 1) ^ 3 := Nat.mul_le_mul_right _ h1
        _ = ((g + 1) ^ 2) ^ 2 := by ring
    exact h2.trans (h_step_29568 _ _ (h_step_29568 _ _ h_step_52225))
  have h_step_53876 : E ≤ aux_sym_8097 8 (a + 5) := by
    have := aux_lem_29836 5 3 (a + 5)
    rw [hE]; exact (aux_lem_28060 5 hV).trans this.ge
  have aux_sym_2947 : E + 2 ≤ aux_sym_8097 8 (a + 6) := by
    have h1 : 2 * aux_sym_8097 8 (a + 5) ≤ aux_sym_8097 8 (a + 6) := aux_le_lem_2391 8 (by norm_num) (a + 5)
    have h2 : 2 ≤ aux_sym_8097 8 (a + 5) := (by omega : 2 ≤ a + 5).trans (aux_le_lem_8039 8 _)
    omega
  have h_step_32644 : g ≤ aux_sym_8097 7 (a + 6) := by
    have := aux_le_lem_1455 (show 3 ≤ 7 by norm_num) (show a + 3 ≤ a + 6 by omega)
    omega
  have h_step_6029 : (E + 2) ^ g ≤ aux_sym_8097 8 (a + 7) :=
    calc (E + 2) ^ g ≤ aux_sym_8097 8 (a + 6) ^ g := Nat.pow_le_pow_left aux_sym_2947 g
      _ = 2 ^ (aux_sym_8097 7 (a + 6) * g) := by rw [show aux_sym_8097 8 (a + 6) = 2 ^ aux_sym_8097 7 (a + 6) from rfl, ← pow_mul]
      _ ≤ 2 ^ aux_sym_8097 7 (a + 7) := Nat.pow_le_pow_right (by norm_num) (aux_le_lem_3596 7 (by norm_num) le_rfl h_step_32644)
      _ = aux_sym_8097 8 (a + 7) := rfl
  have hR : 2 ^ (E + 2) ^ g ≤ aux_sym_8097 9 (a + 7) := Nat.pow_le_pow_right (by norm_num) h_step_6029
  have h_step_42554 : 10 * 2 ^ (E + 2) ^ g ≤ aux_sym_8097 9 (a + 8) :=
    aux_le_lem_3596 9 (by norm_num) ((by omega : 10 ≤ a + 7).trans (aux_le_lem_8039 9 _)) hR
  have aux_sym_5406 : (10 * 2 ^ (E + 2) ^ g) ^ (10 * (n + 1)) ≤ aux_sym_8097 9 (a + 9) :=
    calc (10 * 2 ^ (E + 2) ^ g) ^ (10 * (n + 1)) ≤ aux_sym_8097 9 (a + 8) ^ (10 * (n + 1)) := Nat.pow_le_pow_left h_step_42554 _
      _ = 2 ^ (aux_sym_8097 8 (a + 8) * (10 * (n + 1))) := by
          rw [show aux_sym_8097 9 (a + 8) = 2 ^ aux_sym_8097 8 (a + 8) from rfl, ← pow_mul]
      _ ≤ 2 ^ aux_sym_8097 8 (a + 9) := Nat.pow_le_pow_right (by norm_num)
          (aux_le_lem_3596 8 (by norm_num) le_rfl (hna.trans ((by omega : a ≤ a + 8).trans (aux_le_lem_8039 8 _))))
      _ = aux_sym_8097 9 (a + 9) := rfl
  have h_step_35130 : 2 ^ (u + 2) ^ 3 ≤ aux_sym_8097 9 (a + 9) :=
    (Nat.pow_le_pow_right (by norm_num) hc3).trans (aux_le_lem_1455 (show 4 ≤ 9 by norm_num) (by omega))
  exact aux_le_lem_3596 9 (by norm_num) h_step_35130 aux_sym_5406

private theorem aux_lem_3503 (h d n : ℕ) (hh : 2 ≤ h) :
    (2 * aux_sym_8097 9 (10 ^ 9 * (h ^ 2 * (n + 1) - 1 + 1) ^ 2 + d)) ^ h ≤
      aux_sym_8097 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1) := by
  have hpos : 0 < h ^ 2 * (n + 1) := Nat.mul_pos (pow_pos (by omega) 2) (Nat.succ_pos n)
  rw [Nat.sub_add_cancel hpos, show 10 ^ 9 * (h ^ 2 * (n + 1)) ^ 2 + d = 10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d by ring]
  obtain ⟨c, hc⟩ : ∃ c, c = 10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d := ⟨_, rfl⟩
  rw [← hc]
  have h_step_15177 : h + 1 ≤ c := by
    have h1 : h ^ 4 ≤ h ^ 4 * (n + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : h ≤ h ^ 4 := Nat.le_self_pow (by norm_num) h
    rw [hc]; nlinarith
  have h_step_36435 : h + 1 ≤ aux_sym_8097 8 c := h_step_15177.trans (aux_le_lem_8039 8 c)
  rw [show aux_sym_8097 9 c = 2 ^ aux_sym_8097 8 c from rfl, show aux_sym_8097 9 (c + 1) = 2 ^ aux_sym_8097 8 (c + 1) from rfl, ← pow_succ',
    ← pow_mul]
  refine (Nat.pow_le_pow_right (by norm_num) ?_).trans
    (Nat.pow_le_pow_right (by norm_num) (aux_le_lem_6694 8 (by norm_num) c))
  nlinarith [Nat.mul_le_mul_left (aux_sym_8097 8 c) h_step_36435]

theorem aux_lem_25259 : AuxNs6835 :=
  ⟨fun j _ _ h => aux_lem_28060 j h, aux_le_lem_8039, aux_le_lem_10381, aux_lem_3503⟩

end AuxNs3019.AuxNs6261.AuxNs2861

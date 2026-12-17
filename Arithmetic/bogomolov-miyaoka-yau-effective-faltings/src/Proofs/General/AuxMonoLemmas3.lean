import Proofs.General.AuxLemmas707

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93.AuxNs3288

theorem aux_lem_9357 : Monotone ex := by
  intro a b h
  unfold ex
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_le_lem_8331 (n : ℕ) : (n + 2) ^ 2 ≤ ex n := by
  unfold ex
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_le_lem_2192 (n : ℕ) : 2 * n + 1 ≤ ex n := by
  have := aux_le_lem_8331 n
  nlinarith

theorem aux_mono_lem_151 (g : ℕ) : Monotone fun k => ex^[k] g := by
  refine monotone_nat_of_le_succ fun k => ?_
  simp only [Function.iterate_succ_apply']
  have := aux_le_lem_2192 (ex^[k] g)
  omega

def aux_sym_11029 (g : ℕ) : ℕ := 8 * ex (ex (ex^[20 * (9 * g + 3)] g))

theorem aux_le_lem_8140 (g : ℕ) : (4 * g + 2) ^ 2 ≤ ex^[20 * (9 * g + 3)] g := by
  have h1 : 4 * g + 2 ≤ ex g := by
    have := aux_le_lem_8331 g
    nlinarith
  have h2 : (4 * g + 2) ^ 2 ≤ ex^[2] g := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    calc (4 * g + 2) ^ 2 ≤ (ex g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ ex (ex g) := aux_le_lem_8331 _
  exact h2.trans (aux_mono_lem_151 g (show 2 ≤ 20 * (9 * g + 3) by omega))

theorem aux_le_lem_10178 (g : ℕ) : ex (ex (4 * g)) ≤ aux_sym_11029 g := by
  have h : 4 * g ≤ ex^[20 * (9 * g + 3)] g := by
    have := aux_le_lem_8140 g
    nlinarith
  unfold aux_sym_11029
  have := aux_lem_9357 (aux_lem_9357 h)
  omega

theorem aux_le_lem_5565 {m : ℕ} (hm : 2 ≤ m) : 8 * (m + 1) ^ 2 ≤ ex m := by
  unfold ex
  have h1 : (m + 2) ^ 4 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 16 ≤ (m + 2) ^ 2 := by nlinarith
  have h3 : (m + 2) ^ 4 = (m + 2) ^ 2 * (m + 2) ^ 2 := by ring
  nlinarith

theorem aux_eq_lem_16361 (g k : ℕ) : ex^[k + 1] g = ex (ex^[k] g) :=
  Function.iterate_succ_apply' ex k g

theorem aux_le_lem_5398 (n : ℕ) : 2 ≤ ex n := by
  unfold ex
  calc 2 ≤ n + 2 := by omega
    _ ≤ (n + 2) ^ (n + 2) := Nat.le_self_pow (by omega) _

theorem aux_le_lem_5558 (n : ℕ) : n.factorial ≤ ex n := by
  unfold ex
  calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (n + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_le_lem_1713 {g : ℕ} (hg : 0 < g) : 20 * (9 * g + 3) + 5 ≤ ex^[9] g := by
  have h1 : 2 * g + 1 ≤ ex^[1] g := by
    rw [aux_eq_lem_16361]; exact aux_le_lem_2192 g
  have h2 : 8 * (ex^[1] g + 1) ^ 2 ≤ ex^[2] g := by
    rw [aux_eq_lem_16361 g 1]; exact aux_le_lem_5565 (by omega)
  have h3 : 8 * (ex^[2] g + 1) ^ 2 ≤ ex^[3] g := by
    rw [aux_eq_lem_16361 g 2]; exact aux_le_lem_5565 (by nlinarith)
  have h_step_256 : ex^[3] g ≤ ex^[9] g := aux_mono_lem_151 g (by norm_num)
  nlinarith

theorem aux_le_lem_8124 {g k : ℕ} (hg : 0 < g) (hk : k ≤ 20 * (9 * g + 3) + 5) : ex^[k] g ≤ aux_decl_751 g := by
  unfold aux_decl_751
  exact aux_mono_lem_151 g (hk.trans (aux_le_lem_1713 hg))

theorem aux_le_lem_10588 (g : ℕ) :
    2 * aux_sym_11029 g + 1 ≤ ex^[20 * (9 * g + 3) + 3] g := by
  unfold aux_sym_11029
  have e2 : ex (ex (ex^[20 * (9 * g + 3)] g)) = ex^[20 * (9 * g + 3) + 2] g := by
    rw [aux_eq_lem_16361, aux_eq_lem_16361]
  rw [e2, aux_eq_lem_16361 g (20 * (9 * g + 3) + 2)]
  have hm : 2 ≤ ex^[20 * (9 * g + 3) + 2] g := by
    rw [aux_eq_lem_16361 g (20 * (9 * g + 3) + 1)]; exact aux_le_lem_5398 _
  have := aux_le_lem_5565 hm
  nlinarith

theorem aux_le_lem_410 {g : ℕ} (hg : 0 < g) :
    5 * ((4 * g + 2) ^ 2 * (2 * aux_sym_11029 g + 1)) ≤ aux_decl_751 g := by
  set m := ex^[20 * (9 * g + 3) + 3] g with hm
  have hB := aux_le_lem_10588 g
  have hsq : (4 * g + 2) ^ 2 ≤ m :=
    (aux_le_lem_8140 g).trans (aux_mono_lem_151 g (by omega))
  have aux_sym_3668 : 2 ≤ m := by rw [hm]; exact aux_eq_lem_16361 g _ ▸ aux_le_lem_5398 _
  have aux_sym_5024 : 8 * (m + 1) ^ 2 ≤ ex^[20 * (9 * g + 3) + 4] g := by
    rw [aux_eq_lem_16361]; exact aux_le_lem_5565 aux_sym_3668
  have aux_sym_8200 : (4 * g + 2) ^ 2 * (2 * aux_sym_11029 g + 1) ≤ m * m := Nat.mul_le_mul hsq hB
  calc 5 * ((4 * g + 2) ^ 2 * (2 * aux_sym_11029 g + 1)) ≤ 8 * (m + 1) ^ 2 := by nlinarith
    _ ≤ ex^[20 * (9 * g + 3) + 4] g := aux_sym_5024
    _ ≤ aux_decl_751 g := aux_le_lem_8124 hg (by omega)

theorem aux_le_lem_7955 {g : ℕ} (hg : 0 < g) : (ex (aux_sym_11029 g) + 2) * (small g + 1) ≤ aux_decl_751 g := by
  have aux_sym_4104 := aux_le_lem_10588 g
  set k := 20 * (9 * g + 3) with hk
  have hB : aux_sym_11029 g ≤ ex^[k + 3] g := by omega
  have h_step_10121 : ex (aux_sym_11029 g) ≤ ex^[k + 4] g := by
    rw [aux_eq_lem_16361]; exact aux_lem_9357 hB
  have hs0 : 2 ≤ ex^[k] g := by
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hk', aux_eq_lem_16361]; exact aux_le_lem_5398 _
  have hsq : (4 * g + 2) ^ 2 ≤ ex^[k] g := aux_le_lem_8140 g
  have h4 : (4 * g + 2) ^ 4 ≤ ex^[k + 1] g := by
    rw [aux_eq_lem_16361]
    have := aux_le_lem_5565 hs0
    have e : (4 * g + 2) ^ 4 = (4 * g + 2) ^ 2 * (4 * g + 2) ^ 2 := by ring
    have := Nat.mul_le_mul hsq hsq
    nlinarith
  have h_step_41736 : small g ≤ ex^[k + 4] g := by
    unfold small
    calc ((4 * g + 2) ^ 4).factorial ≤ ex ((4 * g + 2) ^ 4) := aux_le_lem_5558 _
      _ ≤ ex (ex^[k + 1] g) := aux_lem_9357 h4
      _ = ex^[k + 2] g := (aux_eq_lem_16361 g (k + 1)).symm
      _ ≤ ex^[k + 4] g := aux_mono_lem_151 g (by omega)
  set m := ex^[k + 4] g with hm
  have aux_sym_3668 : 2 ≤ m := by rw [hm]; exact aux_eq_lem_16361 g _ ▸ aux_le_lem_5398 _
  have aux_sym_5024 : 8 * (m + 1) ^ 2 ≤ ex^[k + 5] g := by
    rw [aux_eq_lem_16361]; exact aux_le_lem_5565 aux_sym_3668
  have aux_sym_8200 : (ex (aux_sym_11029 g) + 2) * (small g + 1) ≤ (m + 2) * (m + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  calc (ex (aux_sym_11029 g) + 2) * (small g + 1) ≤ 8 * (m + 1) ^ 2 := by nlinarith
    _ ≤ ex^[k + 5] g := aux_sym_5024
    _ ≤ aux_decl_751 g := aux_le_lem_8124 hg (by omega)

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93.AuxNs3288

import Proofs.General.AuxLemmas707

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93.AuxNs2928

private theorem aux_le_lem_5260 (s : ℕ) : s + 2 ≤ ex s := by
  unfold ex
  exact Nat.le_self_pow (by omega) _

private theorem aux_mono_lem_73 : Monotone ex := by
  intro s s' h
  unfold ex
  calc (s + 2) ^ (s + 2) ≤ (s' + 2) ^ (s + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (s' + 2) ^ (s' + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_le_lem_5421 {m n : ℕ} (h : m ≤ n) (s : ℕ) : ex^[m] s ≤ ex^[n] s := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (by have := aux_le_lem_5260 (ex^[n] s); omega)

theorem aux_lem_192 (n : ℕ) {s s' : ℕ} (h : s ≤ s') : ex^[n] s ≤ ex^[n] s' :=
  aux_mono_lem_73.iterate n h

theorem aux_le_lem_3385 {a b n s : ℕ} (ha : a ≤ ex^[n] s) (hb : b ≤ ex^[n] s) : a ^ b ≤ ex^[n + 1] s := by
  rw [Function.iterate_succ_apply']
  unfold ex
  calc a ^ b ≤ (ex^[n] s + 2) ^ b := Nat.pow_le_pow_left (by omega) _
    _ ≤ (ex^[n] s + 2) ^ (ex^[n] s + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_le_lem_9758 {a b n s : ℕ} (ha : a ≤ ex^[n] s) (hb : b ≤ ex^[n] s) : a * b ≤ ex^[n + 1] s := by
  rw [Function.iterate_succ_apply']
  unfold ex
  set x := ex^[n] s
  calc a * b ≤ (x + 2) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_le_lem_5717 (g : ℕ) : small g ≤ ex^[5] g := by
  have h1 : 4 * g + 2 ≤ ex^[1] g := by
    show 4 * g + 2 ≤ ex g
    unfold ex
    calc 4 * g + 2 ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := aux_le_lem_9758 h1 h1
  have h3 := aux_le_lem_9758 h2 h2
  have h4 : (4 * g + 2) ^ 4 ≤ ex^[3] g := by
    calc (4 * g + 2) ^ 4 = (4 * g + 2) * (4 * g + 2) * ((4 * g + 2) * (4 * g + 2)) := by ring
      _ ≤ _ := h3
  have h5 := aux_le_lem_3385 h4 h4
  unfold small
  exact (Nat.factorial_le_pow _).trans (h5.trans (aux_le_lem_5421 (by omega) g))

theorem aux_le_lem_4630 {g : ℕ} (hg : 0 < g) : 10000 * g ^ 4 ≤ ex^[3] g := by
  have h1 : 10 * g ≤ ex^[1] g := by
    show 10 * g ≤ ex g
    unfold ex
    calc 10 * g ≤ (g + 2) ^ 3 := by
          have e : (g + 2) ^ 3 = g ^ 3 + 6 * g ^ 2 + 12 * g + 8 := by ring
          omega
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := aux_le_lem_9758 h1 h1
  have h3 := aux_le_lem_9758 h2 h2
  calc 10000 * g ^ 4 = 10 * g * (10 * g) * (10 * g * (10 * g)) := by ring
    _ ≤ _ := h3

theorem aux_le_lem_3260 {g n : ℕ} (hg : 0 < g) (hn : n ≤ 10000 * g ^ 4) : ex^[n] g ≤ aux_decl_751 g := by
  unfold aux_decl_751
  exact aux_le_lem_5421 (hn.trans ((aux_le_lem_4630 hg).trans (aux_le_lem_5421 (by omega) g))) g

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93.AuxNs2928

module

public import Proofs.WittVector.WittNumberFieldMvpoly14

@[expose] public section

namespace aux_sym_5167.V.AuxNs391

private lemma aux_le_lem_1571 (n : ℕ) : 2 * (n + 7) ≤ 2 ^ (n + 6) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 6 = n + 6 + 1 by omega, pow_succ]
    have : 1 ≤ 2 ^ (n + 6) := Nat.one_le_two_pow
    omega

private lemma aux_le_lem_1727 {c E : ℕ} (hc : 2 ≤ c) (hE : 7 ≤ E) : 2 * c * E ≤ c ^ E := by
  obtain ⟨n, rfl⟩ : ∃ n, E = n + 7 := ⟨E - 7, by omega⟩
  have h1 : 2 ^ (n + 6) ≤ c ^ (n + 6) := Nat.pow_le_pow_left hc _
  have h2 := aux_le_lem_1571 n
  calc 2 * c * (n + 7) = c * (2 * (n + 7)) := by ring
    _ ≤ c * c ^ (n + 6) := Nat.mul_le_mul_left _ (h2.trans h1)
    _ = c ^ (n + 7) := by ring

private lemma aux_le_lem_7569 {y c m E : ℕ} (hy : 2 ≤ y) (hc : 2 ≤ c) (hm : m ≤ c) (hE : 7 ≤ E) :
    (y ^ m * c) ^ E ≤ y ^ c ^ E := by
  have hy1 : 1 ≤ y := by omega
  have h_step_52055 : c ≤ y ^ c := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hy c)
  calc (y ^ m * c) ^ E = y ^ (m * E) * c ^ E := by rw [mul_pow, pow_mul]
    _ ≤ y ^ (c * E) * (y ^ c) ^ E :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hy1 (Nat.mul_le_mul_right _ hm))
          (Nat.pow_le_pow_left h_step_52055 E)
    _ = y ^ (2 * c * E) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ y ^ c ^ E := Nat.pow_le_pow_right hy1 (aux_le_lem_1727 hc hE)

private lemma aux_mono_lem_152 (a : ℕ) : Monotone (aux_sym_6031 a) := fun _ _ h =>
  Nat.pow_le_pow_left (by omega) _

private lemma aux_le_lem_5262 (a : ℕ) : 7 ≤ (a + 10) ^ 2 :=
  (by norm_num : 7 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)

private lemma aux_le_lem_2320 (a i b : ℕ) : 1 ≤ (aux_sym_6031 a)^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact Nat.one_le_pow _ _ (by omega)

private lemma aux_le_lem_10169 (a b Q : ℕ) : aux_sym_6031 a (b + Q) ≤ (Q + 2) ^ aux_sym_6031 a b := by
  unfold aux_sym_6031
  have hle : a + (b + Q) + 2 ≤ (Q + 2) ^ 1 * (a + b + 2) := by rw [pow_one]; nlinarith
  exact (Nat.pow_le_pow_left hle _).trans
    (aux_le_lem_7569 (by omega) (by omega) (by omega) (aux_le_lem_5262 a))

private lemma aux_le_lem_671 (a : ℕ) {x y M : ℕ} (hy : 2 ≤ y) (hM : 1 ≤ M) (hx : x ≤ y ^ M) :
    aux_sym_6031 a x ≤ y ^ aux_sym_6031 a M := by
  have h_step_9341 : 2 ≤ y ^ M := hy.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ y) hM)
  have hle : a + y ^ M + 2 ≤ y ^ M * (a + M + 2) := by nlinarith
  calc aux_sym_6031 a x ≤ aux_sym_6031 a (y ^ M) := aux_mono_lem_152 a hx
    _ = (a + y ^ M + 2) ^ (a + 10) ^ 2 := rfl
    _ ≤ (y ^ M * (a + M + 2)) ^ (a + 10) ^ 2 := Nat.pow_le_pow_left hle _
    _ ≤ y ^ aux_sym_6031 a M := aux_le_lem_7569 hy (by omega) (by omega) (aux_le_lem_5262 a)

theorem aux_lem_17180 : auxDef_4221 := by
  intro a i b Q
  induction i with
  | zero => simpa using aux_le_lem_10169 a b Q
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (aux_sym_6031 a) (i + 1) b]
    exact aux_le_lem_671 a (by omega) (aux_le_lem_2320 a i b) ih

end aux_sym_5167.V.AuxNs391

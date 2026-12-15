import Proofs.WittSubspace.WittSubspaceNs138RationalMvpolyPoly66

section

namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138

private lemma abs_le_lem_356 (n : ℕ) : 2 * (n + 7) ≤ 2 ^ (n + 6) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 6 = n + 6 + 1 by omega, pow_succ]
    have : 1 ≤ 2 ^ (n + 6) := Nat.one_le_two_pow
    omega

private lemma core_arithmetic_exists_lem_234 {c E : ℕ} (hc : 2 ≤ c) (hE : 7 ≤ E) : 2 * c * E ≤ c ^ E := by
  obtain ⟨n, rfl⟩ : ∃ n, E = n + 7 := ⟨E - 7, by omega⟩
  have h1 : 2 ^ (n + 6) ≤ c ^ (n + 6) := Nat.pow_le_pow_left hc _
  have h2 := abs_le_lem_356 n
  calc 2 * c * (n + 7) = c * (2 * (n + 7)) := by ring
    _ ≤ c * c ^ (n + 6) := Nat.mul_le_mul_left _ (h2.trans h1)
    _ = c ^ (n + 7) := by ring

private lemma polynomial_rings_le_lem_1388 {y c m E : ℕ} (hy : 2 ≤ y) (hc : 2 ≤ c) (hm : m ≤ c) (hE : 7 ≤ E) :
    (y ^ m * c) ^ E ≤ y ^ c ^ E := by
  have hy1 : 1 ≤ y := by omega
  have h_mem_hyp_4048 : c ≤ y ^ c := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hy c)
  calc (y ^ m * c) ^ E = y ^ (m * E) * c ^ E := by rw [mul_pow, pow_mul]
    _ ≤ y ^ (c * E) * (y ^ c) ^ E :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hy1 (Nat.mul_le_mul_right _ hm))
          (Nat.pow_le_pow_left h_mem_hyp_4048 E)
    _ = y ^ (2 * c * E) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ y ^ c ^ E := Nat.pow_le_pow_right hy1 (core_arithmetic_exists_lem_234 hc hE)

private lemma mono_abs_le_lem_32 (a : ℕ) : Monotone (coreArithmeticDef_1626 a) := fun _ _ h =>
  Nat.pow_le_pow_left (by omega) _

private lemma core_arithmetic_le_lem_3440 (a : ℕ) : 7 ≤ (a + 10) ^ 2 :=
  (by norm_num : 7 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)

private lemma core_arithmetic_le_lem_1574 (a i b : ℕ) : 1 ≤ (coreArithmeticDef_1626 a)^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact Nat.one_le_pow _ _ (by omega)

private lemma core_arithmetic_le_lem_6480 (a b Q : ℕ) : coreArithmeticDef_1626 a (b + Q) ≤ (Q + 2) ^ coreArithmeticDef_1626 a b := by
  unfold coreArithmeticDef_1626
  have hle : a + (b + Q) + 2 ≤ (Q + 2) ^ 1 * (a + b + 2) := by rw [pow_one]; nlinarith
  exact (Nat.pow_le_pow_left hle _).trans
    (polynomial_rings_le_lem_1388 (by omega) (by omega) (by omega) (core_arithmetic_le_lem_3440 a))

private lemma core_arithmetic_le_lem_510 (a : ℕ) {x y M : ℕ} (hy : 2 ≤ y) (hM : 1 ≤ M) (hx : x ≤ y ^ M) :
    coreArithmeticDef_1626 a x ≤ y ^ coreArithmeticDef_1626 a M := by
  have h_step_hyp_10622 : 2 ≤ y ^ M := hy.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ y) hM)
  have hle : a + y ^ M + 2 ≤ y ^ M * (a + M + 2) := by nlinarith
  calc coreArithmeticDef_1626 a x ≤ coreArithmeticDef_1626 a (y ^ M) := mono_abs_le_lem_32 a hx
    _ = (a + y ^ M + 2) ^ (a + 10) ^ 2 := rfl
    _ ≤ (y ^ M * (a + M + 2)) ^ (a + 10) ^ 2 := Nat.pow_le_pow_left hle _
    _ ≤ y ^ coreArithmeticDef_1626 a M := polynomial_rings_le_lem_1388 hy (by omega) (by omega) (core_arithmetic_le_lem_3440 a)

theorem abs_eq_lem_794 : IsWittSubspaceLePred74 := by
  intro a i b Q
  induction i with
  | zero => simpa using core_arithmetic_le_lem_6480 a b Q
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (coreArithmeticDef_1626 a) (i + 1) b]
    exact core_arithmetic_le_lem_510 a (by omega) (core_arithmetic_le_lem_1574 a i b) ih

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138

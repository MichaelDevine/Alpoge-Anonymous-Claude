module
public import Proofs.ZMod.ZmodPrimeLog4

@[expose] public section

namespace aux_sym_5167.AuxNs3164

namespace AuxNs2011

private lemma sqrt_eq_lem : ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + Real.sqrt 5) / 2 + 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  nlinarith [h]

private lemma sqrt_le_lem_23 : 1 ≤ (1 + Real.sqrt 5) / 2 := by
  nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

private lemma sqrt_le_lem_98 : (1 + Real.sqrt 5) / 2 ≤ 2 := by
  have h : Real.sqrt 5 ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  linarith

private lemma sqrt_le_lem_12 (n : ℕ) :
    (Nat.fib (n + 1) : ℝ) ≤ ((1 + Real.sqrt 5) / 2) ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp
    | 1, _ => simpa using sqrt_le_lem_23
    | k + 2, ih =>
      have h0 := ih k (by omega)
      have h1 := ih (k + 1) (by omega)
      rw [show k + 2 + 1 = (k + 1) + 2 by ring, Nat.fib_add_two, Nat.cast_add, pow_add,
        sqrt_eq_lem]
      have hpos : 0 ≤ ((1 + Real.sqrt 5) / 2) ^ k := pow_nonneg (by linarith [sqrt_le_lem_23]) k
      rw [pow_succ] at h1
      nlinarith

private lemma sqrt_le_lem_63 (n : ℕ) :
    ((1 + Real.sqrt 5) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp
    | 1, _ =>
      have : Nat.fib 3 = 2 := rfl
      rw [this]
      simpa using sqrt_le_lem_98
    | k + 2, ih =>
      have h0 := ih k (by omega)
      have h1 := ih (k + 1) (by omega)
      rw [show k + 2 + 2 = (k + 2) + 2 by ring, Nat.fib_add_two, Nat.cast_add, pow_add, sqrt_eq_lem]
      rw [pow_succ] at h1
      nlinarith

end AuxNs2011

open AuxNs2011 in
theorem aux_lem_25592 : AuxNs2011 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · rcases m with _ | k
    · have := sqrt_le_lem_98
      simp
      linarith
    · have hk := sqrt_le_lem_63 k
      have hsq : ((1 + Real.sqrt 5) / 2) ^ 2 ≤ 3 := by
        rw [sqrt_eq_lem]
        linarith [sqrt_le_lem_98]
      have hpos : 0 ≤ ((1 + Real.sqrt 5) / 2) ^ k := pow_nonneg (by linarith [sqrt_le_lem_23]) k
      have hF : (0 : ℝ) ≤ Nat.fib (k + 2) := Nat.cast_nonneg _
      rw [show k + 1 + 1 = k + 2 by ring, pow_add]
      calc ((1 + Real.sqrt 5) / 2) ^ k * ((1 + Real.sqrt 5) / 2) ^ 2
          ≤ Nat.fib (k + 2) * 3 := mul_le_mul hk hsq (by positivity) hF
        _ = 3 * Nat.fib (k + 2) := by ring
  · calc (Nat.fib (m + 1) : ℝ) ≤ ((1 + Real.sqrt 5) / 2) ^ m := sqrt_le_lem_12 m
      _ ≤ ((1 + Real.sqrt 5) / 2) ^ (m + 1) := pow_le_pow_right₀ sqrt_le_lem_23 (by omega)

end aux_sym_5167.AuxNs3164

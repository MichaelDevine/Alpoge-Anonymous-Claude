import Mathlib

namespace AuxNs288

namespace aux_sym_956

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

theorem zmod_complex_of_prime_lem_4 {N : ℕ} [NeZero N] {p k : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) :
    ∑ χ : DirichletCharacter ℂ N, χ ((p ^ k : ℕ) : ZMod N) =
      if ¬ p ∣ N ∧ orderOf (p : ZMod N) ∣ k then (N.totient : ℂ) else 0 := by
  rw [Nat.cast_pow, DirichletCharacter.sum_characters_eq]
  by_cases h_step_13302 : p ∣ N
  · have aux_sym_8036 : ¬ ((p : ZMod N) ^ k = 1) := by
      intro h
      have hu : IsUnit (p : ZMod N) := IsUnit.of_pow_eq_one h (by omega)
      rw [ZMod.isUnit_iff_coprime] at hu
      exact (Nat.Prime.coprime_iff_not_dvd hp).1 hu h_step_13302
    simp [aux_sym_8036, h_step_13302]
  · have hiff : (p : ZMod N) ^ k = 1 ↔ orderOf (p : ZMod N) ∣ k := orderOf_dvd_iff_pow_eq_one.symm
    by_cases h : orderOf (p : ZMod N) ∣ k
    · simp [hiff.2 h, h_step_13302, h]
    · have h' : ¬ ((p : ZMod N) ^ k = 1) := fun e => h (hiff.1 e)
      simp [h', h_step_13302, h]

end aux_sym_956

end AuxNs288

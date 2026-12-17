import Mathlib
import Proofs.Galois.GaloisIntermediateFieldNumberField56
import Proofs.IntermediateField.IntermediateFieldNumberFieldPadicLe6

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3065
open aux_sym_6929 (aux_sym_360)

theorem complex_eq_of_prime_lem_12 {l : ℕ} [Fact l.Prime] (v : aux_sym_360 l) (m : ℕ) (h : ¬ l ∣ m) : v.ν (m : ℂ) = 1 := by
  have e := v.nm (m : ℚ_[l])
  rw [map_natCast] at e
  rw [e]
  exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h)

theorem coprime_complex_lt_of_prime_lem (aux_sym_1194 : aux_sym_6929.auxDef_3310) (p : ℕ) (w : ℂ)
    (hw : ∀ (l : ℕ) [Fact l.Prime] (v : aux_sym_360 l), l ≠ p → v.ν w ≤ 1) :
    ∀ m : ℕ, 0 < m → m.Coprime p → IsIntegral ℤ ((m : ℂ) * w) → IsIntegral ℤ w := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro m0 aux_sym_9701 hm
  by_cases h1 : m = 1
  · subst h1; simpa using hm
  obtain ⟨l, hl, hlm⟩ := Nat.exists_prime_and_dvd h1
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨e, k, hk, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m0.ne' l hl.ne_one
  have lp : l ≠ p := by
    rintro rfl
    have : l ∣ Nat.gcd (l ^ e * k) l := Nat.dvd_gcd hlm dvd_rfl
    rw [aux_sym_9701] at this
    exact hl.ne_one (Nat.dvd_one.1 this)
  have aux_sym_5270 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at m0)
  have e0 : e ≠ 0 := by
    rintro rfl
    simp at hlm
    exact hk hlm
  have hex : ∃ a : ℕ, IsIntegral ℤ ((l : ℂ) ^ a * ((k : ℂ) * w)) :=
    ⟨e, by simpa [mul_assoc] using hm⟩
  classical
  have key : IsIntegral ℤ ((k : ℂ) * w) := by
    rcases h : Nat.find hex with _ | a
    · have := Nat.find_spec hex
      rw [h] at this
      simpa using this
    · have s := Nat.find_spec hex
      rw [h] at s
      have aux_sym_1793 := Nat.find_min hex (show a < Nat.find hex by omega)
      obtain ⟨v, aux_sym_6589⟩ := (aux_sym_1194 l).2.2 _ a _ le_rfl s aux_sym_1793
      have h2 : v.ν ((k : ℂ) * w) ≤ 1 := by
        rw [map_mul, complex_eq_of_prime_lem_12 v k hk, one_mul]
        exact hw l v lp
      have h3 : v.ν ((k : ℂ) * w) ^ (2 * (minpoly ℚ ((k : ℂ) * w)).natDegree) ≤ 1 :=
        pow_le_one₀ (v.ν.nonneg _) h2
      have h4 : (1 : ℝ) < (l : ℝ) ^ (a + 1) :=
        one_lt_pow₀ (by exact_mod_cast hl.one_lt) (Nat.succ_ne_zero a)
      linarith
  have aux_sym_4276 : k < l ^ e * k := by
    have : 1 < l ^ e := Nat.one_lt_pow e0 hl.one_lt
    nlinarith
  exact ih k aux_sym_4276 aux_sym_5270 (Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ rfl) aux_sym_9701) key

theorem aux_decl_964 (aux_sym_1194 : aux_sym_6929.auxDef_3310) : auxDef_663 := by
  intro p z hp hz aux_sym_6589
  obtain ⟨y, aux_sym_3129, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hz).exists_integral_multiple
  have hN : IsIntegral ℤ (((y.natAbs : ℕ) : ℂ) * z) := by
    rcases Int.natAbs_eq y with h | h
    · rw [h] at hy; simpa [zsmul_eq_mul] using hy
    · have : IsIntegral ℤ (-(y • z)) := hy.neg
      rw [h] at this; simpa [zsmul_eq_mul] using this
  have aux_sym_3759 : y.natAbs ≠ 0 := Int.natAbs_ne_zero.2 aux_sym_3129
  obtain ⟨j, m, hmp, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd aux_sym_3759 p hp.ne_one
  rw [hm] at hN
  refine ⟨j, coprime_complex_lt_of_prime_lem aux_sym_1194 p _ ?_ m ?_ ?_ ?_⟩
  · intro l _ v hl
    have lp : ¬ l ∣ p := fun h => hl ((Nat.prime_dvd_prime_iff_eq Fact.out hp).1 h)
    rw [map_mul, map_pow, complex_eq_of_prime_lem_12 v p lp, one_pow, one_mul]
    exact aux_sym_6589 l v hl
  · exact Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hm; exact aux_sym_3759 hm)
  · exact ((Nat.Prime.coprime_iff_not_dvd hp).2 hmp).symm
  · convert hN using 1; push_cast; ring

theorem aux_lem_21571 : auxDef_663 := aux_decl_964 aux_sym_6929.aux_sym_1633.aux_sym_1194

end aux_sym_6671.aux_sym_3065

module
public import Proofs.AbelianHeights.CorollariesAbelianHeights154
public import Proofs.CombinatoricsGraph.CorollariesCombinatoricsGraph220

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma zmod_eq_zero_of_prime_lem_4 (l : ℕ) [Fact l.Prime] (h3 : l % 3 = 1) :
    ∃ a : ZMod l, a ^ 2 - a + 1 = 0 := by
  have h_step_hyp_42088 : 3 ∣ Fintype.card (ZMod l)ˣ := by
    rw [ZMod.card_units]
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 h_step_hyp_42088
  have hu3 : (u : ZMod l) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
  have hu1 : (u : ZMod l) ≠ 1 := by
    intro h
    rw [Units.ext (h.trans Units.val_one.symm), orderOf_one] at hu
    norm_num at hu
  refine ⟨-(u : ZMod l), ?_⟩
  have h : ((u : ZMod l) - 1) * ((u : ZMod l) ^ 2 + u + 1) = 0 := by linear_combination hu3
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (sub_eq_zero.1 h) hu1
  · linear_combination h

private lemma prime_zmod_exists_lem_6 : ∀ a b : ZMod 2, a ^ 2 - a * b + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide

private lemma matrix_linear_eq_of_prime_lem_84 (l : ℕ) (hl : l.Prime) (h3 : l % 3 = 1) :
    ∃ x y : ℤ, x ^ 2 - x * y + y ^ 2 = l := by
  have := Fact.mk hl
  obtain ⟨a, ha⟩ := zmod_eq_zero_of_prime_lem_4 l h3
  set m := Nat.sqrt l with hm
  have hlt : l < (m + 1) * (m + 1) := Nat.lt_succ_sqrt l
  have hle : m * m < l := by
    rcases (Nat.sqrt_le l).lt_or_eq with h | h
    · exact h
    · exact absurd (show (m ^ 2).Prime by rw [sq, h]; exact hl) (Nat.Prime.not_prime_pow le_rfl)
  let f : Fin (m + 1) × Fin (m + 1) → ZMod l := fun z =>
    ((z.1 : ℕ) : ZMod l) - a * ((z.2 : ℕ) : ZMod l)
  obtain ⟨z, z', coeff_ne_zero_of_val_lem, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simp only [ZMod.card, Fintype.card_prod, Fintype.card_fin]; exact hlt)
  have h1 := z.1.isLt
  have h2 := z.2.isLt
  have h_eq_hyp_8490 := z'.1.isLt
  have h2' := z'.2.isLt
  set x : ℤ := ((z.1 : ℕ) : ℤ) - ((z'.1 : ℕ) : ℤ) with hx
  set y : ℤ := ((z.2 : ℕ) : ℤ) - ((z'.2 : ℕ) : ℤ) with hy
  have hxy : (x : ZMod l) = a * y := by
    simp only [f] at hf
    rw [hx, hy]
    push_cast
    linear_combination hf
  have hdvd : (l : ℤ) ∣ x ^ 2 - x * y + y ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hxy]
    linear_combination (y : ZMod l) ^ 2 * ha
  have hx0 : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    exact coeff_ne_zero_of_val_lem (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have hxm : x ≤ m := by omega
  have h_ideal_mem_hyp_8 : -(m : ℤ) ≤ x := by omega
  have h_step_hyp_56996 : y ≤ m := by omega
  have h_mem_hyp_1346 : -(m : ℤ) ≤ y := by omega
  have hmm : (m : ℤ) * m < l := by exact_mod_cast hle
  have val_fld_4070 : 0 < x ^ 2 - x * y + y ^ 2 := by
    rcases hx0 with h | h
    · nlinarith [sq_nonneg (2 * y - x), pow_pos (abs_pos.2 h) 2, sq_abs x]
    · nlinarith [sq_nonneg (2 * x - y), pow_pos (abs_pos.2 h) 2, sq_abs y]
  have prop_fld_854 : x ^ 2 - x * y + y ^ 2 < 3 * l := by
    nlinarith [mul_nonneg (sub_nonneg.2 hxm) (sub_nonneg.2 h_step_hyp_56996),
      mul_nonneg (neg_le_iff_add_nonneg.1 h_ideal_mem_hyp_8) (neg_le_iff_add_nonneg.1 h_mem_hyp_1346),
      mul_nonneg (sub_nonneg.2 hxm) (neg_le_iff_add_nonneg.1 h_ideal_mem_hyp_8),
      mul_nonneg (sub_nonneg.2 h_step_hyp_56996) (neg_le_iff_add_nonneg.1 h_mem_hyp_1346)]
  obtain ⟨k, hk⟩ := hdvd
  have h_ne_zero_hyp_608 : (0 : ℤ) < l := by exact_mod_cast hl.pos
  have core_arithmetic_exists_lem_758 : 0 < k := by nlinarith
  have prop_fld_1940 : k < 3 := by nlinarith
  interval_cases k
  · exact ⟨x, y, by rw [hk, mul_one]⟩
  · exfalso
    have h2 := congrArg (fun n : ℤ => (n : ZMod 2)) hk
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Int.cast_ofNat] at h2
    rw [show (2 : ZMod 2) = 0 from rfl, mul_zero] at h2
    obtain ⟨hx2, hy2⟩ := prime_zmod_exists_lem_6 _ _ h2
    obtain ⟨x', hx'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).1 hx2
    obtain ⟨y', hy'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y 2).1 hy2
    rw [hx', hy'] at hk
    have h4 : (2 : ℤ) * l = 2 * (2 * (x' ^ 2 - x' * y' + y' ^ 2)) := by linear_combination (-1 : ℤ) * hk
    have h_step_hyp_44926 : (2 : ℤ) ∣ l := ⟨_, mul_left_cancel₀ two_ne_zero h4⟩
    have hdl : 2 ∣ l := by exact_mod_cast h_step_hyp_44926
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).1 hdl
    omega

theorem matrix_det_eq_of_prime_lem (c l : ℕ) (hl : l.Prime)
    (polynomial_rings_eq_lem_148 : (c = 0 ∧ l % 3 = 1) ∨ (c ≠ 0 ∧ l % 4 = 1)) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ, A.det = l ∧ CoreArithmeticNs3616 A (abelianHeightsDef_154 c) (abelianHeightsDef_154 c) := by
  rcases polynomial_rings_eq_lem_148 with ⟨rfl, h3⟩ | ⟨hc, h4⟩
  · obtain ⟨x, y, hxy⟩ := matrix_linear_eq_of_prime_lem_84 l hl h3
    refine ⟨!![x - y, -y; y, x], ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_two_of, ← hxy]
      ring
    · rw [Matrix.det_fin_two_of]
      have := hl.pos
      nlinarith
    · rw [combinatorics_graph_iff_lem_172]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_sub, Int.cast_neg]
      linear_combination (-(y : ℂ)) * UpperHalfPlane.ρ_sq
  · have := Fact.mk hl
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := l) (by omega)
    have hI : abelianHeightsDef_154 c = UpperHalfPlane.I := by simp [abelianHeightsDef_154, hc]
    refine ⟨!![(a : ℤ), -b; b, a], ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_two_of, ← hab]
      push_cast
      ring
    · rw [Matrix.det_fin_two_of]
      have := hl.pos
      nlinarith
    · rw [hI]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_natCast, Int.cast_neg,
        UpperHalfPlane.coe_I]
      linear_combination (-(b : ℂ)) * Complex.I_sq

end Corollaries

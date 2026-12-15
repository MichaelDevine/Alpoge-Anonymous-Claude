module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844PrimeLePred102
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844

namespace CoreArithmeticNs2710

open Polynomial

variable (p : ℕ) [Fact p.Prime]

noncomputable abbrev zmodDef_88 : (ZMod p)[X] := X ^ 2 - X - 1

abbrev NatDegStruct26 : Type := AdjoinRoot (zmodDef_88 p)

lemma deg_nat_deg_eq_lem_14 : (zmodDef_88 p).natDegree = 2 := by
  unfold zmodDef_88
  compute_degree!

lemma deg_eq_lem_36 : (zmodDef_88 p).degree = 2 := by
  unfold zmodDef_88
  compute_degree!

lemma core_arithmetic_eq_lem_4912 : (AdjoinRoot.root (zmodDef_88 p)) ^ 2 = AdjoinRoot.root (zmodDef_88 p) + 1 := by
  have h := AdjoinRoot.eval₂_root (zmodDef_88 p)
  simp only [zmodDef_88, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one] at h
  linear_combination h

lemma core_arithmetic_eq_lem_9042 (n : ℕ) : (AdjoinRoot.root (zmodDef_88 p)) ^ (n + 1) =
    (Nat.fib (n + 1) : NatDegStruct26 p) * AdjoinRoot.root (zmodDef_88 p) + Nat.fib n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.fib_add_two, Nat.cast_add]
    linear_combination (Nat.fib (n + 1) : NatDegStruct26 p) * core_arithmetic_eq_lem_4912 p

lemma core_arithmetic_eq_zero_of_zmod_lem_6 (a b : ZMod p)
    (h : AdjoinRoot.of (zmodDef_88 p) a * AdjoinRoot.root (zmodDef_88 p) +
      AdjoinRoot.of (zmodDef_88 p) b = 0) : a = 0 ∧ b = 0 := by
  have artin_galois_eq_lem_782 : AdjoinRoot.mk (zmodDef_88 p) (C a * X + C b) = 0 := by
    simpa [AdjoinRoot.mk_X, AdjoinRoot.mk_C] using h
  rw [AdjoinRoot.mk_eq_zero] at artin_galois_eq_lem_782
  have hq : C a * X + C b = 0 := by
    refine eq_zero_of_dvd_of_degree_lt artin_galois_eq_lem_782 ?_
    rw [deg_eq_lem_36]
    exact lt_of_le_of_lt degree_linear_le (by decide)
  have h0 := congrArg (coeff · 0) hq
  have h1 := congrArg (coeff · 1) hq
  simp at h0 h1
  exact ⟨h1, h0⟩

instance : Nontrivial (NatDegStruct26 p) :=
  AdjoinRoot.nontrivial _ (by rw [deg_eq_lem_36]; decide)

instance : CharP (NatDegStruct26 p) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) (NatDegStruct26 p)).injective p

lemma core_arithmetic_eq_lem_19342 (hp2 : p ≠ 2) :
    2 * (AdjoinRoot.root (zmodDef_88 p)) ^ p =
      1 + 5 ^ (p / 2) * (2 * AdjoinRoot.root (zmodDef_88 p) - 1) := by
  have hp : p.Prime := Fact.out
  have hpk : p = 2 * (p / 2) + 1 := by
    have h2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    omega
  have hs : (2 * AdjoinRoot.root (zmodDef_88 p) - 1) ^ 2 = 5 := by
    linear_combination 4 * core_arithmetic_eq_lem_4912 p
  have mvpoly_poly_submodule_exists_lem_6 : (2 * AdjoinRoot.root (zmodDef_88 p) - 1) ^ p =
      5 ^ (p / 2) * (2 * AdjoinRoot.root (zmodDef_88 p) - 1) := by
    rw [(congrArg _ hpk : _ ^ p = _ ^ (2 * (p / 2) + 1)), pow_succ, pow_mul, hs]
  have h2 : (2 : NatDegStruct26 p) ^ p = 2 := by
    have h := congrArg (AdjoinRoot.of (zmodDef_88 p)) (ZMod.pow_card (2 : ZMod p))
    rwa [map_pow, map_ofNat] at h
  have h_coeff_sum_eq_hyp_2 := add_pow_char (1 : NatDegStruct26 p) (2 * AdjoinRoot.root (zmodDef_88 p) - 1) p
  rw [one_pow, mvpoly_poly_submodule_exists_lem_6, show (1 : NatDegStruct26 p) + (2 * AdjoinRoot.root (zmodDef_88 p) - 1) =
    2 * AdjoinRoot.root (zmodDef_88 p) by ring, mul_pow, h2] at h_coeff_sum_eq_hyp_2
  exact h_coeff_sum_eq_hyp_2

end CoreArithmeticNs2710

open CoreArithmeticNs2710 in
theorem core_arithmetic_eq_lem_5080 : CoreArithmeticNs2710 := by
  intro p hp hp2
  have := Fact.mk hp
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  have h_step_hyp_8690 := core_arithmetic_eq_lem_9042 p q
  rw [← hq] at h_step_hyp_8690
  have matrixLinearDef_1242 := core_arithmetic_eq_zero_of_zmod_lem_6 p (2 * Nat.fib p - 2 * 5 ^ (p / 2))
    (2 * Nat.fib q - 1 + 5 ^ (p / 2)) (by
      simp only [map_sub, map_mul, map_add, map_natCast, map_pow, map_ofNat, map_one]
      linear_combination core_arithmetic_eq_lem_19342 p hp2 - 2 * h_step_hyp_8690)
  have h_ne_zero_hyp_740 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by decide) hdvd
    have := hp.two_le
    omega
  have hA : (Nat.fib p : ZMod p) = 5 ^ (p / 2) :=
    mul_left_cancel₀ h_ne_zero_hyp_740 (by linear_combination matrixLinearDef_1242.1)
  refine ⟨hA, ?_⟩
  have h_step_hyp_26934 : Nat.fib (p + 1) = Nat.fib q + Nat.fib p := by
    rw [hq, Nat.fib_add_two]
  rw [h_step_hyp_26934, Nat.cast_add]
  linear_combination 2 * hA + matrixLinearDef_1242.2

end Arithmetic2.CoreArithmeticNs1844

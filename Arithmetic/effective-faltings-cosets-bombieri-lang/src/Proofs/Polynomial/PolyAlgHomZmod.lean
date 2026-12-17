module
public import Proofs.ZMod.ZmodPrimeLog4
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

namespace aux_sym_5167.AuxNs3164

namespace AuxNs4644

open Polynomial

variable (p : ℕ) [Fact p.Prime]

noncomputable abbrev zmodDef_75 : (ZMod p)[X] := X ^ 2 - X - 1

abbrev auxDef_10255 : Type := AdjoinRoot (zmodDef_75 p)

lemma poly_eq_lem_112 : (zmodDef_75 p).natDegree = 2 := by
  unfold zmodDef_75
  compute_degree!

lemma aux_eq_lem_5546 : (zmodDef_75 p).degree = 2 := by
  unfold zmodDef_75
  compute_degree!

lemma aux_eq_lem_3306 : (AdjoinRoot.root (zmodDef_75 p)) ^ 2 = AdjoinRoot.root (zmodDef_75 p) + 1 := by
  have h := AdjoinRoot.eval₂_root (zmodDef_75 p)
  simp only [zmodDef_75, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one] at h
  linear_combination h

lemma aux_lem_11707 (n : ℕ) : (AdjoinRoot.root (zmodDef_75 p)) ^ (n + 1) =
    (Nat.fib (n + 1) : auxDef_10255 p) * AdjoinRoot.root (zmodDef_75 p) + Nat.fib n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.fib_add_two, Nat.cast_add]
    linear_combination (Nat.fib (n + 1) : auxDef_10255 p) * aux_eq_lem_3306 p

lemma eq_zero_of_zmod_lem_40 (a b : ZMod p)
    (h : AdjoinRoot.of (zmodDef_75 p) a * AdjoinRoot.root (zmodDef_75 p) +
      AdjoinRoot.of (zmodDef_75 p) b = 0) : a = 0 ∧ b = 0 := by
  have aux_sym_1068 : AdjoinRoot.mk (zmodDef_75 p) (C a * X + C b) = 0 := by
    simpa [AdjoinRoot.mk_X, AdjoinRoot.mk_C] using h
  rw [AdjoinRoot.mk_eq_zero] at aux_sym_1068
  have hq : C a * X + C b = 0 := by
    refine eq_zero_of_dvd_of_degree_lt aux_sym_1068 ?_
    rw [aux_eq_lem_5546]
    exact lt_of_le_of_lt degree_linear_le (by decide)
  have h0 := congrArg (coeff · 0) hq
  have h1 := congrArg (coeff · 1) hq
  simp at h0 h1
  exact ⟨h1, h0⟩

instance : Nontrivial (auxDef_10255 p) :=
  AdjoinRoot.nontrivial _ (by rw [aux_eq_lem_5546]; decide)

instance : CharP (auxDef_10255 p) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) (auxDef_10255 p)).injective p

lemma aux_lem_25116 (hp2 : p ≠ 2) :
    2 * (AdjoinRoot.root (zmodDef_75 p)) ^ p =
      1 + 5 ^ (p / 2) * (2 * AdjoinRoot.root (zmodDef_75 p) - 1) := by
  have hp : p.Prime := Fact.out
  have hpk : p = 2 * (p / 2) + 1 := by
    have h2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    omega
  have hs : (2 * AdjoinRoot.root (zmodDef_75 p) - 1) ^ 2 = 5 := by
    linear_combination 4 * aux_eq_lem_3306 p
  have aux_sym_2720 : (2 * AdjoinRoot.root (zmodDef_75 p) - 1) ^ p =
      5 ^ (p / 2) * (2 * AdjoinRoot.root (zmodDef_75 p) - 1) := by
    rw [(congrArg _ hpk : _ ^ p = _ ^ (2 * (p / 2) + 1)), pow_succ, pow_mul, hs]
  have h2 : (2 : auxDef_10255 p) ^ p = 2 := by
    have h := congrArg (AdjoinRoot.of (zmodDef_75 p)) (ZMod.pow_card (2 : ZMod p))
    rwa [map_pow, map_ofNat] at h
  have h_step_34589 := add_pow_char (1 : auxDef_10255 p) (2 * AdjoinRoot.root (zmodDef_75 p) - 1) p
  rw [one_pow, aux_sym_2720, show (1 : auxDef_10255 p) + (2 * AdjoinRoot.root (zmodDef_75 p) - 1) =
    2 * AdjoinRoot.root (zmodDef_75 p) by ring, mul_pow, h2] at h_step_34589
  exact h_step_34589

end AuxNs4644

open AuxNs4644 in
theorem aux_lem_6605 : AuxNs4644 := by
  intro p hp hp2
  have := Fact.mk hp
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  have h_step_7634 := aux_lem_11707 p q
  rw [← hq] at h_step_7634
  have aux_sym_8385 := eq_zero_of_zmod_lem_40 p (2 * Nat.fib p - 2 * 5 ^ (p / 2))
    (2 * Nat.fib q - 1 + 5 ^ (p / 2)) (by
      simp only [map_sub, map_mul, map_add, map_natCast, map_pow, map_ofNat, map_one]
      linear_combination aux_lem_25116 p hp2 - 2 * h_step_7634)
  have h_step_21213 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by decide) hdvd
    have := hp.two_le
    omega
  have hA : (Nat.fib p : ZMod p) = 5 ^ (p / 2) :=
    mul_left_cancel₀ h_step_21213 (by linear_combination aux_sym_8385.1)
  refine ⟨hA, ?_⟩
  have h_step_23817 : Nat.fib (p + 1) = Nat.fib q + Nat.fib p := by
    rw [hq, Nat.fib_add_two]
  rw [h_step_23817, Nat.cast_add]
  linear_combination 2 * hA + aux_sym_8385.2

end aux_sym_5167.AuxNs3164

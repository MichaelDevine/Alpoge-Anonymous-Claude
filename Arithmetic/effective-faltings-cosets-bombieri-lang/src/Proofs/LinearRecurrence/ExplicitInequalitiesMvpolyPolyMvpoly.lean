module
public import Proofs.LinearRecurrence.ExplicitInequalitiesSeparableCoeffNatPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

namespace LinearRecurrenceNs74

open Polynomial AbcStatement

def mvpolyPolyMvpolyDef_250 (k : ℕ) : ℤ[X] := ∏ l ∈ Finset.range k, (X + C ((l : ℤ) + 1))

theorem separable_prod_mem_lem_4 (k : ℕ) : ((mvpolyPolyMvpolyDef_250 k).map (Int.castRingHom ℚ)).Separable := by
  have h : (mvpolyPolyMvpolyDef_250 k).map (Int.castRingHom ℚ) =
      ∏ l ∈ Finset.range k, (X - C (-((l : ℚ) + 1))) := by
    simp [mvpolyPolyMvpolyDef_250, Polynomial.map_prod, sub_eq_add_neg]
  rw [h, Polynomial.separable_prod_X_sub_C_iff']
  intro x _ y _ hxy
  exact_mod_cast (by linarith : (x : ℚ) = y)

theorem poly_nat_deg_prod_mem_lem (k : ℕ) : (mvpolyPolyMvpolyDef_250 k).natDegree = k := by
  rw [mvpolyPolyMvpolyDef_250, Polynomial.natDegree_prod_of_monic _ _ (fun l _ => monic_X_add_C _)]
  rw [Finset.sum_congr rfl fun l _ => natDegree_X_add_C _]
  simp

theorem prod_mem_lem_320 (n k : ℕ) :
    ∏ l ∈ Finset.range k, (n + l + 1) = ∏ m ∈ Finset.Ioc n (n + k), m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, ← add_assoc, Finset.prod_Ioc_succ_top (Nat.le_add_right n k)]

theorem prod_mem_lem_42 (n k : ℕ) :
    (mvpolyPolyMvpolyDef_250 k).eval (n : ℤ) = ((∏ m ∈ Finset.Ioc n (n + k), m : ℕ) : ℤ) := by
  rw [← prod_mem_lem_320, mvpolyPolyMvpolyDef_250, Polynomial.eval_prod]
  push_cast
  simp [add_assoc]

theorem exp_le_lem_430 (m : ℕ) : (1 : ℝ) ≤ (naturalRadical m : ℝ) := by
  have h : 0 < naturalRadical m := by
    unfold naturalRadical
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast h

end LinearRecurrenceNs74

open LinearRecurrenceNs74

theorem linear_recurrence_eq_lem_926 : LinearRecurrenceNs74 := by
  intro hCoeff R hR k hk j n hn
  have h_integral_hyp_2 := exp_le_lem_430 (∏ m ∈ Finset.Ioc n (n + k), m)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  rcases Nat.lt_or_ge k 2 with core_arithmetic_eq_lem_1694 | core_arithmetic_eq_lem_1694
  · have schemes_curves_mem_lem_272 : (k : ℝ) = 1 := by exact_mod_cast (show k = 1 by omega)
    have hle : (n : ℝ) ^ ((k : ℝ)     - 1 - 1 / ((j : ℝ) + 1)) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos hn1
      have : (0 : ℝ) ≤ 1 / ((j : ℝ)   + 1) := by positivity
      linarith
    have h_step_hyp_14068 : (0 : ℝ) ≤ R k (Nat.factorial (k + 1)) j := by positivity
    refine le_trans hle ?_
    nlinarith
  · have core_arithmetic_le_lem_1142 : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hpos : 0 < ∏ m ∈ Finset.Ioc  n (n + k), m :=
      Finset.prod_pos fun m hm => by have := (Finset.mem_Ioc.mp hm).1; omega
    have zmodDef_48 : (mvpolyPolyMvpolyDef_250 k).eval (n : ℤ) ≠ 0 := by
      rw [prod_mem_lem_42]; exact_mod_cast hpos.ne'
    have IsPolyCoeffNatDegLePred6 : 2 ≤ (mvpolyPolyMvpolyDef_250 k).natDegree := by rw [poly_nat_deg_prod_mem_lem]; exact core_arithmetic_eq_lem_1694
    have h := hR (mvpolyPolyMvpolyDef_250 k) (separable_prod_mem_lem_4 k) IsPolyCoeffNatDegLePred6 (Nat.factorial (k + 1))
      (hCoeff k) j n core_arithmetic_le_lem_1142 zmodDef_48
    rw [prod_mem_lem_42, Int.natAbs_natCast, poly_nat_deg_prod_mem_lem] at h
    have habs : |((n : ℤ) : ℝ)| = (n : ℝ) := by simp
    rw [habs] at h
    have hr0 : (0 : ℝ) ≤ (AbcStatement.naturalRadical (∏ m ∈ Finset.Ioc n (n + k), m) : ℝ) := by positivity
    nlinarith

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

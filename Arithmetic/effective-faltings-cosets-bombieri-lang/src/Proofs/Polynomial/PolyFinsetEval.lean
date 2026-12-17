module
public import Proofs.Polynomial.PolyPrimeComputable

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

namespace AuxNs2940

open Polynomial aux_sym_4157

def auxDef_8129 (k : ℕ) : ℤ[X] := ∏ l ∈ Finset.range k, (X + C ((l : ℤ) + 1))

theorem aux_lem_17693 (k : ℕ) : ((auxDef_8129 k).map (Int.castRingHom ℚ)).Separable := by
  have h : (auxDef_8129 k).map (Int.castRingHom ℚ) =
      ∏ l ∈ Finset.range k, (X - C (-((l : ℚ) + 1))) := by
    simp [auxDef_8129, Polynomial.map_prod, sub_eq_add_neg]
  rw [h, Polynomial.separable_prod_X_sub_C_iff']
  intro x _ y _ hxy
  exact_mod_cast (by linarith : (x : ℚ) = y)

theorem poly_eq_lem_64 (k : ℕ) : (auxDef_8129 k).natDegree = k := by
  rw [auxDef_8129, Polynomial.natDegree_prod_of_monic _ _ (fun l _ => monic_X_add_C _)]
  rw [Finset.sum_congr rfl fun l _ => natDegree_X_add_C _]
  simp

theorem finset_prod_eq_lem_21 (n k : ℕ) :
    ∏ l ∈ Finset.range k, (n + l + 1) = ∏ m ∈ Finset.Ioc n (n + k), m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, ← add_assoc, Finset.prod_Ioc_succ_top (Nat.le_add_right n k)]

theorem finset_eval_eq_lem_2 (n k : ℕ) :
    (auxDef_8129 k).eval (n : ℤ) = ((∏ m ∈ Finset.Ioc n (n + k), m : ℕ) : ℤ) := by
  rw [← finset_prod_eq_lem_21, auxDef_8129, Polynomial.eval_prod]
  push_cast
  simp [add_assoc]

theorem aux_le_lem_6782 (m : ℕ) : (1 : ℝ) ≤ (aux_sym_9553 m : ℝ) := by
  have h : 0 < aux_sym_9553 m := by
    unfold aux_sym_9553
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast h

end AuxNs2940

open AuxNs2940

theorem aux_lem_30334 : AuxNs2940 := by
  intro hCoeff R hR k hk j n hn
  have h_step_3470 := aux_le_lem_6782 (∏ m ∈ Finset.Ioc n (n + k), m)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  rcases Nat.lt_or_ge k 2 with aux_sym_969 | aux_sym_969
  · have aux_sym_6640 : (k : ℝ) = 1 := by exact_mod_cast (show k = 1 by omega)
    have hle : (n : ℝ) ^ ((k : ℝ)     - 1 - 1 / ((j : ℝ) + 1)) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos hn1
      have : (0 : ℝ) ≤ 1 / ((j : ℝ)   + 1) := by positivity
      linarith
    have h_step_12408 : (0 : ℝ) ≤ R k (Nat.factorial (k + 1)) j := by positivity
    refine le_trans hle ?_
    nlinarith
  · have aux_sym_1930 : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hpos : 0 < ∏ m ∈ Finset.Ioc  n (n + k), m :=
      Finset.prod_pos fun m hm => by have := (Finset.mem_Ioc.mp hm).1; omega
    have aux_sym_1515 : (auxDef_8129 k).eval (n : ℤ) ≠ 0 := by
      rw [finset_eval_eq_lem_2]; exact_mod_cast hpos.ne'
    have aux_sym_8921 : 2 ≤ (auxDef_8129 k).natDegree := by rw [poly_eq_lem_64]; exact aux_sym_969
    have h := hR (auxDef_8129 k) (aux_lem_17693 k) aux_sym_8921 (Nat.factorial (k + 1))
      (hCoeff k) j n aux_sym_1930 aux_sym_1515
    rw [finset_eval_eq_lem_2, Int.natAbs_natCast, poly_eq_lem_64] at h
    have habs : |((n : ℤ) : ℝ)| = (n : ℝ) := by simp
    rw [habs] at h
    have hr0 : (0 : ℝ) ≤ (aux_sym_4157.aux_sym_9553 (∏ m ∈ Finset.Ioc n (n + k), m) : ℝ) := by positivity
    nlinarith

end aux_sym_5167.AuxNs3164.AuxNs3439

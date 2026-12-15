import Proofs.CoreArithmetic.CoreArithmeticNs2042CmfieldProperties
import Proofs.CoreArithmetic.CoreArithmeticNs3952CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs372CoreArithmeticEq

open Function

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2042
open Arithmetic2.MilnorWood.Order Arithmetic2.MilnorWood.CoreArithmeticNs52

private lemma abs_eq_lem_552 (hW : IsCombinatoricsGraphMemPred) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (v : V) (x : Order.CoreArithmeticNs212 (d + 2)) (h1 : derivDef_8 ε v x = 1) (core_arithmetic_eq_lem_15176 : combinatoricsGraphDef_16 ε v x = v) :
    ∀ n : ℕ, derivDef_8 ε v (x ^ n) = 1 ∧ combinatoricsGraphDef_16 ε v (x ^ n) = v
  | 0 => by simp [(hW d V ε v).2.1, (hW d V ε v).2.2.1]
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := abs_eq_lem_552 hW ε v x h1 core_arithmetic_eq_lem_15176 n
    have hm := ((hW d V ε v).2.2.2.2 (x ^ n)).1 x
    rw [pow_succ, hm.1, hm.2, ih1, ih2, core_arithmetic_eq_lem_15176, h1, mul_one]
    exact ⟨rfl, rfl⟩

private lemma core_arithmetic_eq_lem_21774 (hW : IsCombinatoricsGraphMemPred) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (v : V) (x : Order.CoreArithmeticNs212 (d + 2)) (h1 : derivDef_8 ε v x = 1) (core_arithmetic_eq_lem_15176 : combinatoricsGraphDef_16 ε v x = v)
    (n : ℤ) : derivDef_8 ε v (x ^ n) = 1 ∧ combinatoricsGraphDef_16 ε v (x ^ n) = v := by
  have hm := ((hW d V ε v).2.2.2.2 x).1 x⁻¹
  rw [mul_inv_cancel, core_arithmetic_eq_lem_15176] at hm
  have hd : combinatoricsGraphDef_16 ε v x⁻¹ = v := hm.1.symm.trans (hW d V ε v).2.1
  have hi : derivDef_8 ε v x⁻¹ = 1 := by
    have := hm.2.symm.trans (hW d V ε v).2.2.1
    rwa [h1, one_mul] at this
  cases n with
  | ofNat n => simpa using abs_eq_lem_552 hW ε v x h1 core_arithmetic_eq_lem_15176 n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact abs_eq_lem_552 hW ε v x⁻¹ hi hd (n + 1)

private lemma sum_mem_of_abs_lem_4 (hW : IsCombinatoricsGraphMemPred) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (v : V) :
    ∀ n : ℕ, combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ n) = (fun w => combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 S))^[n] v
  | 0 => by simp [(hW d V ε v).2.1]
  | n + 1 => by
    rw [pow_succ, (((hW d V ε v).2.2.2.2 _).1 _).1, sum_mem_of_abs_lem_4 hW ε S v n, iterate_succ_apply']

private lemma core_arithmetic_eq_of_abs_sum_lem {a : ℕ → ℤ} {p : ℕ} (ha : ∀ j, a (p + j) = a j) :
    ∀ k : ℕ, ∑ j ∈ Finset.range (p * k), a j = k * ∑ j ∈ Finset.range p, a j
  | 0 => by simp
  | k + 1 => by
    have hper : ∀ j, a (p * k + j) = a j := by
      intro j
      induction k with
      | zero => simp
      | succ k ih => rw [mul_add, mul_one, add_comm (p * k) p, add_assoc, ha, ih]
    rw [mul_add, mul_one, Finset.sum_range_add, core_arithmetic_eq_of_abs_sum_lem ha k]
    simp only [hper]
    push_cast
    ring

private lemma core_arithmetic_lt_lem_268 (hN : DyadicSignedPlaquetteExpansion) (hB : MatrixLinearNs118) (hW : IsCombinatoricsGraphMemPred) (hBC : IsCardAbsSumExistsPred)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (hε : ∀ i, ¬(ε i).IsDiag)
    (S : Finset (Fin (d + 2))) (v : V) (core_arithmetic_eq_lem_15176 : Closed2 ε S v) :
    0 < minimalPeriod (fun w => combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 S)) v ∧
      derivDef_8 ε v (coreArithmeticDef_36 S ^ minimalPeriod (fun w => combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 S)) v) = 1 := by
  classical
  set f := fun w => combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 S)
  set p := minimalPeriod f v
  have hex : ∃ n : ℕ, 0 < n ∧ derivDef_8 ε v (coreArithmeticDef_36 S ^ n) = 1 := core_arithmetic_eq_lem_15176
  set N := Nat.find hex
  obtain ⟨val_fld_4070, hN1⟩ : 0 < N ∧ derivDef_8 ε v (coreArithmeticDef_36 S ^ N) = 1 := Nat.find_spec hex
  have artin_galois_exists_of_submodule_matrix_lem : ∀ j, 0 < j → j < N → derivDef_8 ε v (coreArithmeticDef_36 S ^ j) ≠ 1 :=
    fun j hj h_le_hyp_8252 h => Nat.find_min hex h_le_hyp_8252 ⟨hj, h⟩
  have hsum := Arithmetic2.MilnorWood.CoreArithmeticNs52.ConvexMeasureNs1032.CoreArithmeticNs360.CoreArithmeticNs3952.sum_mem_lem_1826 hN hB hW hBC ε S v N val_fld_4070 hN1 artin_galois_exists_of_submodule_matrix_lem
  have hper := Arithmetic2.MilnorWood.CoreArithmeticNs52.ConvexMeasureNs1032.CoreArithmeticNs360.CoreArithmeticNs372.sum_mem_lem_918 hN hB hW hBC ε hε S v core_arithmetic_eq_lem_15176
  have h_step_hyp_25412 : f^[N] v = v := by
    rw [← sum_mem_of_abs_lem_4 hW ε S v N, ← (hW d V ε v).2.2.2.2 _ |>.2.1, hN1, (hW d V ε v).2.1]
  have h_dvd_hyp_62 : p ∣ N := IsPeriodicPt.minimalPeriod_dvd h_step_hyp_25412
  have hp0 : 0 < p := minimalPeriod_pos_of_mem_periodicPts ⟨N, val_fld_4070, h_step_hyp_25412⟩
  obtain ⟨k, hk⟩ := h_dvd_hyp_62
  have h_step_hyp_45388 : IsPeriodicPt f p v := isPeriodicPt_minimalPeriod f v
  set a : ℕ → ℤ := fun j => ((sum_exists_of_lin_indep_lem (derivDef_8 ε (f^[j] v) (coreArithmeticDef_36 S))).length : ℤ) with ha
  have h_step_hyp_37490 : ∀ j, a (p + j) = a j := by
    intro j
    simp only [ha]
    rw [Nat.add_comm p j, iterate_add_apply, h_step_hyp_45388.eq]
  have hsum' : ∑ j ∈ Finset.range N, a j = 2 * N - 2 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ha, sum_mem_of_abs_lem_4 hW ε S v j]
    rfl
  rw [hk, core_arithmetic_eq_of_abs_sum_lem h_step_hyp_37490 k] at hsum'
  change ∑ j ∈ Finset.range p, a j = 2 * (p : ℤ) - 2 at hper
  rw [hper] at hsum'
  have schemes_curves_mem_lem_272 : (k : ℤ) = 1 := by push_cast at hsum'; nlinarith
  have : N = p := by rw [hk]; simp [show k = 1 by exact_mod_cast schemes_curves_mem_lem_272]
  rw [← this]
  exact ⟨val_fld_4070, hN1⟩

theorem core_arithmetic_eq_lem_21752 : IsCoreArithmeticEqPred2866 := by
  intro hw d V _ _ ε S v hε core_arithmetic_eq_lem_15176 g hg h_step_hyp_33272
  have hW := hw.val_fld_4346
  have hL := fun z => hW d V ε z
  set f := fun w => combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 S)
  set p := minimalPeriod f v
  have hoff : ¬MatrixLinearNs2764 ε S v g := fun h => ((hw.chain d V ε S v).2 g hg h).1 core_arithmetic_eq_lem_15176
  simp only [MatrixLinearNs2764, not_forall, not_not] at hoff
  obtain ⟨n, hn⟩ := hoff
  have hdn : combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ n) = v := by
    rw [← (hL v).2.2.2.2 _ |>.2.1, ← hn, (hL v).2.2.2.2 _ |>.2.1, h_step_hyp_33272]
  obtain ⟨hp0, hP⟩ := core_arithmetic_lt_lem_268 hw.normalForm hw.branch hW hw.IsPrimeSpectrumIdealNormIdealExistsPred14 ε hε S v core_arithmetic_eq_lem_15176
  have h_eq_hyp_4996 : combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ p) = v := by
    rw [sum_mem_of_abs_lem_4 hW ε S v p]
    exact (isPeriodicPt_minimalPeriod f v).eq
  obtain ⟨polynomial_rings_eq_lem_774, h_step_hyp_9328⟩ := core_arithmetic_eq_lem_21774 hW ε v _ hP h_eq_hyp_4996 (n / p)
  have hr0 : 0 ≤ n % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp0.ne')
  have hsplit : coreArithmeticDef_36 S ^ n = (coreArithmeticDef_36 S ^ p) ^ (n / p) * coreArithmeticDef_36 S ^ (n % (p : ℤ)).toNat := by
    rw [← zpow_natCast (coreArithmeticDef_36 S) p, ← zpow_mul, ← zpow_natCast (coreArithmeticDef_36 S) (n % (p : ℤ)).toNat,
      Int.toNat_of_nonneg hr0, ← zpow_add, Int.mul_ediv_add_emod]
  set r := (n % (p : ℤ)).toNat
  have hm := ((hL v).2.2.2.2 ((coreArithmeticDef_36 S ^ p) ^ (n / p))).1 (coreArithmeticDef_36 S ^ r)
  rw [← hsplit, h_step_hyp_9328, polynomial_rings_eq_lem_774, one_mul] at hm
  have hrp : r < p := by
    have := Int.emod_lt_of_pos n (show (0 : ℤ) < p by exact_mod_cast hp0)
    omega
  have hfr : IsPeriodicPt f r v := by
    change f^[r] v = v
    rw [← sum_mem_of_abs_lem_4 hW ε S v r, ← hm.1, hdn]
  have hr' : r = 0 := hfr.eq_zero_of_lt_minimalPeriod hrp
  rw [hn, hm.2, hr', pow_zero, (hL v).2.2.1]

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2042

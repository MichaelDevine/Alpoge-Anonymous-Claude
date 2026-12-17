import Proofs.General.AuxDefs44
import Proofs.Finset.FinsetListSum
import Proofs.Finset.FinsetListSumMem

open Function

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs3501
open aux_sym_5167.aux_sym_7962.Order aux_sym_5167.aux_sym_7962.AuxNs102

private lemma aux_eq_lem_5680 (hW : cardDef_3) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (v : V) (x : Order.aux_sym_348 (d + 2)) (h1 : aux_sym_310 ε v x = 1) (aux_sym_6589 : auxDef_106 ε v x = v) :
    ∀ n : ℕ, aux_sym_310 ε v (x ^ n) = 1 ∧ auxDef_106 ε v (x ^ n) = v
  | 0 => by simp [(hW d V ε v).2.1, (hW d V ε v).2.2.1]
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := aux_eq_lem_5680 hW ε v x h1 aux_sym_6589 n
    have hm := ((hW d V ε v).2.2.2.2 (x ^ n)).1 x
    rw [pow_succ, hm.1, hm.2, ih1, ih2, aux_sym_6589, h1, mul_one]
    exact ⟨rfl, rfl⟩

private lemma aux_eq_lem_14016 (hW : cardDef_3) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (v : V) (x : Order.aux_sym_348 (d + 2)) (h1 : aux_sym_310 ε v x = 1) (aux_sym_6589 : auxDef_106 ε v x = v)
    (n : ℤ) : aux_sym_310 ε v (x ^ n) = 1 ∧ auxDef_106 ε v (x ^ n) = v := by
  have hm := ((hW d V ε v).2.2.2.2 x).1 x⁻¹
  rw [mul_inv_cancel, aux_sym_6589] at hm
  have hd : auxDef_106 ε v x⁻¹ = v := hm.1.symm.trans (hW d V ε v).2.1
  have hi : aux_sym_310 ε v x⁻¹ = 1 := by
    have := hm.2.symm.trans (hW d V ε v).2.2.1
    rwa [h1, one_mul] at this
  cases n with
  | ofNat n => simpa using aux_eq_lem_5680 hW ε v x h1 aux_sym_6589 n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact aux_eq_lem_5680 hW ε v x⁻¹ hi hd (n + 1)

private lemma eq_of_finset_lem_427 (hW : cardDef_3) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (v : V) :
    ∀ n : ℕ, auxDef_106 ε v (aux_sym_160 S ^ n) = (fun w => auxDef_106 ε w (aux_sym_160 S))^[n] v
  | 0 => by simp [(hW d V ε v).2.1]
  | n + 1 => by
    rw [pow_succ, (((hW d V ε v).2.2.2.2 _).1 _).1, eq_of_finset_lem_427 hW ε S v n, iterate_succ_apply']

private lemma finset_sum_eq_lem_34 {a : ℕ → ℤ} {p : ℕ} (ha : ∀ j, a (p + j) = a j) :
    ∀ k : ℕ, ∑ j ∈ Finset.range (p * k), a j = k * ∑ j ∈ Finset.range p, a j
  | 0 => by simp
  | k + 1 => by
    have hper : ∀ j, a (p * k + j) = a j := by
      intro j
      induction k with
      | zero => simp
      | succ k ih => rw [mul_add, mul_one, add_comm (p * k) p, add_assoc, ha, ih]
    rw [mul_add, mul_one, Finset.sum_range_add, finset_sum_eq_lem_34 ha k]
    simp only [hper]
    push_cast
    ring

private lemma of_finset_lem_125 (hN : AuxNs40) (hB : AuxNs364) (hW : cardDef_3) (hBC : finsetCardSumDef_19)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (hε : ∀ i, ¬(ε i).IsDiag)
    (S : Finset (Fin (d + 2))) (v : V) (aux_sym_6589 : aux_sym_223 ε S v) :
    0 < minimalPeriod (fun w => auxDef_106 ε w (aux_sym_160 S)) v ∧
      aux_sym_310 ε v (aux_sym_160 S ^ minimalPeriod (fun w => auxDef_106 ε w (aux_sym_160 S)) v) = 1 := by
  classical
  set f := fun w => auxDef_106 ε w (aux_sym_160 S)
  set p := minimalPeriod f v
  have hex : ∃ n : ℕ, 0 < n ∧ aux_sym_310 ε v (aux_sym_160 S ^ n) = 1 := aux_sym_6589
  set N := Nat.find hex
  obtain ⟨aux_sym_6804, hN1⟩ : 0 < N ∧ aux_sym_310 ε v (aux_sym_160 S ^ N) = 1 := Nat.find_spec hex
  have aux_sym_2099 : ∀ j, 0 < j → j < N → aux_sym_310 ε v (aux_sym_160 S ^ j) ≠ 1 :=
    fun j hj h_step_29609 h => Nat.find_min hex h_step_29609 ⟨hj, h⟩
  have hsum := aux_sym_5167.aux_sym_7962.AuxNs102.AuxNs3344.AuxNs704.FinsetListNs3.finset_sum_eq_lem_143 hN hB hW hBC ε S v N aux_sym_6804 hN1 aux_sym_2099
  have hper := aux_sym_5167.aux_sym_7962.AuxNs102.AuxNs3344.AuxNs704.FinsetListNs.finset_sum_mem_lem_36 hN hB hW hBC ε hε S v aux_sym_6589
  have h_step_22474 : f^[N] v = v := by
    rw [← eq_of_finset_lem_427 hW ε S v N, ← (hW d V ε v).2.2.2.2 _ |>.2.1, hN1, (hW d V ε v).2.1]
  have h_step_13302 : p ∣ N := IsPeriodicPt.minimalPeriod_dvd h_step_22474
  have hp0 : 0 < p := minimalPeriod_pos_of_mem_periodicPts ⟨N, aux_sym_6804, h_step_22474⟩
  obtain ⟨k, hk⟩ := h_step_13302
  have h_step_40064 : IsPeriodicPt f p v := isPeriodicPt_minimalPeriod f v
  set a : ℕ → ℤ := fun j => ((aux_sym_1319 (aux_sym_310 ε (f^[j] v) (aux_sym_160 S))).length : ℤ) with ha
  have h_step_33090 : ∀ j, a (p + j) = a j := by
    intro j
    simp only [ha]
    rw [Nat.add_comm p j, iterate_add_apply, h_step_40064.eq]
  have hsum' : ∑ j ∈ Finset.range N, a j = 2 * N - 2 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ha, eq_of_finset_lem_427 hW ε S v j]
    rfl
  rw [hk, finset_sum_eq_lem_34 h_step_33090 k] at hsum'
  change ∑ j ∈ Finset.range p, a j = 2 * (p : ℤ) - 2 at hper
  rw [hper] at hsum'
  have aux_sym_6640 : (k : ℤ) = 1 := by push_cast at hsum'; nlinarith
  have : N = p := by rw [hk]; simp [show k = 1 by exact_mod_cast aux_sym_6640]
  rw [← this]
  exact ⟨aux_sym_6804, hN1⟩

theorem aux_lem_28094 : auxDef_13356 := by
  intro hw d V _ _ ε S v hε aux_sym_6589 g hg h_step_29316
  have hW := hw.aux_sym_7177
  have hL := fun z => hW d V ε z
  set f := fun w => auxDef_106 ε w (aux_sym_160 S)
  set p := minimalPeriod f v
  have hoff : ¬aux_sym_10349 ε S v g := fun h => ((hw.chain d V ε S v).2 g hg h).1 aux_sym_6589
  simp only [aux_sym_10349, not_forall, not_not] at hoff
  obtain ⟨n, hn⟩ := hoff
  have hdn : auxDef_106 ε v (aux_sym_160 S ^ n) = v := by
    rw [← (hL v).2.2.2.2 _ |>.2.1, ← hn, (hL v).2.2.2.2 _ |>.2.1, h_step_29316]
  obtain ⟨hp0, hP⟩ := of_finset_lem_125 hw.normalForm hw.branch hW hw.aux_sym_2182 ε hε S v aux_sym_6589
  have h_step_28935 : auxDef_106 ε v (aux_sym_160 S ^ p) = v := by
    rw [eq_of_finset_lem_427 hW ε S v p]
    exact (isPeriodicPt_minimalPeriod f v).eq
  obtain ⟨aux_sym_1386, h_step_8192⟩ := aux_eq_lem_14016 hW ε v _ hP h_step_28935 (n / p)
  have hr0 : 0 ≤ n % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp0.ne')
  have hsplit : aux_sym_160 S ^ n = (aux_sym_160 S ^ p) ^ (n / p) * aux_sym_160 S ^ (n % (p : ℤ)).toNat := by
    rw [← zpow_natCast (aux_sym_160 S) p, ← zpow_mul, ← zpow_natCast (aux_sym_160 S) (n % (p : ℤ)).toNat,
      Int.toNat_of_nonneg hr0, ← zpow_add, Int.mul_ediv_add_emod]
  set r := (n % (p : ℤ)).toNat
  have hm := ((hL v).2.2.2.2 ((aux_sym_160 S ^ p) ^ (n / p))).1 (aux_sym_160 S ^ r)
  rw [← hsplit, h_step_8192, aux_sym_1386, one_mul] at hm
  have hrp : r < p := by
    have := Int.emod_lt_of_pos n (show (0 : ℤ) < p by exact_mod_cast hp0)
    omega
  have hfr : IsPeriodicPt f r v := by
    change f^[r] v = v
    rw [← eq_of_finset_lem_427 hW ε S v r, ← hm.1, hdn]
  have hr' : r = 0 := hfr.eq_zero_of_lt_minimalPeriod hrp
  rw [hn, hm.2, hr', pow_zero, (hL v).2.2.1]

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs3501

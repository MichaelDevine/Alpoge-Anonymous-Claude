import Proofs.Topology.ZmodPrimeFilter16
import Proofs.Prime.PrimeLogSqrt

open scoped BigOperators
noncomputable section

namespace aux_sym_5167.E.AuxNs1686
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013

theorem aux_le_lem_4185 {J : ℝ} (aux_sym_5952 : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ primeFinsetDef_13 J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime :=
      Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨h1, Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem card_eq_lem_104 (J : ℝ) : (primeFinsetDef_13 J).card = aux_sym_5528 J := by
  unfold primeFinsetDef_13
  convert Finset.card_subtype Nat.Prime ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter
      Nat.Prime) using 1
  all_goals first
    | rfl
    | (simp only [aux_sym_5528, Finset.filter_filter, and_self])
    | (simp [aux_sym_5528, Finset.filter_filter])
    | (congr 1; ext; simp)

end aux_sym_5167.E.AuxNs1686

namespace aux_sym_5167.E.AuxNs1686.aux_sym_8188
open aux_sym_5167.E aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013

theorem aux_lem_6472 : auxDef_7846 := by
  intro J aux_sym_5952
  have h1 : (1 : ℝ) ≤ J := le_trans (by norm_num) aux_sym_5952
  have hx : (1 : ℝ) ≤ J ^ 10 := one_le_pow₀ h1
  set m := ⌊J ^ 10⌋₊ with hm
  have hlt : J ^ 10 < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ J ^ 10 := Nat.floor_le (le_trans zero_le_one hx)
  have hsub : aux_sym_4249.aux_sym_1256.AuxStruct286.primeFinsetDef_8 m ⊆
      (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨aux_sym_1386, aux_sym_5010⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast aux_sym_1386)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast aux_sym_5010
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have h_step_5714 : J ^ 10 ≤ 2 * (m : ℝ) := by linarith
  exact (aux_sym_4249.aux_sym_1256.AuxStruct286.card_le_lem_62 aux_sym_5952 h_step_5714).trans
      (Nat.cast_le.2 (Finset.card_le_card hsub))

theorem aux_lem_21513 : auxDef_2666 := by
  intro hW J aux_sym_5952 B hB
  have h1 : (1 : ℝ) ≤ J := le_trans (by norm_num) aux_sym_5952
  have h_step_35628 : (0 : ℝ) < J := lt_of_lt_of_le one_pos h1
  have h_step_20615 : (0 : ℝ) < J ^ 10 := pow_pos h_step_35628 10
  refine ⟨?_, ?_⟩
  · have hn : (primeFinsetDef_13 J).card ≤ ((primeFinsetDef_13 J) \ B).card + B.card := Finset.card_le_card_sdiff_add_card
    have hr : ((primeFinsetDef_13 J).card : ℝ) ≤ (((primeFinsetDef_13 J) \ B).card : ℝ) + B.card := by exact_mod_cast hn
    rw [card_eq_lem_104] at hr
    have h_step_256 := hW J aux_sym_5952
    have h4 : (3 : ℝ) ≤ J ^ 4 := le_trans (by linarith) (le_self_pow₀ h1 (by norm_num))
    have h5 : 3 * J ^ 5 ≤ J ^ 9 := by
      calc 3 * J ^ 5 ≤ J ^ 4 * J ^ 5 := mul_le_mul_of_nonneg_right h4 (pow_pos h_step_35628 5).le
        _ = J ^ 9 := by ring
    linarith
  · intro P hP
    obtain ⟨ha, hA, aux_sym_4104⟩ := aux_le_lem_4185 h_step_35628.le hP
    refine ⟨hA, aux_sym_4104, ha, ?_⟩
    have hP0 : 0 < ((P : ℕ) : ℝ) := lt_of_lt_of_le h_step_20615 hA
    have aux_sym_7560 : Real.log 2 ≤ Real.log J := Real.log_le_log (by norm_num) (by linarith)
    calc Real.log ((P : ℕ) : ℝ) ≤ Real.log (2 * J ^ 10) := Real.log_le_log hP0 aux_sym_4104
      _ = Real.log 2 + 10 * Real.log J := by
        rw [Real.log_mul (by norm_num) h_step_20615.ne', Real.log_pow]; push_cast; ring
      _ ≤ 11 * Real.log J := by linarith

end aux_sym_5167.E.AuxNs1686.aux_sym_8188

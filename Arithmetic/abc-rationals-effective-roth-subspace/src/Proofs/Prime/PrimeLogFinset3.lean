import Proofs.Topology.PrimeFilterLogDefs
import Proofs.Prime.PrimeLogSqrt

noncomputable section
namespace aux_sym_4781
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013

def auxDef_8421 : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → J ^ 9 ≤ (aux_sym_5528 J : ℝ)

def logFinsetCardDef_5 : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → ∀ B : Finset Nat.Primes,
  (B.card : ℝ) ≤ (aux_sym_5528 J : ℝ) / 50 + J ^ 5 → J ^ 9 / 2 ≤ ((primeFinsetDef_10 J) \ B).card ∧
    ∀ P ∈ primeFinsetDef_10 J, J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 ∧
      ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ 11 * Real.log J

def auxDef_1030 : Prop := auxDef_8421 → logFinsetCardDef_5

private theorem card_eq_lem_140 (J : ℝ) : (primeFinsetDef_10 J).card = aux_sym_5528 J :=
  (Finset.card_subtype Nat.Prime _).trans (by simp [aux_sym_5528, Finset.filter_filter])

private theorem aux_le_lem_4489 {J : ℝ} {P : Nat.Primes}
    (hP : P ∈ primeFinsetDef_10 J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
  exact ⟨h₁, Nat.ceil_le.1 h₁, (Nat.le_floor_iff (by positivity)).1 h₂⟩

theorem aux_lem_2957 : auxDef_8421 := by
  intro J aux_sym_5952
  have hx : (1 : ℝ) ≤ J ^ 10 := one_le_pow₀ (le_trans (by norm_num) aux_sym_5952)
  set m := ⌊J ^ 10⌋₊
  have hlt : J ^ 10 < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ J ^ 10 := Nat.floor_le (by positivity)
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hsub : aux_sym_4249.aux_sym_1256.AuxStruct286.primeFinsetDef_8 m ⊆
      (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_Ioc.1 hq
    have h₁ : (m : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt hq₁
    have h₂ : (q : ℝ) ≤ 2 * m := by exact_mod_cast hq₂
    exact Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (by linarith), Nat.le_floor (by linarith)⟩
  exact (aux_sym_4249.aux_sym_1256.AuxStruct286.card_le_lem_62 aux_sym_5952 (by linarith)).trans
    (Nat.cast_le.2 (Finset.card_le_card hsub))

theorem aux_lem_1181 : auxDef_1030 := by
  intro hW J aux_sym_5952 B hB
  have h₁ : (1 : ℝ) ≤ J := le_trans (by norm_num) aux_sym_5952
  have h_step_20615 : (0 : ℝ) < J ^ 10 := by positivity
  refine ⟨?_, fun P hP => ?_⟩
  · have hr : (aux_sym_5528 J : ℝ) ≤ ((primeFinsetDef_10 J \ B).card : ℝ) + B.card := by
      rw [← card_eq_lem_140]
      exact_mod_cast Finset.card_le_card_sdiff_add_card
    have h₄ : (3 : ℝ) ≤ J ^ 4 := le_trans (by linarith) (le_self_pow₀ h₁ (by norm_num))
    have h₅ : 3 * J ^ 5 ≤ J ^ 9 :=
      calc 3 * J ^ 5 ≤ J ^ 4 * J ^ 5 := by gcongr
        _ = J ^ 9 := by ring
    linarith [hW J aux_sym_5952]
  · obtain ⟨hc, hA, hB₂⟩ := aux_le_lem_4489 hP
    refine ⟨hA, hB₂, hc, ?_⟩
    have hl : Real.log 2 ≤ Real.log J := Real.log_le_log (by norm_num) (by linarith)
    calc Real.log (P : ℕ) ≤ Real.log (2 * J ^ 10) := Real.log_le_log (h_step_20615.trans_le hA) hB₂
      _ = Real.log 2 + 10 * Real.log J := by
        rw [Real.log_mul two_ne_zero h_step_20615.ne', Real.log_pow]
        push_cast
        ring
      _ ≤ 11 * Real.log J := by linarith

end aux_sym_4781

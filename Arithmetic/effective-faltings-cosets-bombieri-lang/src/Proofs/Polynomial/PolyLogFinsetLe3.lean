module
public import Proofs.Polynomial.PolyPrimeCoeff

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial

private lemma aux_le_lem_8280 (m : ℕ) : (1 : ℝ) ≤ (aux_sym_4157.aux_sym_9553 m : ℝ) := by
  have h : 0 < aux_sym_4157.aux_sym_9553 m := by
    unfold aux_sym_4157.aux_sym_9553
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast h

private lemma aux_le_lem_8587 (a b : ℤ) (hb : b ≠ 0) : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
  have h : (1 : ℝ) ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hb
  exact le_max_of_le_right h

private lemma aux_le_lem_2114 (ε : ℝ) (hε : 0 < ε) : 1 / ((⌈1 / ε⌉₊ : ℝ) + 1) ≤ ε := by
  have ht : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have h1 : 1 ≤ (⌈1 / ε⌉₊ : ℝ) * ε := (div_le_iff₀ hε).mp ht
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private lemma log_le_lem_725 (H : ℝ) (hH : 2 ≤ H) : 1 + Real.log H ≤ (1 + 1 / Real.log 2) * Real.log H := by
  have h_step_11388 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log 2 ≤ Real.log H := Real.log_le_log (by norm_num) hH
  have h : 1 ≤ Real.log H / Real.log 2 := (one_le_div h_step_11388).mpr hle
  have e : (1 + 1 / Real.log 2) * Real.log H = Real.log H + Real.log H / Real.log 2 := by ring
  rw [e]
  linarith

theorem aux_lem_18691 : polyCoeffDef_26 := by
  intro aux_sym_3246 q ε hε
  rcases lt_or_ge q 2 with hq | hq
  · refine ⟨0, ?_⟩
    intro f _ _ H _ _ a b _ aux_sym_8036
    have hb : b ≠ 0 := left_ne_zero_of_mul aux_sym_8036
    have aux_sym_4200 : (q : ℝ) - 1 - ε ≤ 0 := by
      have : (q : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hq
      linarith
    calc max |(a : ℝ)| |(b : ℝ)| ^ ((q : ℝ) - 1 - ε) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (aux_le_lem_8587 a b hb) aux_sym_4200
      _ ≤ H ^ (0 : ℝ) * (aux_sym_4157.aux_sym_9553 (b * AuxNs3019.aux_decl_911 f a b).natAbs : ℝ) := by
          rw [Real.rpow_zero, one_mul]
          exact aux_le_lem_8280 _
  · obtain ⟨A', hA', h_step_39849⟩ := aux_sym_3246 q ⌈1 / ε⌉₊ hq
    refine ⟨q * A' * (1 + 1 / Real.log 2), ?_⟩
    intro f hsep aux_sym_8921 H hH hcoeff a b hab aux_sym_8036
    have hb : b ≠ 0 := left_ne_zero_of_mul aux_sym_8036
    have hM := aux_le_lem_8587 a b hb
    have h_step_3470 := aux_le_lem_8280 (b * AuxNs3019.aux_decl_911 f a b).natAbs
    have h_step_25730 := aux_le_lem_2114 ε hε
    set M := max |(a : ℝ)| |(b : ℝ)|
    set δ := 1 / ((⌈1 / ε⌉₊ : ℝ) + 1)
    set A := (q : ℝ) * A' * (1 + 1 / Real.log 2) with h_step_53407
    set R := (aux_sym_4157.aux_sym_9553 (b * AuxNs3019.aux_decl_911 f a b).natAbs : ℝ)
    have aux_sym_6035 : 0 ≤ δ := by positivity
    have h_step_14570 : 0 ≤ Real.log M := Real.log_nonneg hM
    have h_step_11388 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h_step_39491 : 0 ≤ Real.log H := (Real.log_pos (by linarith)).le
    have h_step_33487 : 0 ≤ Real.log R := Real.log_nonneg h_step_3470
    have h_step_37854 : 0 ≤ A := by positivity
    have hB : ∀ i, Real.log (max 1 |(f.coeff i : ℝ)|) ≤ Real.log H := fun i =>
      Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (by linarith) (hcoeff i))
    have key : ((q : ℝ) - 1 - ε) * Real.log M ≤ A * Real.log H + Real.log R := by
      have hs : ((q : ℝ) - 1 - ε) * Real.log M ≤ ((q : ℝ) - 1 - δ) * Real.log M :=
        mul_le_mul_of_nonneg_right (by linarith) h_step_14570
      have h_step_10372 : 0 ≤ A * Real.log H := mul_nonneg h_step_37854 h_step_39491
      rcases le_or_gt (A' * (1 + Real.log H)) (Real.log M) with h_step_34892 | h_step_41736
      · have h := h_step_39849 f aux_sym_8921 hsep (Real.log H) hB a b hab aux_sym_8036 h_step_34892
        linarith
      · have h1 : ((q : ℝ) - 1 - δ) * Real.log M ≤ q * Real.log M :=
          mul_le_mul_of_nonneg_right (by linarith) h_step_14570
        have h2 : (q : ℝ) * Real.log M ≤ q * (A' * (1 + Real.log H)) :=
          mul_le_mul_of_nonneg_left h_step_41736.le (Nat.cast_nonneg q)
        have h3 : (q : ℝ) * A' * (1 + Real.log H) ≤ (q : ℝ) * A' * ((1 + 1 / Real.log 2) * Real.log H) :=
          mul_le_mul_of_nonneg_left (log_le_lem_725 H hH) (mul_nonneg (Nat.cast_nonneg q) hA')
        have e1 : (q : ℝ) * (A' * (1 + Real.log H)) = (q : ℝ) * A' * (1 + Real.log H) := by ring
        have e2 : (q : ℝ) * A' * ((1 + 1 / Real.log 2) * Real.log H) = A * Real.log H := by
          rw [h_step_53407]; ring
        linarith
    have h_step_52482 : 0 < M := by linarith
    have h_step_41758 : 0 < H := by linarith
    have h_step_8789 : 0 < R := by linarith
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos h_step_52482 _) (mul_pos (Real.rpow_pos_of_pos h_step_41758 _) h_step_8789),
      Real.log_rpow h_step_52482, Real.log_mul (Real.rpow_pos_of_pos h_step_41758 _).ne' h_step_8789.ne', Real.log_rpow h_step_41758]
    exact key

end aux_sym_5167.AuxNs6011

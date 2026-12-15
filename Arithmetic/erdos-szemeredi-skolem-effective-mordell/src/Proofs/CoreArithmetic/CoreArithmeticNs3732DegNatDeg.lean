module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3732

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction.CoreArithmeticNs3732
open Polynomial
variable {T : Type*} [CommRing T] (Φ : CoreArithmeticNs3732 T)

private theorem deg_nat_deg_lt_lem_2 [Nontrivial T] {w : ℕ} {D : T[X]} (hm : D.Monic)
    (hD : D ∈ (Φ.coreArithmeticDef_1730 w).F (w * D.natDegree) 0) (n : ℕ) :
    ∀ {a : ℤ} {b : ℕ} {N : T[X]}, N.degree < n → N ∈ (Φ.coreArithmeticDef_1730 w).F a b →
      ∃ q r : T[X], q ∈ (Φ.coreArithmeticDef_1730 w).F (a - w * D.natDegree) b ∧ r ∈ (Φ.coreArithmeticDef_1730 w).F a b ∧
        r + D * q = N ∧ r.degree < D.degree := by
  induction n with
  | zero =>
    intro a b N hN hNF
    have h0 : N = 0 := by
      rw [← degree_eq_bot]
      exact WithBot.lt_coe_bot.mp hN
    subst h0
    exact ⟨0, 0, zero_mem _, zero_mem _, by simp, by
      rw [degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]; exact hm.ne_zero⟩
  | succ n ih =>
    intro a b N hN hNF
    by_cases hlt : N.degree < D.degree
    · exact ⟨0, N, zero_mem _, hNF, by simp, hlt⟩
    rw [not_lt] at hlt
    have val_fld_4070 : N ≠ 0 := by
      rintro rfl
      simp [hm.ne_zero] at hlt
    have hmn : D.natDegree ≤ N.natDegree := natDegree_le_natDegree hlt
    set k := N.natDegree - D.natDegree with hk
    set P : T[X] := C N.leadingCoeff * X ^ k with hP
    have hlc : N.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr val_fld_4070
    have h_mem_hyp_1020 : P ∈ (Φ.coreArithmeticDef_1730 w).F (a - w * D.natDegree) b := by
      have h1 := (Φ.coreArithmeticDef_1730 w).mul_mem (Φ.coeff_mem_lem_8 w ((Φ.coeff_mem_lem_28.1 hNF) N.natDegree))
        ((Φ.coreArithmeticDef_1730 w).witt_subspace_mem_of_witt_lem (Φ.coeff_mem_lem_94 w) k)
      convert h1 using 2
      · rw [hk, Nat.cast_sub hmn]; ring
      · simp
    have h_step_hyp_56208 : P * D ∈ (Φ.coreArithmeticDef_1730 w).F a b := by
      convert (Φ.coreArithmeticDef_1730 w).mul_mem h_mem_hyp_1020 hD using 2
      simp
    have IsPolyCoeffNatDegLePred6 : (P * D).degree = N.degree := by
      rw [hm.degree_mul, hP, degree_C_mul_X_pow k hlc, degree_eq_natDegree val_fld_4070,
        degree_eq_natDegree hm.ne_zero, hk]
      norm_cast
      omega
    have hsub : (N - P * D).degree < N.degree := by
      apply degree_sub_lt_left IsPolyCoeffNatDegLePred6.symm val_fld_4070
      rw [leadingCoeff_mul_monic hm, hP, leadingCoeff_C_mul_X_pow]
    have hle : N.degree ≤ n := by
      rw [degree_eq_natDegree val_fld_4070] at hN ⊢
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hN)
    obtain ⟨q, r, hq, hr, hrq, hrd⟩ := ih (hsub.trans_le hle) (sub_mem hNF h_step_hyp_56208)
    refine ⟨q + P, r, add_mem hq h_mem_hyp_1020, hr, ?_, hrd⟩
    rw [mul_add, ← add_assoc, hrq]
    ring

theorem core_arithmetic_mem_of_nat_deg_lem_2 {w : ℕ} {a : ℤ} {b : ℕ} {D N : T[X]} (hm : D.Monic)
    (hD : D ∈ (Φ.coreArithmeticDef_1730 w).F (w * D.natDegree) 0) (hN : N ∈ (Φ.coreArithmeticDef_1730 w).F a b) :
    N %ₘ D ∈ (Φ.coreArithmeticDef_1730 w).F a b := by
  cases subsingleton_or_nontrivial T
  · rwa [Subsingleton.elim (N %ₘ D) N]
  have IsPolyCoeffNatDegLePred6 : N.degree < (N.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  obtain ⟨q, r, -, hr, hrq, hrd⟩ := Φ.deg_nat_deg_lt_lem_2 hm hD (N.natDegree + 1) IsPolyCoeffNatDegLePred6 hN
  rwa [(div_modByMonic_unique q r hm ⟨hrq, hrd⟩).2]

theorem nat_deg_mem_lem {w : ℕ} {a : ℤ} {b : ℕ} {D N : T[X]} (hm : D.Monic)
    (hD : D ∈ (Φ.coreArithmeticDef_1730 w).F (w * D.natDegree) 0) (hN : N ∈ (Φ.coreArithmeticDef_1730 w).F a b) :
    N /ₘ D ∈ (Φ.coreArithmeticDef_1730 w).F (a - w * D.natDegree) b := by
  cases subsingleton_or_nontrivial T
  · rw [Subsingleton.elim (N /ₘ D) 0]; exact zero_mem _
  have IsPolyCoeffNatDegLePred6 : N.degree < (N.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  obtain ⟨q, r, hq, -, hrq, hrd⟩ := Φ.deg_nat_deg_lt_lem_2 hm hD (N.natDegree + 1) IsPolyCoeffNatDegLePred6 hN
  rwa [(div_modByMonic_unique q r hm ⟨hrq, hrd⟩).1]

end Arithmetic2.CurveReduction.CoreArithmeticNs3732

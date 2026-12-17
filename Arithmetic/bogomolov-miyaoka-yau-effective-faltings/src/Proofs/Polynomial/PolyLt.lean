module
public import Proofs.Polynomial.PolyFinsetCoeffDefs

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096.AuxNs6441
open Polynomial
variable {T : Type*} [CommRing T] (Φ : AuxNs6441 T)

private theorem poly_lt_lem_20 [Nontrivial T] {w : ℕ} {D : T[X]} (hm : D.Monic)
    (hD : D ∈ (Φ.polyCoeffDef_37 w).F (w * D.natDegree) 0) (n : ℕ) :
    ∀ {a : ℤ} {b : ℕ} {N : T[X]}, N.degree < n → N ∈ (Φ.polyCoeffDef_37 w).F a b →
      ∃ q r : T[X], q ∈ (Φ.polyCoeffDef_37 w).F (a - w * D.natDegree) b ∧ r ∈ (Φ.polyCoeffDef_37 w).F a b ∧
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
    have aux_sym_6804 : N ≠ 0 := by
      rintro rfl
      simp [hm.ne_zero] at hlt
    have hmn : D.natDegree ≤ N.natDegree := natDegree_le_natDegree hlt
    set k := N.natDegree - D.natDegree with hk
    set P : T[X] := C N.leadingCoeff * X ^ k with hP
    have hlc : N.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr aux_sym_6804
    have h_step_12561 : P ∈ (Φ.polyCoeffDef_37 w).F (a - w * D.natDegree) b := by
      have h1 := (Φ.polyCoeffDef_37 w).mul_mem (Φ.aux_mem_lem_146 w ((Φ.coeff_iff_of_poly_lem_2.1 hNF) N.natDegree))
        ((Φ.polyCoeffDef_37 w).aux_lem_26 (Φ.poly_mem_lem_10 w) k)
      convert h1 using 2
      · rw [hk, Nat.cast_sub hmn]; ring
      · simp
    have h_step_49761 : P * D ∈ (Φ.polyCoeffDef_37 w).F a b := by
      convert (Φ.polyCoeffDef_37 w).mul_mem h_step_12561 hD using 2
      simp
    have aux_sym_8921 : (P * D).degree = N.degree := by
      rw [hm.degree_mul, hP, degree_C_mul_X_pow k hlc, degree_eq_natDegree aux_sym_6804,
        degree_eq_natDegree hm.ne_zero, hk]
      norm_cast
      omega
    have hsub : (N - P * D).degree < N.degree := by
      apply degree_sub_lt_left aux_sym_8921.symm aux_sym_6804
      rw [leadingCoeff_mul_monic hm, hP, leadingCoeff_C_mul_X_pow]
    have hle : N.degree ≤ n := by
      rw [degree_eq_natDegree aux_sym_6804] at hN ⊢
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hN)
    obtain ⟨q, r, hq, hr, hrq, hrd⟩ := ih (hsub.trans_le hle) (sub_mem hNF h_step_49761)
    refine ⟨q + P, r, add_mem hq h_step_12561, hr, ?_, hrd⟩
    rw [mul_add, ← add_assoc, hrq]
    ring

theorem mem_of_poly_lem_11 {w : ℕ} {a : ℤ} {b : ℕ} {D N : T[X]} (hm : D.Monic)
    (hD : D ∈ (Φ.polyCoeffDef_37 w).F (w * D.natDegree) 0) (hN : N ∈ (Φ.polyCoeffDef_37 w).F a b) :
    N %ₘ D ∈ (Φ.polyCoeffDef_37 w).F a b := by
  cases subsingleton_or_nontrivial T
  · rwa [Subsingleton.elim (N %ₘ D) N]
  have aux_sym_8921 : N.degree < (N.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  obtain ⟨q, r, -, hr, hrq, hrd⟩ := Φ.poly_lt_lem_20 hm hD (N.natDegree + 1) aux_sym_8921 hN
  rwa [(div_modByMonic_unique q r hm ⟨hrq, hrd⟩).2]

theorem poly_mem_lem {w : ℕ} {a : ℤ} {b : ℕ} {D N : T[X]} (hm : D.Monic)
    (hD : D ∈ (Φ.polyCoeffDef_37 w).F (w * D.natDegree) 0) (hN : N ∈ (Φ.polyCoeffDef_37 w).F a b) :
    N /ₘ D ∈ (Φ.polyCoeffDef_37 w).F (a - w * D.natDegree) b := by
  cases subsingleton_or_nontrivial T
  · rw [Subsingleton.elim (N /ₘ D) 0]; exact zero_mem _
  have aux_sym_8921 : N.degree < (N.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  obtain ⟨q, r, hq, -, hrq, hrd⟩ := Φ.poly_lt_lem_20 hm hD (N.natDegree + 1) aux_sym_8921 hN
  rwa [(div_modByMonic_unique q r hm ⟨hrq, hrd⟩).1]

end aux_sym_5167.aux_sym_3096.AuxNs6441

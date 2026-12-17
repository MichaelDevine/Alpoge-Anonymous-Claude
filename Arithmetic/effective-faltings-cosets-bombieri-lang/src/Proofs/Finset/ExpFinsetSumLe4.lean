module
public import Proofs.General.AuxLemmas1160
public import Proofs.NumberField.NumberFieldExpLog2
public import Proofs.NumberField.NumberFieldPlaceIdealIff2
public import Proofs.NumberField.NumberFieldFinset4

@[expose] public section

namespace aux_sym_5167.AuxNs288.AuxNs2543
open aux_sym_5167.AuxNs191.AuxNs380

theorem prod_le_lem_55 (m : ℕ) : (1 : ℝ) ≤ ∏ p ∈ m.primeFactors, (p : ℝ) := by
  have h : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have h' : (1 : ℝ) ≤ ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) := by exact_mod_cast h
  rwa [Nat.cast_prod] at h'

theorem exp_prod_le_of_finset_lem {A : ℕ → ℕ → ℕ → ℕ} (hA : auxDef_7604 A) (n : ℕ) (hn : 2 ≤ n)
    (x : Fin (n + 1) → ℤ) (hsum : ∑ i, x i = 0)
    (h_step_48919 : ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0)
    (hg : Finset.univ.gcd x = 1) (i : Fin (n + 1)) :
    |(x i : ℝ)| ≤ Real.exp (A n 1 0) *
      (∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ)) ^ (n.choose 2 + 1) := by
  have h := exp_lem_52 hA aux_lem_13708 aux_lem_12412
    n 0 hn x hsum hg h_step_48919 i
  have hR : ((aux_sym_4157.aux_sym_9553 (∏ j, x j).natAbs : ℕ) : ℝ) =
      ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    rfl
  rw [hR] at h
  simp only [Nat.cast_zero, zero_add, div_one] at h
  rw [show ((n.choose 2 : ℕ) : ℝ) + 1 = ((n.choose 2 + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast] at h
  exact h

theorem aux_le_lem_7750 {B C ρ : ℝ} {k : ℕ} (hB : B ≤ C) (hB0 : 0 ≤ B) (hρ : 1 ≤ ρ)
    (hk : k ≤ 4) : B * ρ ^ k ≤ C * ρ ^ 4 :=
  mul_le_mul hB (pow_le_pow_right₀ hρ hk) (by positivity) (hB0.trans hB)

theorem aux_sym_7226 : AuxNs550 := by
  intro A hA r x hr hsum h_step_48919 hg i
  have hρ := prod_le_lem_55 (∏ j, x j).natAbs
  have aux_sym_2752 : Real.exp (A 2 1 0) ≤ Real.exp ((A 2 1 0 + A 3 1 0 : ℕ) : ℝ) :=
    Real.exp_le_exp.2 (by push_cast; linarith [(Nat.cast_nonneg (A 3 1 0) : (0 : ℝ) ≤ A 3 1 0)])
  have aux_sym_2909 : Real.exp (A 3 1 0) ≤ Real.exp ((A 2 1 0 + A 3 1 0 : ℕ) : ℝ) :=
    Real.exp_le_exp.2 (by push_cast; linarith [(Nat.cast_nonneg (A 2 1 0) : (0 : ℝ) ≤ A 2 1 0)])
  rcases hr with rfl | rfl
  · exact (exp_prod_le_of_finset_lem hA 2 le_rfl x hsum h_step_48919 hg i).trans
      (aux_le_lem_7750 aux_sym_2752 (Real.exp_pos _).le hρ (by decide))
  · exact (exp_prod_le_of_finset_lem hA 3 (by norm_num) x hsum h_step_48919 hg i).trans
      (aux_le_lem_7750 aux_sym_2909 (Real.exp_pos _).le hρ (by decide))

end aux_sym_5167.AuxNs288.AuxNs2543

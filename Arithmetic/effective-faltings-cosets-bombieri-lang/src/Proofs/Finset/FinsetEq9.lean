module
public import Proofs.Polynomial.PolyZmodPrime3

public section

namespace AuxNs3019

open aux_sym_4157

private theorem aux_eq_lem_2640 {m n : ℕ} (h : aux_sym_9553 m = aux_sym_9553 n) :
    m.primeFactors = n.primeFactors := by
  rw [← Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (n := m) hp,
    ← Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (n := n) hp]
  exact congrArg Nat.primeFactors h

private theorem aux_le_lem_3962 {m n : ℕ} (h : m.primeFactors ⊆ n.primeFactors) :
    aux_sym_9553 m ≤ aux_sym_9553 n :=
  Nat.le_of_dvd (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos)
    (Finset.prod_dvd_prod_of_subset _ _ _ h)

theorem aux_lem_8111 : auxDef_11009 := by
  intro h_step_53332 ε K hε habc a b ha hb h_step_3470
  obtain ⟨hmul, -, hle, -⟩ := h_step_53332
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  set g := Nat.gcd a b
  set a' := a / g
  set b' := b / g
  have ha' : a = a' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left a b)).symm
  have hb' : b = b' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm
  have h_step_51665 : 0 < a' := Nat.div_pos (Nat.gcd_le_left b ha) hg
  have h_step_49532 : 0 < b' := Nat.div_pos (Nat.gcd_le_right a hb) hg
  have hsum : a + b = (a' + b') * g := by rw [add_mul, ← ha', ← hb']
  have hpf := aux_eq_lem_2640 h_step_3470
  have h_step_30175 : aux_sym_9553 a ≤ g := by
    refine (aux_le_lem_3962 fun p hp => ?_).trans (hle g hg)
    have hpc : p ∈ (a + b).primeFactors := hpf ▸ hp
    rw [Nat.mem_primeFactors] at hp hpc ⊢
    exact ⟨hp.1, Nat.dvd_gcd hp.2.1 ((Nat.dvd_add_right hp.2.1).mp hpc.2.1), hg.ne'⟩
  have h_step_17129 : aux_sym_9553 (a' * b' * (a' + b')) ≤ aux_sym_9553 a * b' := by
    have hsub : (a' * (a' + b')).primeFactors ⊆ a.primeFactors := by
      rw [Nat.primeFactors_mul h_step_51665.ne' (by omega)]
      refine Finset.union_subset (Nat.primeFactors_mono (Nat.div_dvd_of_dvd ?_) ha.ne') ?_
      · exact Nat.gcd_dvd_left a b
      · rw [hpf]
        exact Nat.primeFactors_mono (Dvd.intro _ hsum.symm) (by omega)
    calc aux_sym_9553 (a' * b' * (a' + b')) = aux_sym_9553 (a' * (a' + b') * b') := by rw [mul_right_comm]
      _ ≤ aux_sym_9553 (a' * (a' + b')) * aux_sym_9553 b' := hmul _ _
      _ ≤ aux_sym_9553 a * b' := Nat.mul_le_mul (aux_le_lem_3962 hsub) (hle                b' h_step_49532)
  have hRb : aux_sym_9553 (a' * b' * (a' + b')) ≤ b := by
    calc _ ≤ aux_sym_9553 a * b' := h_step_17129
      _ ≤ g * b' := Nat.mul_le_mul_right _ h_step_30175
      _ = b := by rw [hb', mul_comm]
  have h_step_8783 := habc a' b' (a' + b') h_step_51665 h_step_49532 (Nat.coprime_div_gcd_div_gcd hg) rfl
  set R := aux_sym_9553 (a' * b' * (a' + b'))
  have hK : 0 ≤ K := by
    by_contra hK
    have := mul_nonpos_of_nonpos_of_nonneg (not_le.mp hK).le
      (Real.rpow_nonneg (Nat.cast_nonneg R) (1 + ε))
    have : (0 : ℝ) < ((a' + b' : ℕ) : ℝ) := by positivity
    linarith
  have hgb : (g : ℝ) ≤ b := by exact_mod_cast Nat.gcd_le_right a hb
  calc ((a + b : ℕ) : ℝ) = g * ((a' + b' : ℕ) : ℝ) := by rw [hsum]; push_cast; ring_nf
    _ ≤ g * (K * (R : ℝ) ^ (1 + ε)) := mul_le_mul_of_nonneg_left h_step_8783 (by positivity)
    _ ≤ b * (K * (b : ℝ) ^ (1 + ε)) := by
      gcongr
    _ = K * (b : ℝ) ^ (2 + ε) := by
      rw [show (2 : ℝ) + ε = 1 + (1 + ε) by ring, Real.rpow_add (z := 1 + ε) (by positivity),
        Real.rpow_one]
      ring

end AuxNs3019

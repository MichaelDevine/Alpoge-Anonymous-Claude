import Proofs.NumberField.NumberFieldFinrankLogLe11
import Proofs.General.AuxLemmas257

set_option autoImplicit false

namespace AuxNs4386
open AuxNs4304 NumberField Module

def auxDef_11693 : Prop :=
  ∀ g, ∃ M₀ B : ℕ, M₀ ≠ 0 ∧ 8 ∣ M₀ ∧ ∀ M, M ≠ 0 → M₀ ∣ M → ∃ A : ℕ, AuxNs1855 g M fun d => A * d ^ B

theorem aux_lem_29623 {G : ℕ → ℕ} (h : AuxNs2565.AuxNs2475 G fun n d => G n * d ^ (G n + 1)) : auxDef_11693 := fun g => by
  obtain ⟨N, c, -, -, hN⟩ := aux_lem_11325
  obtain ⟨aux_sym_3759, aux_sym_7767, hI, hH⟩ := hN g
  obtain ⟨m, s, k⟩ : ∃ m s : ℕ, ∀ M, M ≠ 0 → N g * m.factorial ∣ M → AuxNs1855 g M fun d =>
      s * (c g M + 1) * d + ∑ n ∈ Finset.range s, G n * d ^ (G n + 1) :=
    ⟨_, _, fun M M0 hM => finset_sum_mem_lem_29 h aux_lem_20555 aux_lem_23505 aux_lem_4284
      (aux_lem_12973 aux_lem_20555 aux_lem_23505 aux_lem_4284) (even_iff_two_dvd.2 (dvd_trans (by norm_num) aux_sym_7767)) hI M0
      hM (hH M M0 ((dvd_mul_right _ _).trans hM))⟩
  refine ⟨_, ∑ n ∈ Finset.range s, G n + 1, mul_ne_zero aux_sym_3759 m.factorial_ne_zero, aux_sym_7767.mul_right _, fun M M0 hM =>
    ⟨s * (c g M + 1) + ∑ n ∈ Finset.range s, G n, fun L _ _ z => (k M M0 hM L z).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ?_) (add_nonneg zero_le_one
        (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero L)))))⟩⟩
  beta_reduce
  rw [add_mul, Finset.sum_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero _) _))
    (Finset.sum_le_sum fun n hn => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right finrank_pos
      (Nat.succ_le_succ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hn))))

theorem aux_lem_15914 : auxDef_11693 := aux_lem_29623 aux_sym_2743

end AuxNs4386

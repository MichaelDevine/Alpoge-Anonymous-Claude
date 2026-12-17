import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly30
import Proofs.Valuation.ValuationDerivationMvpolyIff

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs758
open MvPolynomial Set

theorem aux_sym_5757 (aux_sym_1168 : AuxNs2186.auxDef_3761) (aux_sym_5809 : AuxNs2186.auxDef_11003) (aux_sym_3549 : aux_sym_4033.aux_sym_7037.computableDef_20) : AuxNs2186.auxDef_8787 := by
  rintro ⟨c, cc, hc⟩ aux_sym_1919 ⟨B, aux_sym_519, hB⟩
  obtain ⟨R, aux_sym_2847, hR⟩ := aux_sym_1168
  have c1 : Computable fun s => (s + 1) * (c s + 1) := ((aux_sym_3549 _ _).2 Computable.succ (Computable.succ.comp cc)).2.1
  refine ⟨fun s => B ((s + 1) * (c s + 1) + R ((s + 1) * (c s + 1))), aux_sym_519.comp ((aux_sym_3549 _ _).2 c1 (aux_sym_2847.comp c1)).1, ?_⟩
  rintro s K _ _ - n aux_sym_1793 z D l u n0 aux_sym_4243 top ⟨P, P0, Ps, aux_sym_5771⟩ ⟨aux_sym_7933, u0, aux_sym_9835, aux_sym_2231⟩ aux_sym_8261
  obtain ⟨χ, ir, h_step_31668, id⟩ := gen aux_sym_5809 aux_sym_4243.tb.1 P0 aux_sym_5771
  obtain ⟨b, aux_sym_10091, aux_sym_4713⟩ := hc s n aux_sym_1793 χ (h_step_31668.trans Ps) ir
  obtain ⟨M, aux_sym_8984, A, dA, aux_sym_10448, aux_sym_6799, φ, aux_sym_5027, hφ⟩ := aux_sym_1919 K n b z χ id aux_sym_4713
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (s + 1) * (c s + 1) := ⟨_, rfl⟩
  have t1 : s + 1 ≤ τ := hτ ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have t2 : c s + 1 ≤ τ := hτ ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have aux_sym_9222 : s * (c s + 1) ≤ τ := hτ ▸ Nat.mul_le_mul_right _ (Nat.le_succ s)
  have aux_sym_8421 : b * (n + 1) ≤ τ := hτ ▸ (Nat.mul_comm _ _).trans_le (Nat.mul_le_mul (Nat.succ_le_succ aux_sym_1793) (aux_sym_10091.trans (Nat.le_succ _)))
  have aux_sym_2105 : aeval z (A 0) ≠ 0 := fun e => (aux_sym_10448 0).1 (div_eq_zero_iff.2 (.inl e))
  have h_step_17490 : ∀ i, (A i).totalDegree ≤ c s + 1 := fun i => (dA i).trans (by omega)
  have r := hR τ ℂ (n + 1) (by omega) _ K z (fun i => if h : i.1 < M + 1 then A ⟨i, h⟩ else 0) (A 0) ⟨{χ}, fun Q q => (mem_singleton_iff.1 q).symm ▸ by omega, rfl⟩ (aux_sym_9136 id)
    (fun i => by
      split_ifs
      · exact (h_step_17490 _).trans t2
      · exact totalDegree_zero.trans_le (Nat.zero_le _)) ((h_step_17490 _).trans t2)
  show l ≤ B ((s + 1) * (c s + 1) + R ((s + 1) * (c s + 1)))
  rw [← hτ]
  refine (Nat.le_mul_of_pos_right l (Nat.succ_pos (c s))).trans (hB (τ + R τ) ℂ K aux_sym_4243.fg (Fin n) _ D aux_sym_4243 inferInstance ⟨⟨0, n0⟩⟩ (M + 1) (by omega) _ (l * (c s + 1))
    (aeval z (A 0) * u ^ (c s + 1)) ⟨0, div_self aux_sym_2105⟩ (top_le_iff.1 (top.ge.trans (IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 aux_sym_6799)))) aux_sym_10448
    (rel r (Nat.le_add_left _ _) (range_subset_iff.2 fun i => ⟨⟨i, by omega⟩, by simp only [i.2, dif_pos]⟩) (by rw [Fintype.card_fin, Fintype.card_fin]; omega))
    ⟨Nat.mul_pos aux_sym_7933 (Nat.succ_pos _), mul_ne_zero aux_sym_2105 (pow_ne_zero _ u0), aux_sym_1573 aux_sym_9835 _ _ fun O o => aux_sym_10745 o z h_step_17490 (h_step_17490 0), fun j aux_sym_3336 => ?_⟩ fun m m0 => ?_)
  · rw [mul_assoc]
    refine (aux_sym_2231 _ (Nat.mul_pos (Nat.succ_pos _) aux_sym_3336)).trans (Nat.pow_le_pow_left ?_ _)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (aux_sym_9222.trans (Nat.le_add_right _ _))
  · obtain ⟨g, aux_sym_6713, hg⟩ := aux_sym_8261 trivial m m0
    have := aux_sym_1573 hg (φ ^ (n + 1)) 1 (w' := fun O => aux_sym_9017.ht (fun i => aeval z (A i) / aeval z (A 0)) O ^ (τ + R τ)) fun O o => by
      rw [pow_one, map_pow, ← mul_pow]
      refine (pow_le_pow_left' (hφ O o) _).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_right' (aux_sym_62 _ O) (aux_sym_8421.trans (Nat.le_add_right _ _))
    rw [mul_one] at this
    exact ⟨_, mul_ne_zero (pow_ne_zero _ aux_sym_5027) (pow_ne_zero _ aux_sym_6713), this⟩
end AuxNs2186.AuxNs758

module
public import Proofs.Galois.GaloisNumberFieldMvpoly4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276

namespace AuxNs6312

private lemma complex_norm_eq_lem_5 {s : ℕ} (σ : Equiv.Perm (Fin s)) (x : ℂ) :
    ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * x‖ = ‖x‖ := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

end AuxNs6312

theorem aux_lem_30718 : AuxNs6312 := by
  intro s N K m hK hN
  have h_step_12338 : ∀ σ : Equiv.Perm (Fin s),
      ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, N (σ i) i‖ ≤ ∏ i, K * m i := by
    intro σ
    rw [AuxNs6312.complex_norm_eq_lem_5, norm_prod]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hN (σ i) i)
  calc ‖N.det‖ = ‖∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, N (σ i) i‖ := by
        rw [Matrix.det_apply']
    _ ≤ ∑ σ : Equiv.Perm (Fin s), ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, N (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin s), ∏ i, K * m i := Finset.sum_le_sum fun σ _ => h_step_12338 σ
    _ = s.factorial * K ^ s * ∏ a', m a' := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276

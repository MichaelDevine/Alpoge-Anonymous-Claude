module
public import Proofs.WittSubspace.WittSubspaceNs66Poly94

@[expose] public section

namespace Arithmetic2.V.WittSubspaceNs66
open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
open Fintype (card)

theorem polynomial_rings_eq_lem_5720 : IsWittSubspaceEqPred1060 := by
  intro hU h_step_hyp_57022 coeff_ne_zero_of_val_lem h_mem_hyp_1406 h_step_hyp_44314 hch h_card_hyp_132 hinv p _ K σ ν _ _ _ _ _ _ ρ g δ l y hν hg hρ hp hy
  set e := Fintype.equivFin (σ ⊕ ν)
  have hf : ∀ i, (wittMvpolyPolyDef_76 e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold wittMvpolyPolyDef_76
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  obtain ⟨η, h_deg_mem_hyp_2, h_eventually_hyp_204⟩ := hinv p K (card (σ ⊕ ν)) (2 ^ l) (2 ^ δ) (wittMvpolyPolyDef_76 e ρ) hf
  obtain ⟨q, polynomial_rings_eq_lem_1442, hc, ht, hw, h_step_hyp_48792, hk⟩ :=
    hU p K σ ν ρ g δ l y e (hch p K).1 h_card_hyp_132 η h_deg_mem_hyp_2 hν hg hρ hp hy
  have ht' : ∀ b ∈ q.support, ∀ i, Finsupp.weight (wittSubspaceDef_192 p i) b ≤ (l + 10 * g + 10) * p ^ 2 ^ l :=
    fun b hb i => (ht b hb i).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨mvpolyPolyDef_234 p K e (2 ^ l) (l + 10 * g + 10) q, coeff_ne_zero_of_val_lem p K _ _ e _ _ q ht' polynomial_rings_eq_lem_1442,
    h_step_hyp_57022 p K _ _ e _ _ q hc ht', h_mem_hyp_1406 p K σ ν ρ l y _ _ e η h_eventually_hyp_204 q ht' hw hk, ?_⟩
  exact h_step_hyp_44314 p K ⟨(hch p K).2.1, (hch p K).2.2.1, (hch p K).2.2.2⟩ _ e l g _ _ _ q hg (by omega)
    (le_trans hg (by rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)))
    hc ht' hw h_step_hyp_48792

end Arithmetic2.V.WittSubspaceNs66

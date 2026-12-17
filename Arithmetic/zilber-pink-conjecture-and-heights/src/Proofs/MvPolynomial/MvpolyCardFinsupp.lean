module
public import Proofs.WittVector.WittMvpolyMatrix17

@[expose] public section

namespace aux_sym_5167.V.AuxNs391
open MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10678.AuxNs27 aux_sym_5167.aux_sym_10678.AuxNs5246
open Fintype (card)

theorem aux_lem_25603 : auxDef_9385 := by
  intro hU h_step_50472 aux_sym_8036 h_step_17180 h_step_39156 hch h_step_40890 hinv p _ K σ ν _ _ _ _ _ _ ρ g δ l y hν hg hρ hp hy
  set e := Fintype.equivFin (σ ⊕ ν)
  have hf : ∀ i, (wittMvpolyPrimeDef_52 e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold wittMvpolyPrimeDef_52
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  obtain ⟨η, h_step_13322, h_step_50157⟩ := hinv p K (card (σ ⊕ ν)) (2 ^ l) (2 ^ δ) (wittMvpolyPrimeDef_52 e ρ) hf
  obtain ⟨q, aux_sym_2439, hc, ht, hw, h_step_43182, hk⟩ :=
    hU p K σ ν ρ g δ l y e (hch p K).1 h_step_40890 η h_step_13322 hν hg hρ hp hy
  have ht' : ∀ b ∈ q.support, ∀ i, Finsupp.weight (aux_sym_1715 p i) b ≤ (l + 10 * g + 10) * p ^ 2 ^ l :=
    fun b hb i => (ht b hb i).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨mvpolyCoeffFinsuppDef_2 p K e (2 ^ l) (l + 10 * g + 10) q, aux_sym_8036 p K _ _ e _ _ q ht' aux_sym_2439,
    h_step_50472 p K _ _ e _ _ q hc ht', h_step_17180 p K σ ν ρ l y _ _ e η h_step_50157 q ht' hw hk, ?_⟩
  exact h_step_39156 p K ⟨(hch p K).2.1, (hch p K).2.2.1, (hch p K).2.2.2⟩ _ e l g _ _ _ q hg (by omega)
    (le_trans hg (by rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)))
    hc ht' hw h_step_43182

end aux_sym_5167.V.AuxNs391

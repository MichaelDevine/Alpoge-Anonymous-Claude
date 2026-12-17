module

public import Proofs.Galois.GaloisNumberFieldLog6
public import Proofs.Measure.MeasureGaloisNumberFieldLe109
public import Proofs.Galois.GaloisNumberFieldZmod4
public import Proofs.Galois.GaloisNumberFieldZmodLe3
public import Proofs.Measure.MeasurableMeasureGalois2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs3964

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem coprime_finset_ne_zero_lem (hH : AuxNs305.expNnrealDef_4 L) : ∀ aux_sym_6518 k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (aux_sym_7739 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → aux_sym_1797 → aux_sym_8728 E.w.D q) (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q'),
      E.cardDef_121 aux_sym_6518 aux_sym_7739 m q q' X aux_sym_7894 →
    ∀ f : κ → AuxNs2220 L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → aux_sym_7739 k = aux_sym_7739 k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
    ∀ (r N : ℕ), (∀ b V, E.algHomFinsetSumDef_4 (fun τ j => ∑ k₁ ∈ Finset.univ.filter (fun k₁ => aux_sym_7739 k₁ = b), f k₁ τ j) V ≤ r) →
      (r : ℝ) ≤ E.Z ^ 3 → E.AuxNs421 m r q' → q' = N * E.P ^ r → N.Coprime E.P →
      aux_sym_6129 (aux_sym_4518 Finset.univ (fun k₁ => E.ℛ.aux_sym_3555 (E.aux_sym_205 (f k₁)) q (X k₁)) ⊞₂ E.auxDef_12045 aux_sym_7739 X aux_sym_7894) (E.auxDef_5154 aux_sym_7739 N X aux_sym_7894) ≤
        E.logCardDef_10 κ q + (E.Z ^ k)⁻¹ := by
  intro aux_sym_6518 k
  obtain ⟨c₁, h₁⟩ := aux_sym_10207.AuxNs724.aux_decl_418 hH aux_sym_6518 (k + aux_sym_6518 + 1)
  obtain ⟨c₂, h₂⟩ := aux_sym_10207.AuxNs724.split hH aux_sym_6518 (k + 1)
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι κ _ _ _ _ aux_sym_7739 m q q' _ _ X aux_sym_7894 hF f hf hd r N ht hr hS hq hN
  have hM := h₁ E (hE.mono (le_max_left _ _)) aux_sym_7739 m q q' X aux_sym_7894 hF f hf hd
  have hSp := h₂ E (hE.mono (le_max_right _ _)) aux_sym_7739 m q q' X aux_sym_7894 hF f hf hd r N ht hr hS hq hN
  have hn := aux_sym_10207.AuxNs724.aux_le_lem_5192 E aux_sym_7739 m q q' X aux_sym_7894 aux_sym_6518 hF r N hq
  have hz : (0 : ℝ) < E.Z := by linarith [E.aux_sym_5516]
  have hz3 : (3 : ℝ) ≤ E.Z := by linarith [E.aux_sym_5516]
  have hlip := aux_le_lem_3977 (E.auxDef_5154 aux_sym_7739 N X aux_sym_7894)
    (aux_sym_4518 Finset.univ (fun k₁ => E.ℛ.aux_sym_3555 (E.aux_sym_205 (f k₁)) q (X k₁)) ⊞₂ E.auxDef_12045 aux_sym_7739 X aux_sym_7894)
    (E.finsetDef_131 aux_sym_7739 f q' aux_sym_7894 ⊞₂ E.auxDef_12045 aux_sym_7739 X aux_sym_7894)
  rw [aux_sym_876 (E.auxDef_5154 aux_sym_7739 N X aux_sym_7894), aux_sym_876 (E.auxDef_5154 aux_sym_7739 N X aux_sym_7894)] at hlip
  have hpk : (0 : ℝ) < E.Z ^ aux_sym_6518 := pow_pos hz _
  have e1 : E.Z ^ aux_sym_6518 * (E.Z ^ (k + aux_sym_6518 + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + aux_sym_6518 + 1 = (k + 1) + aux_sym_6518 by ring, pow_add]
    field_simp
  have e2 : 3 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have h3 : 3 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hz]; exact hz3
    rw [pow_succ, mul_inv]
    have hk : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg hz.le _)
    nlinarith
  have aux_sym_8200 : aux_sym_2804 (E.auxDef_5154 aux_sym_7739 N X aux_sym_7894) *
      dist (aux_sym_4518 Finset.univ (fun k₁ => E.ℛ.aux_sym_3555 (E.aux_sym_205 (f k₁)) q (X k₁)) ⊞₂ E.auxDef_12045 aux_sym_7739 X aux_sym_7894)
        (E.finsetDef_131 aux_sym_7739 f q' aux_sym_7894 ⊞₂ E.auxDef_12045 aux_sym_7739 X aux_sym_7894) ≤ 2 * (E.Z ^ (k + 1))⁻¹ := by
    calc _ ≤ (2 * E.Z ^ aux_sym_6518) * (E.Z ^ (k + aux_sym_6518 + 1))⁻¹ :=
          mul_le_mul hn hM dist_nonneg (by positivity)
      _ = 2 * (E.Z ^ (k + 1))⁻¹ := by rw [mul_assoc, e1]
  have := (abs_le.1 hlip).2
  linarith

end aux_sym_10207.AuxNs3964

end

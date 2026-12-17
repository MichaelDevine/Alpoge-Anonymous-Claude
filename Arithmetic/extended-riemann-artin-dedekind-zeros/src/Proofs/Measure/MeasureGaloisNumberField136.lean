module
public import Proofs.Measure.MeasureGaloisNumberField101
public import Proofs.Measure.MeasureGaloisNumberField45
public import Proofs.Measure.MeasureIntegrableIntegralEq73

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6758
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (a₀ a₁ : aux_sym_4209 L), aux_sym_4209.aux_sym_7508 E.g F.m a₀ → aux_sym_4209.aux_sym_7508 E.g F.m a₁ →
      (∀ τ j μ, a₀ τ j μ ≤ F.s τ j μ) → (∀ τ j μ, a₁ τ j μ ≤ F.s τ j μ) →
      aux_sym_2804 (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 a₀ F.q F.X ⊞₂ aux_sym_4518 Finset.univ fun k => E.ℛ.aux_sym_3555 a₁ F.q₁ (F.aux_sym_2741 k))) ≤
        E.Z ^ (κ + 3) := by
  intro κ
  obtain ⟨c₁, h₁⟩ := AuxNs1747.aux_le_lem_8655 (L := L)
  obtain ⟨c₂, h₂⟩ := AuxNs1747.aux_le_lem_9199 (L := L)
  obtain ⟨c₃, h₃⟩ := aux_le_lem_6974 (L := L)
  refine ⟨c₁ + c₂ + c₃, fun E hE F hM a₀ a₁ ha₀ ha₁ _ _ => ?_⟩
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have hT : (E.sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [E.sc.aux_sym_5686])
  have hi : ∀ (a : aux_sym_4209 L) (q : ℕ) [NeZero q] (X : aux_sym_1797 → aux_sym_8728 E.w.D q), E.AuxNs2627 F.m a q → AuxNs2909 X →
      aux_sym_2804 (E.ℛ.aux_sym_3555 a q X) ≤ 2 * E.Z ^ 2 := by
    intro a q _ X ha hX
    rw [← aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 E.S]
    have hsq := h₁ E (hE.mono (by omega)) F.m q a X ha hX
    have hg := h₂ E (hE.mono (by omega)) F.m a ha.2.2.2.1 ha.2.2.1
    have h0 := aux_sym_6881 (E.aux_sym_74 a q X)
    have h_step_1067 : E.Z ^ 3 + 1 ≤ (2 * E.Z ^ 2) ^ 2 := by nlinarith
    nlinarith
  have h_step_34073 := (h₃ E (hE.mono (by omega)) F).1 F.y (by simp) F.q₁ (by simp)
  have hU := aux_lem_6457 F
  have hx := hi a₀ F.q F.X ⟨F.fld_1701, F.m_le_n, F.fld_90, ha₀, F.adm⟩ hU.1
  have hk : ∀ k, aux_sym_2804 (E.ℛ.aux_sym_3555 a₁ F.q₁ (F.aux_sym_2741 k)) ≤ 2 * E.Z ^ 2 := fun k =>
    hi a₁ F.q₁ (F.aux_sym_2741 k) ⟨F.fld_1701, F.m_le_n, F.fld_90, ha₁, h_step_34073.2.2.2.2⟩
      (MeasureIntegrableNs13.aux_lem_16696 E hU.2.1 k)
  rw [aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 E.S]
  have h1 := aux_sym_9833.AuxNs1673.aux_le_lem_1798 (E.ℛ.aux_sym_3555 a₀ F.q F.X) (aux_sym_4518 Finset.univ fun k => E.ℛ.aux_sym_3555 a₁ F.q₁ (F.aux_sym_2741 k))
  have h2 := (MeasureGaloisNs34.sum_le_lem_402 Finset.univ fun k => E.ℛ.aux_sym_3555 a₁ F.q₁ (F.aux_sym_2741 k)).trans
    (Finset.sum_le_card_nsmul _ _ _ fun k _ => hk k)
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at h2
  have h_step_45489 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have hQ : (0 : ℝ) ≤ E.Z ^ 2 := by positivity
  have e1 : (F.M : ℝ) * (2 * E.Z ^ 2) ≤ E.Z ^ κ * (2 * E.Z ^ 2) :=
    mul_le_mul_of_nonneg_right hM (by positivity)
  have e2 : 2 * E.Z ^ 2 ≤ E.Z ^ κ * (2 * E.Z ^ 2) := le_mul_of_one_le_left (by positivity) h_step_45489
  have aux_sym_7858 : E.Z ^ κ * (4 * E.Z ^ 2) ≤ E.Z ^ κ * E.Z ^ 2 * E.Z := by
    have : 0 ≤ E.Z ^ κ * E.Z ^ 2 := by positivity
    nlinarith
  have aux_sym_755 : E.Z ^ (κ + 3) = E.Z ^ κ * E.Z ^ 2 * E.Z := by ring
  rw [aux_sym_755]
  linarith

end aux_sym_10207.AuxNs3964.AuxNs6758

end

module

public import Proofs.Measure.MeasureGaloisNumberField5
public import Proofs.Measure.MeasureExists

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2857
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_32868 {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] {X : aux_sym_1797 → A}
    {Y : aux_sym_1797 → B} {T : aux_sym_1797 → C} {H : aux_sym_1797 → D} (h : AuxNs2909 fun ω => ((X ω, Y ω, T ω), H ω)) :
    AuxNs2909 fun ω => (X ω, Y ω, H ω, T ω) :=
  aux_sym_1069.aux_lem_17925 h
    { toFun := fun p => (p.1.1, p.1.2.1, p.2, p.1.2.2)
      invFun := fun p => ((p.1, p.2.1, p.2.2.2), p.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem le_of_dist_lem_31 {V : Type*} [MetricSpace V] [aux_sym_10020 V] [AuxNs355 V] (A B F : V) (M δ N : ℝ)
    (hd : dist A B ≤ δ) (hm : |aux_sym_6129 F B - M| ≤ δ) (hN : aux_sym_2804 F ≤ N) : aux_sym_6129 A F ≤ M + δ + N * δ := by
  have h1 := abs_le.1 (aux_sym_10020.aux_le_lem_3977 F A B)
  have h2 := abs_le.1 hm
  have h3 : aux_sym_2804 F * dist A B ≤ N * δ := mul_le_mul hN hd dist_nonneg ((aux_sym_10020.aux_sym_6881 F).trans hN)
  rw [aux_sym_10020.aux_sym_876 A F]
  linarith [h1.2, h2.2]

theorem card_le_lem_403 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (s₀ s₁ : aux_sym_4209 L) (b : ν → aux_sym_4209 L)
      (X : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e))
      (T : ν → aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.AuxNs2627 m s₀ (E.P ^ e) → E.AuxNs2627 m s₀ (E.P ^ e * E.Υ ^ 2) → E.AuxNs2627 m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.AuxNs2627 m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.AuxNs2627 m (b z) (E.P ^ e)) →
      E.AuxNs2658 m r (E.Z ^ k')⁻¹ s₀ → E.AuxNs2658 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (b z)) →
      E.AuxNs421 m r (E.P ^ e) → E.AuxNs421 m r (E.P ^ e * E.Υ ^ 4) →
      AuxNs2909 (fun ω => (X ω, Y ω, fun z => T z ω)) → aux_sym_2804 (E.S.aux_sym_7528 X) ^ 2 ≤ E.Z ^ (2 * κ + 8) →
      aux_sym_6129 (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 X Y) ⊞₂ E.ℛ.aux_sym_3555 s₀ _ Y ⊞₂ E.finsetDef_88 b (fun _ => E.P ^ e) T)) (E.S.aux_sym_7528 X) ≤
        sumDef_210 m s₀ + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := star (L := L) κ (k + κ + 5)
  refine ⟨k₁, c₁, ?_⟩
  intro E hE ν _ _ m r e s₀ s₁ b X Y T hν hr aux_sym_8919 hs f₁ f₂ f₃ f₄ fb r₀ r₁ aux_sym_8370 h_step_22274 h_step_11766 hU hF
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  obtain ⟨H, hH⟩ := AuxNs1842.aux_exists_lem_9 (Θ := aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) _ hU
  obtain ⟨hd, hm⟩ := h₁ E hE m r e s₀ s₁ b X Y H T hν hr aux_sym_8919 hs f₁ f₂ f₃ f₄ fb r₀ r₁ aux_sym_8370 h_step_22274 h_step_11766
    (aux_lem_32868 hH)
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have hW : (1 : ℝ) ≤ E.Z ^ (κ + 4) := one_le_pow₀ (by linarith)
  have hN : aux_sym_2804 (E.S.aux_sym_7528 X) ≤ E.Z ^ (κ + 4) := by
    have h2 : E.Z ^ (2 * κ + 8) = (E.Z ^ (κ + 4)) ^ 2 := by ring
    rw [h2] at hF
    nlinarith [aux_sym_10020.aux_sym_6881 (E.S.aux_sym_7528 X)]
  have key := le_of_dist_lem_31 _ _ _ _ _ _ hd hm hN
  have hz : 0 < E.Z ^ k := by positivity
  have h_step_1054 : 0 < E.Z := by linarith
  have hk₁ : E.Z ^ (k + κ + 5) = E.Z ^ k * (E.Z ^ (κ + 4) * E.Z) := by ring
  have aux_sym_1113 : 1 + E.Z ^ (κ + 4) ≤ E.Z ^ (κ + 4) * E.Z := by nlinarith
  have h_step_41736 : (1 + E.Z ^ (κ + 4)) * (E.Z ^ (k + κ + 5))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [hk₁]
    calc (1 + E.Z ^ (κ + 4)) * (E.Z ^ k * (E.Z ^ (κ + 4) * E.Z))⁻¹
        ≤ (E.Z ^ (κ + 4) * E.Z) * (E.Z ^ k * (E.Z ^ (κ + 4) * E.Z))⁻¹ :=
          mul_le_mul_of_nonneg_right aux_sym_1113 (by positivity)
      _ = (E.Z ^ k)⁻¹ := by
          have h0 : E.Z ^ (κ + 4) * E.Z ≠ 0 := by positivity
          field_simp
  linarith [key, h_step_41736]

end aux_sym_10207.AuxNs3964.AuxNs2857

end

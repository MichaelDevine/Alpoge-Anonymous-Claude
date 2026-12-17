module
public import Proofs.Measure.MeasureGaloisNumberField367
public import Proofs.Measure.MeasureGaloisNumberField296
public import Proofs.Measure.MeasureGaloisNumberFieldEq151
public import Proofs.Measure.MeasureGaloisNumberField334
public import Proofs.Measure.MeasureGaloisNumberField270
public import Proofs.Measure.MeasureGaloisNumberField286
public import Proofs.Measure.MeasureGaloisNumberField343

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_sym_1223 (hH : expNnrealDef_4 L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5427 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : aux_sym_360 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (aux_sym_4014 : ν → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (aux_sym_3172 : ℝ) (Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172), aux_sym_3172 ≤ (sc.T ^ 5)⁻¹ →
      K.algHomNnrealDef_10 aux_sym_4014 a → (Fintype.card ν : ℝ) ≤ aux_sym_5427 ^ 4 →
    ∀ X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ), AuxNs2909 (fun o γ => X γ o) → aux_sym_2804 (Λ.aux_sym_283 X) ^ 2 ≤ aux_sym_5427 ^ 6 →
    ∀ (pos aux_sym_8806 : κ → ν), Function.Injective pos → Function.Injective aux_sym_8806 → (∀ α β, pos α ≠ aux_sym_8806 β) →
      (∀ α, Λ.part (aux_sym_8806 α) = 0) →
    ∀ s : ℕ, aux_sym_1974 p ∣ s → (∀ α, s ∣ aux_sym_4014 (pos α) ∧ s ∣ aux_sym_4014 (aux_sym_8806 α)) →
    ∀ (hpos : ∀ α, K.logCardDef_6 (aux_sym_4014 (pos α))) (hft : ∀ α, K.logCardDef_6 (aux_sym_4014 (aux_sym_8806 α))),
      (∀ α, K.logCardDef_6 (aux_sym_4014 (pos α) / s)) → (∀ α, ((aux_sym_4014 (pos α) / s : ℕ) : ℝ) * K.Γ ≤ 2 * aux_sym_4014 (aux_sym_8806 α)) →
      (∀ α, (aux_sym_4014 (aux_sym_8806 α) : ℝ) * K.Γ ≤ aux_sym_4014 (pos α)) →
    ∀ (ω : ℕ) [NeZero ω] (W : κ → aux_sym_1797 → aux_sym_8728 w.D ω),
      AuxNs2909 (fun o => ((fun γ => X γ o), (fun α => W α o))) → s ∣ ω →
      (∀ α, (Fintype.card w.D : ℝ) * ω ≤ sc.τ * aux_sym_4014 (pos α) / 4) →
      aux_sym_6129 (w.auxDef_6224 p (Λ.aux_sym_283 X)) (w.auxDef_6224 p (K.U.aux_sym_10815 (fun α => aux_sym_4014 (aux_sym_8806 α)) (K.aux_lem_28808 hft) fun α => X (aux_sym_8806 α))) ≤
        aux_sym_6129 (w.auxDef_6224 p (K.U.aux_sym_10815 (fun α => aux_sym_4014 (pos α)) (K.aux_lem_28808 hpos) fun α => X (pos α)))
                 (w.auxDef_6224 p (Λ.aux_sym_283 (auxDef_5517 w X pos W))) +
          2 * Fintype.card κ * (4 * sc.T ^ (-9 : ℤ)) * aux_sym_2804 (w.auxDef_6224 p (Λ.aux_sym_283 X)) := by
  obtain ⟨c₂, hc₂⟩ := AuxNs4982.number_field_alg_hom_eq_zero_lem hH
  refine ⟨max c₂ 1000, le_max_right _ _, ?_⟩
  intro c hc cF hcF w sc g aux_sym_5427 σ p κ _ _ K ν _ _ aux_sym_4014 _ a aux_sym_3172 Λ _ _ _ X hX _ pos aux_sym_8806 h_step_34127 h_step_23420 hdisj aux_sym_6647 s hPs
    hs hpos hft h_step_55697 h_step_8943 h_step_24223 ω _ W h_step_16836 h_step_46620 _
  haveI : ∀ α, NeZero (aux_sym_4014 (pos α) / s) := fun α => ⟨(h_step_55697 α).1⟩
  obtain ⟨X₀, Z, h_step_36059, h_step_22601, h_step_14397, hpr⟩ := AuxNs4982.finset_card_le_lem_59 w aux_sym_4014 X pos aux_sym_8806 h_step_34127 h_step_23420 hdisj s hs ω W h_step_16836 h_step_46620
  have hconj := AuxNs4982.of_alg_hom_nnreal_lem_17 K Λ X hX aux_sym_8806 h_step_23420 aux_sym_6647 hft X₀ h_step_36059
  have hshift := AuxNs4982.of_alg_hom_nnreal_lem_10 K Λ X pos h_step_34127 hpos ω W h_step_16836
  have hc' : c₂ ≤ c := le_trans (le_max_left _ _) hc
  have h_step_43975 : ∀ α, aux_sym_4014 (pos α) / s * K.Γ ≤ 2 * aux_sym_4014 (aux_sym_8806 α) := fun α => by exact_mod_cast h_step_8943 α
  have hT : sc.T = aux_sym_5427 ^ 30 := K.T_eq
  have h_step_30095 : (100 : ℝ) ≤ aux_sym_5427 := K.fld_1559
  have h_step_37521 : g.β⁻¹ ≤ sc.τ := K.aux_sym_7415.1.1.2
  have h_step_49283 : sc.T ^ c ≤ g.β := K.aux_sym_7415.1.2.2.2.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by rw [hT]; exact one_le_pow₀ (by linarith)
  have h_step_10953 : (1 : ℝ) ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_49283
  have hP2 : 2 ≤ aux_sym_1974 p := p.1.P.2.two_le
  have hd : (Fintype.card w.D : ℝ) ≤ aux_sym_5427 := by
    have h2 : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ Fintype.card w.D ≤ (aux_sym_1974 p : ℝ) ^ Fintype.card w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hP2) _
    linarith [K.aux_sym_6155]
  have hΓ : (g.β * aux_sym_5427) ^ 3 ≤ (K.Γ : ℝ) := K.fld_2857
  have hτ : ∀ α, Fintype.card w.D * (aux_sym_4014 (aux_sym_8806 α) : ℝ) / aux_sym_4014 (pos α) ≤ sc.τ / 4 := by
    intro α
    have hq : (0 : ℝ) < aux_sym_4014 (pos α) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_step_39667 : (0 : ℝ) ≤ aux_sym_4014 (aux_sym_8806 α) := by positivity
    rw [div_le_iff₀ hq]
    have h_step_45884 : g.β * aux_sym_5427 ≥ 100 := by nlinarith
    have h_step_32201 : (g.β * aux_sym_5427) ^ 3 ≥ 4 * g.β * aux_sym_5427 := by
      have : (g.β * aux_sym_5427) ^ 3 = (g.β * aux_sym_5427) * (g.β * aux_sym_5427) ^ 2 := by ring
      nlinarith [mul_pos (by linarith : (0:ℝ) < g.β) (by linarith : (0:ℝ) < aux_sym_5427)]
    have hτ' : 4 * aux_sym_5427 ≤ sc.τ * K.Γ := by
      have h1 : (g.β : ℝ)⁻¹ * (4 * g.β * aux_sym_5427) = 4 * aux_sym_5427 := by field_simp
      have h2 : (g.β : ℝ)⁻¹ * (4 * g.β * aux_sym_5427) ≤ sc.τ * K.Γ :=
        mul_le_mul h_step_37521 (h_step_32201.le.trans hΓ) (by positivity) (by linarith [inv_pos.mpr (by linarith : (0:ℝ) < g.β)])
      linarith
    have h_step_2030 := h_step_24223 α
    have h_step_31128 : 0 ≤ sc.τ := le_trans (by positivity) h_step_37521
    nlinarith [mul_le_mul_of_nonneg_left h_step_2030 h_step_31128, mul_le_mul_of_nonneg_right hd h_step_39667]
  have h_step_40243 : ∀ α, aux_sym_297 (fun o => w.algHomDef_175 1 (AuxNs4982.auxDef_14196 w X pos W α) o ≠
      w.algHomDef_175 1 (X₀ α) o + (s : 𝓞 L) * w.algHomDef_175 1 (Z α) o) ≤ sc.τ / 4 := fun α => (hpr α).trans (hτ α)
  have hchain : dist (w.auxDef_6224 p (K.U.aux_sym_10815 (fun α => aux_sym_4014 (pos α)) (K.aux_lem_28808 hpos) (AuxNs4982.auxDef_14196 w X pos W)))
      (w.auxDef_6224 p (K.U.aux_sym_10815 (fun α => aux_sym_4014 (aux_sym_8806 α)) (K.aux_lem_28808 hft) X₀)) ≤
      Fintype.card κ * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨α₁⟩⟩
    · refine hc₂ c hc' cF w sc g aux_sym_5427 σ p κ K (fun α => aux_sym_4014 (aux_sym_8806 α)) (fun α => aux_sym_4014 (pos α)) hft hpos X₀
        (AuxNs4982.auxDef_14196 w X pos W) (fun α => aux_sym_4014 (pos α) / s) Z h_step_55697 h_step_43975 h_step_22601 h_step_14397 0 ?_ ?_ ?_
      · rw [K.frob, map_zero, zero_pow (NeZero.ne _)]
      · have : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
        rw [this]; simp; positivity
      · intro α; exact (hκ.false α).elim
    · refine hc₂ c hc' cF w sc g aux_sym_5427 σ p κ K (fun α => aux_sym_4014 (aux_sym_8806 α)) (fun α => aux_sym_4014 (pos α)) hft hpos X₀
        (AuxNs4982.auxDef_14196 w X pos W) (fun α => aux_sym_4014 (pos α) / s) Z h_step_55697 h_step_43975 h_step_22601 h_step_14397 (s : 𝓞 L) ?_ ?_ h_step_40243
      · rw [K.frob, map_natCast, (CharP.cast_eq_zero_iff (aux_sym_7243 p.1.P) (p.1.P : ℕ) s).mpr hPs]
        exact zero_pow (by omega)
      · have h1 : NumberField.house (((s : 𝓞 L) : L)) ≤ s := by
          have e1 : ((s : 𝓞 L) : L) = (s : L) * 1 := by simp
          have e2 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_pow (1 : L) 0
          rw [e1, NumberField.house_nat_mul, e2, mul_one]
        have hsq : s ≤ aux_sym_4014 (pos α₁) := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (hs α₁).1
        have aux_sym_1386 : (1 : ℝ) ≤ aux_sym_4014 (pos α₁) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
        have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by
          have : Nonempty w.D := (w.aux_decl_33 1).index_nonempty
          exact_mod_cast Fintype.card_pos
        have h_step_7959 : Real.log (aux_sym_4014 (pos α₁)) ≤ aux_sym_5427 := by
          have h0 : 0 ≤ Real.log (aux_sym_4014 (pos α₁)) := Real.log_nonneg aux_sym_1386
          nlinarith [(hpos α₁).2.2]
        have hle : 1 + NumberField.house (((s : 𝓞 L) : L)) ≤ 2 * aux_sym_4014 (pos α₁) := by
          have : (s : ℝ) ≤ aux_sym_4014 (pos α₁) := by exact_mod_cast hsq
          linarith
        have h_step_55469 : 0 < 1 + NumberField.house (((s : 𝓞 L) : L)) := by
          linarith [NumberField.house_nonneg (((s : 𝓞 L) : L))]
        calc Real.log (1 + NumberField.house (((s : 𝓞 L) : L))) ≤ Real.log (2 * aux_sym_4014 (pos α₁)) :=
              Real.log_le_log h_step_55469 hle
          _ = Real.log 2 + Real.log (aux_sym_4014 (pos α₁)) := Real.log_mul (by norm_num) (by linarith)
          _ ≤ 1 + aux_sym_5427 := by linarith [Real.log_two_lt_d9]
          _ ≤ sc.T ^ 2 := by
              have h_step_26710 : (aux_sym_5427 ^ 30) ^ 2 = aux_sym_5427 ^ 60 := by ring
              rw [hT, h_step_26710]
              have : aux_sym_5427 ≤ aux_sym_5427 ^ 60 := le_self_pow₀ (by linarith) (by norm_num)
              have : 1 + aux_sym_5427 ≤ aux_sym_5427 ^ 2 := by nlinarith
              have : aux_sym_5427 ^ 2 ≤ aux_sym_5427 ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
              linarith
  rw [hconj, hshift, aux_sym_876 _ (w.auxDef_6224 p (Λ.aux_sym_283 X))]
  have hab := aux_le_lem_3977 (w.auxDef_6224 p (Λ.aux_sym_283 X)) (w.auxDef_6224 p (K.U.aux_sym_10815 (fun α => aux_sym_4014 (aux_sym_8806 α)) (K.aux_lem_28808 hft) X₀))
    (w.auxDef_6224 p (K.U.aux_sym_10815 (fun α => aux_sym_4014 (pos α)) (K.aux_lem_28808 hpos) (AuxNs4982.auxDef_14196 w X pos W)))
  rw [dist_comm] at hab
  have hn : 0 ≤ aux_sym_2804 (w.auxDef_6224 p (Λ.aux_sym_283 X)) := dist_nonneg
  have h3 := mul_le_mul_of_nonneg_left hchain hn
  have h4 := (abs_le.mp hab).2
  nlinarith

end aux_sym_9833.Field.AuxNs305.AuxNs6869

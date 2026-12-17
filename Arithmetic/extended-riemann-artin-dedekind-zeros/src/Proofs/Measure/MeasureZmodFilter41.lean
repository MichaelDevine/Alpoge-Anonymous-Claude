module
public import Proofs.Measure.MeasureFilterExp8
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureZmodFilterLe10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

def zmodExpLogDef_2 : Prop :=
  ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ C₀ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c₀ sc g →
    aux_sym_4585 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → aux_sym_7357.auxDef_12108 sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → sc.n * Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ), kl ≤ i₀ → i₀ + aux_sym_2565 ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → aux_sym_2565 = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∃ 𝓔 : Finset (AuxStruct196 κ m → ℤ), 𝓔.Nonempty ∧ Function.Injective (finsetDef_400 𝓔 N) ∧
      (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
        AuxNs207.aux_sym_7087 (aux_sym_10576 (w := w) 𝓔 N ϖ R) (AuxNs207.nnreal_aux (5 * m : ℝ≥0) id (aux_sym_2578 𝓔 N ϖ R)) (aux_sym_7357.aux_decl_302 sc 6) ∧
        AuxNs207.AuxNs462 (aux_sym_2578 (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (aux_sym_7357.aux_decl_302 sc 7) ∧
        (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
          ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc N₁ (nnrealFinsetIndicatorDef_8 g i₀ kl aux_sym_2565 α), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
            Le (zmodFinsetDef_5 (𝓔 := 𝓔) (N₁ := N₁)) (aux_sym_2578 (w := w) 𝓔 N ϖ R)
              (AuxStruct302.smul (5 * m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302))
              (C * m ^ 3 * √(ε * κ) + aux_sym_7357.aux_decl_302 sc 7)) ∧
        ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q : auxDef_993 G κ m → ℕ) [∀ α, NeZero (q α)]
          (x : AuxNs269 → AuxStruct302 w (∀ α, ZMod (q α))) (ρ : AuxNs269 → ℕ) (δ' S Λ e : ℝ), (Fintype.card G : ℝ) ≤ sc.T →
          S ≤ sc.T ^ (1 / 1000 : ℝ) → Λ ≤ sc.T ^ (1 / 100 : ℝ) → (∀ v, (ρ v : ℝ) ≤ Θ) →
          (∀ α, (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 ≤ q α) →
          (∀ v, AuxNs207.AuxNs462 (x v) S Λ e) → ∀ (Rx : ℕ) (o : ℝ), (∀ v, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (x v)) (Rx / ϖ) o) →
          (∀ v, Le (zmodFinsetDef_19 𝓔 N) (x v)
            (AuxStruct302.aux_decl_151 fun _ : G => AuxNs207.nnreal_aux (ρ v : ℝ≥0) id (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N))) (δ' * √(Fintype.card (auxDef_993 G κ m)))) →
          ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
            ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : auxDef_993 G κ m, ZmodDistLogStruct2 w sc N₁ (nnrealFinsetIndicatorDef_8 g i₀ kl aux_sym_2565 (α.1.2, α.2)), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
            Le (zmodDef_292 (q := fun _ => N₁)) (nnrealDef_221 ϖ Rx x)
              (AuxNs207.add (AuxStruct302.aux_sym_8746 (5 * m + sum_aux_3 fun v => (ρ v : ℝ≥0))) (AuxStruct302.smul (5 * m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)))
              (C₀ * (C * m ^ 3 * √ε + δ' + e + o + aux_sym_7357.aux_decl_302 sc 7) * √(Fintype.card (auxDef_993 G κ m)))

private theorem log_le_lem_370 {n : ℕ} {Y Θ : ℝ} (hn : 1 ≤ n) (hΘ : 100 ≤ Θ) (h : n * Real.log Y ≤ Θ) :
    Real.log Y ≤ Θ := by
  rcases le_or_gt (Real.log Y) 0 with h0 | h0
  · linarith
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

theorem aux_lem_29016 (hF : expLogNnrealDef_2) (hH : aux_sym_9833.expNnrealDef_4) : zmodExpLogDef_2 := by
  obtain ⟨c₀, h_step_20283⟩ := aux_lem_7600 hF hH
  refine ⟨c₀, fun ce hce => ?_⟩
  obtain ⟨C, c, aux_sym_9197, hc1, hc⟩ := h_step_20283 ce hce
  obtain ⟨C₀, hu⟩ := zmod_exp_le_lem c₀ ce
  refine ⟨C₀, C, c, ?_⟩
  intro w sc g hR h_step_2235 hG h_step_29810 he hT ε Θ m κ hε aux_sym_3785 hη hκ hm hmn h_step_22233 h_step_14765 h_step_49939 hY hΘ h_step_36125 aux_sym_7601 ϖ i₀ kl aux_sym_2565 aux_sym_8910 h_step_22961 hϖ h_step_31036
    h_step_9585 N _ hN h_step_33088
  obtain ⟨𝓔, h_step_34279, hinj, aux_sym_2965, aux_sym_3246⟩ := hc w sc g hR h_step_2235 hG h_step_29810 he hT ε Θ m κ hε aux_sym_3785 hη hκ hm hmn h_step_22233 h_step_14765 h_step_49939 hY hΘ
    h_step_36125 aux_sym_7601 ϖ i₀ kl aux_sym_2565 aux_sym_8910 h_step_22961 hϖ h_step_31036 h_step_9585 N hN h_step_33088
  refine ⟨𝓔, h_step_34279, hinj, aux_sym_2965, fun R hR1 h_step_2433 => ?_⟩
  obtain ⟨hs, aux_sym_3024, h_step_24489⟩ := aux_sym_3246 R hR1 h_step_2433
  exact ⟨hs, aux_sym_3024, h_step_24489, hu C c aux_sym_9197 hc1 w sc g hR h_step_2235 hG h_step_29810 he hT ε Θ m κ hε aux_sym_3785 hη hκ hm hmn h_step_22233 h_step_14765 h_step_49939 (log_le_lem_370 (hm.trans hmn) hΘ hY) hΘ h_step_36125
    aux_sym_7601 ϖ i₀ kl aux_sym_2565 aux_sym_8910 h_step_22961 hϖ h_step_31036 h_step_9585 N hN h_step_33088 𝓔 h_step_34279 hinj aux_sym_2965 R hR1 h_step_2433 hs aux_sym_3024 h_step_24489⟩

end aux_sym_10207.AuxNs77

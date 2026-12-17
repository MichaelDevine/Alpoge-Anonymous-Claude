module
public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureFilterExpLe7
public import Proofs.Measure.MeasureZmodFilter10
public import Proofs.ZMod.ZmodNnreal9
public import Proofs.Measure.MeasureExpNnreal

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem exp_log_ne_zero_lem_12 (hTS : AuxNs77.zmodExpLogDef_2) (h_step_8873 : aux_sym_9833.expNnrealDef_4) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c₀ sc g →
    aux_sym_4585 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → aux_sym_7357.auxDef_12108 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r k : ℕ), 1 ≤ r → k ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.aux_sym_2084 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →

      sc.ω.AuxNs6603 (Θ ^ (-(A : ℝ))) fun P =>
        distDef_23 (Θ ^ (-(A : ℝ))) (zmodDef_54 (w := w) sc.n (aux_sym_305.aux_decl_837 r k (aux_sym_305.aux_sym_3755 r (r - k) k (finsetSumDef_115 g f))) P)
          (aux_sym_10693 sc.n ϖ r 0 g f P) := by
  obtain ⟨aux_sym_6792, hP⟩ := MeasureFilterNs15.exp_log_ne_zero_lem_7 hTS h_step_8873
  obtain ⟨h_step_42461, hO⟩ := MeasureZmodNs94.order hTS h_step_8873
  refine ⟨max aux_sym_6792 h_step_42461, fun ce hce A => ?_⟩
  obtain ⟨A', h_step_51363, h_step_27837⟩ := hO ce ((le_max_right _ _).trans hce) A
  obtain ⟨C, h_step_13564, hP'⟩ := hP ce ((le_max_left _ _).trans hce) A'
  refine ⟨C, max h_step_13564 h_step_51363, ?_⟩
  intro w sc g hR hW hG hT hΛ he Θ r k h1 hk hrn h_step_8765 h_step_40367 h_step_41210 h_step_55190 hβ hη ϖ i₀ hC hK hϖ f hf ht
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have h_step_10953 : (1 : ℝ) ≤ g.β := (one_le_pow₀ aux_sym_9572).trans hW.2.2.1
  have h_step_45884 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := (one_le_pow₀ h_step_45884).trans hG
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have aux_sym_5687 : ∀ c' : ℕ, c' ≤ max h_step_13564 h_step_51363 → aux_sym_4585 c' sc g sc.T := fun c' hc => aux_sym_4585.aux_lem_21635 hW aux_sym_9572 hc
  have mG : ∀ c' : ℕ, c' ≤ max h_step_13564 h_step_51363 → (g.β * sc.T) ^ c' ≤ sc.G := fun c' hc =>
    (pow_le_pow_right₀ h_step_45884 hc).trans hG
  have h_step_23467 : ∀ c' : ℕ, c' ≤ max h_step_13564 h_step_51363 → sc.G ^ c' ≤ sc.ω.Λ := fun c' hc =>
    (pow_le_pow_right₀ aux_sym_4939 hc).trans hΛ
  have mΘ : ∀ c' : ℕ, c' ≤ max h_step_13564 h_step_51363 → Θ ^ c' ≤ sc.T := fun c' hc =>
    (pow_le_pow_right₀ h_step_36657 hc).trans h_step_41210
  have h_step_50477 := hP' w sc g (AuxNs1240.mono (le_max_left _ _) hR) (aux_sym_5687 _ (le_max_left _ _)) (mG _ (le_max_left _ _)) hT
    (h_step_23467 _ (le_max_left _ _)) he Θ r k h1 hk hrn h_step_8765 h_step_40367 (mΘ _ (le_max_left _ _)) h_step_55190 hβ hη ϖ i₀ hC hK hϖ f hf ht
  exact h_step_27837 w sc g (AuxNs1240.mono (le_max_right _ _) hR) (aux_sym_5687 _ (le_max_right _ _)) (mG _ (le_max_right _ _)) hT
    (h_step_23467 _ (le_max_right _ _)) he Θ r k h1 hk hrn h_step_8765 h_step_40367 (mΘ _ (le_max_right _ _)) h_step_55190 hβ hη ϖ i₀ hK hϖ f hf ht h_step_50477

end aux_sym_10207.aux_sym_142

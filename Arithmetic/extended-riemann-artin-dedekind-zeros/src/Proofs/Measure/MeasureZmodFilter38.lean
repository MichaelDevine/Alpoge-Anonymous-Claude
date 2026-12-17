module
public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasurableMeasureZmod34
import Proofs.Measure.MeasureZmodFilter6
import Proofs.Measure.MeasurableMeasureZmod20
import Proofs.Measure.MeasureZmodFilterLe31

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.AuxNs4769
open aux_sym_10207.aux_sym_142
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

def zmodExpLogDef : Prop := ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c₀ sc g →
    aux_sym_4585 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → aux_sym_7357.auxDef_12108 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.aux_sym_2084 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∃ (Q q₁ : ℕ) (_ : NeZero Q) (_ : NeZero q₁) (ξ : AuxStruct302 w (∀ _ : Unit × Fin (m + 1), ZMod Q))
      (y : AuxStruct302 w (∀ _ : Unit × Fin (m + 1), ZMod q₁)) (τ' δ ε o Z : ℝ),
      100 ≤ Z ∧ Z ^ 1000000 ≤ sc.T ∧ sc.n * Real.log sc.Y ≤ Z ∧ sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ ∧
      0 < τ' ∧ τ' ≤ sc.τ ∧ 10 * sc.Y ^ sc.n ≤ τ' * q₁ ∧ Real.log q₁ ≤ Z ∧
      (q₁ : ℝ) ≤ τ' * Q ∧ Real.log Q ≤ Z ∧
      ((((5 * r - k : ℕ) : ℝ≥0)) : ℝ) ≤ Z ∧ (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ Z ∧
      Le zmodDef_292 ξ (AuxStruct302.auxDef_12680 (AuxStruct302.aux_decl_151 fun _ : Unit × Fin (m + 1) => AuxStruct302.aux_sym_8746 ((5 * r - k : ℕ) : ℝ≥0)) y) δ ∧
      o ≤ sc.T ^ (-(1 / 400 : ℝ)) ∧ AuxNs207.AuxNs243 ξ (sc.G ^ 5) (sc.G ^ 31) o ∧ AuxNs207.AuxNs243 y (sc.G ^ 5) (sc.G ^ 31) o ∧
      auxDef_258 sc τ' ξ (aux_sym_10693 sc.n ϖ m k g f) ε ∧
      auxDef_258 sc τ' y (fun P E => if h : 7 ≤ (P : ℕ) then aux_sym_9833.Cone.aux_decl_413 (w.sys P h) sc.n
        (fun i => (5 * m : ℝ≥0) • AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ ((0 : Fin 1), i))
        (fun o i => E o ((), i)) else 0) ε ∧
      2 * ε + aux_sym_7357.aux_decl_302 sc 6 ≤ Θ ^ (-(A : ℝ)) ∧ δ + 4 * ε + 4 * o + aux_sym_7357.aux_decl_302 sc 6 ≤ Θ ^ (-(A : ℝ))

theorem exp_log_ne_zero_lem_13 (h_step_20283 : zmodExpLogDef) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c₀ sc g →
    aux_sym_4585 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → aux_sym_7357.auxDef_12108 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.aux_sym_2084 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
      sc.ω.AuxNs6603 (Θ ^ (-(A : ℝ))) fun P =>
        distDef_23 (Θ ^ (-(A : ℝ))) (aux_sym_10693 sc.n ϖ m k g f P) (zmodDef_80 (w := w) r m k sc.n g i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ P) := by
  obtain ⟨c₀, h_step_20283⟩ := h_step_20283
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨C, c, hc⟩ := h_step_20283 ce hce A
  refine ⟨C, c, ?_⟩
  intro w sc g hR h_step_2235 hG h_step_50137 h_step_29810 he Θ r m k hm aux_sym_1068 hrn h_step_8765 hΘ aux_sym_7601 h_step_55190 hβ hη ϖ i₀ hi₀ h_step_19059 hϖ f hf hft
  obtain ⟨Q, q₁, _, _, ξ, y, τ', δ, ε, o, Z, aux_sym_5944, hZT, h_step_36645, hΛ, hτ, h_step_52148, aux_sym_1386, h_step_22283, hQ, h_step_28002, hθ, h_step_34771, hle, ho,
    h_step_25288, hyR, hξ, hy, aux_sym_3785, hε2⟩ := hc w sc g hR h_step_2235 hG h_step_50137 h_step_29810 he Θ r m k hm aux_sym_1068 hrn h_step_8765 hΘ aux_sym_7601 h_step_55190 hβ hη ϖ i₀
      hi₀ h_step_19059 hϖ f hf hft
  have hmn' : m ≤ sc.n := by omega
  have h_step_45840 := fun P => of_nnreal_lem_228 (w := w) sc.n ϖ m k g hf P
  have h_step_40408 := fun P => zmod_nnreal_le_lem_5 (w := w) sc.n m hmn' g i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ P
  have hD := aux_sym_6058.finset_of_zmod_log_lem_2 (σ := Unit × Fin (m + 1)) (Q := fun _ => Q) (q := fun _ => q₁) h_step_50137 he hΛ aux_sym_5944 hZT
    h_step_36645 hτ h_step_52148 h_step_34771 (fun _ => aux_sym_1386) (fun _ => h_step_22283) (fun _ => hQ) (fun _ => h_step_28002) _ hθ hle ho h_step_25288 hyR h_step_45840 h_step_40408 hξ hy
  have h_step_51935 : 0 < Θ ^ (-(A : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have hmn : m ≤ sc.n := by omega
  unfold AuxNs26.AuxNs6603 at hD ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P) (hD.trans aux_sym_3785)
  intro P
  simp only [Finset.mem_filter]
  refine fun ⟨h_step_32314, h_step_43576⟩ => ⟨h_step_32314, fun hP => h_step_43576 ?_⟩
  by_cases h7 : 7 ≤ (P : ℕ)
  · refine of_zmod_nnreal_lem_11 r m k sc.n g i₀ _ _ P h7 hmn ?_
    intro E E' hE
    have := hP E E' hE
    simp only [dif_pos h7] at this
    exact this.trans hε2
  · intro E E' hE
    simp only [aux_sym_10693, zmodDef_80, dif_neg h7, dist_self]
    exact h_step_51935.le

end aux_sym_10207.aux_sym_142.AuxNs4769

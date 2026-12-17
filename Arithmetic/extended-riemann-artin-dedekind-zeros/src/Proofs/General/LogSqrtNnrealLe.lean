module
public import Proofs.General.ExpLogSqrt5
public import Proofs.Topology.ZmodFilterLog6
public import Proofs.General.ExpLogSqrtLe11
public import Proofs.General.ExpLogNnreal5
public import Proofs.General.LogNnrealDefs3
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasurableMeasureZmod34

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs259

open Classical

theorem aux_decl_824 (hH : aux_sym_9833.expNnrealDef_4) (hT : AuxNs77.zmodExpLogDef_2) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce →
    ∀ C₀ β : ℝ, 0 < C₀ → 0 < β → β ≤ 1 / 20 → ∃ h_step_18415 : ℝ, 0 < h_step_18415 ∧ ∀ aux_sym_2031 : ℝ,
    ∃ C C' : ℝ, aux_sym_2031 ≤ C ∧ 0 < C' ∧ ∀ ϑ A : ℝ, 0 < ϑ → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ,
    ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∃ N eq eq₁ : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ x ^ a' ∧ eq₁ ≤ eq ∧
      (aux_sym_2031 + 2 * h_step_18415) * n * Real.log n ≤ eq₁ * Real.log 2 ∧ (eq : ℝ) * Real.log 2 ≤ C * n * Real.log n ∧
    ∀ (w : AuxNs1686) (sc : AuxStruct286) (h U : ℝ), AuxNs4777.LogStruct9 ce c B x sc h → n ≤ sc.n → sc.n ≤ 2000 * n →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (AuxNs5245 w sc h η β n (Fin ⌈((n : ℝ) ^ (-h_step_18415))⁻¹ ^ 2⌉₊ × Fin N) (2 ^ eq) (2 ^ eq₁)
        (auxDef_1765 η n) ⌊Real.log ((n : ℝ) ^ (-h_step_18415)) / η⌋
        (C' * h * Fintype.card (auxDef_2033 ⌈((n : ℝ) ^ (-h_step_18415))⁻¹ ^ 2⌉₊ N n) * n ^ 2 * Real.log n)
        ((n : ℝ) ^ 2 * Real.sqrt (Fintype.card (auxDef_2033 ⌈((n : ℝ) ^ (-h_step_18415))⁻¹ ^ 2⌉₊ N n)))
        (sc.T ^ (-(4 / 5 : ℝ)))
        (Real.sqrt (C' * Fintype.card (auxDef_2033 ⌈((n : ℝ) ^ (-h_step_18415))⁻¹ ^ 2⌉₊ N n) * n * Real.log n))
        (3 * sc.n * Real.log sc.Y) U (x ^ (-A)) ((n : ℝ) ^ (-C₀))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ)))) := by
  obtain ⟨h_step_15061, hW⟩ := aux_sym_5317 hH hT
  refine ⟨max h_step_15061 20, fun ce hce C₀ β hC₀ hβ hβ' => ?_⟩
  obtain ⟨h_step_18415, h_step_10439, hW⟩ := hW ce (le_trans (le_max_left _ _) hce) C₀ β hC₀ hβ hβ'
  refine ⟨h_step_18415, h_step_10439, fun aux_sym_2031 => ?_⟩
  obtain ⟨C, aux_sym_10149, h_step_4739, h_step_24630⟩ := choice h_step_18415 h_step_10439 aux_sym_2031
  obtain ⟨C', hC', hW⟩ := hW aux_sym_10149
  refine ⟨C, C', h_step_4739, hC', fun ϑ A aux_sym_4395 => ?_⟩
  obtain ⟨h₀, hh₀, C₁, K, c₀, hW⟩ := hW ϑ A aux_sym_4395
  refine ⟨h₀, hh₀, fun a => ?_⟩
  obtain ⟨a', c, -, h_step_24630⟩ := h_step_24630 ϑ h₀ a aux_sym_4395 hh₀ C₁ K c₀
  refine ⟨a', c, fun B => ?_⟩
  obtain ⟨x₀, h_step_24630⟩ := h_step_24630 ce (le_trans (le_max_right _ _) hce) B
  obtain ⟨x₁, hW⟩ := hW B
  refine ⟨max x₀ x₁, fun x hx η hη₁ hη₂ n hn₁ hn₂ => ?_⟩
  obtain ⟨N, eq, eq₁, hN₁, h_step_55367, heq, h_step_12373, h_step_31004, h_step_24630⟩ :=
    h_step_24630 x (le_trans (le_max_left _ _) hx) η hη₁ hη₂ n hn₁ hn₂
  refine ⟨N, eq, eq₁, hN₁, h_step_55367, heq, h_step_12373, h_step_31004, fun w sc h U hS hn₃ hn₄ hU₁ hU₂ => ?_⟩
  obtain ⟨Θ, kl, aux_sym_2565, aux_sym_7106, R, W, hSt, aux_sym_8098, hR, aux_sym_3331, hq₁, hq, h_step_49558, h_step_31419, hY, hK₁, hK₂⟩ :=
    h_step_24630 sc h hS hn₃ hn₄
  exact hW x w sc h η _ Θ U n _ kl aux_sym_2565 aux_sym_7106 R W N (2 ^ eq) (2 ^ eq₁) (le_trans (le_max_right _ _) hx) hSt rfl
    hn₁ hn₂ hn₃ hn₄ hη₂ aux_sym_8098 hR aux_sym_3331 hq₁ hq h_step_49558 h_step_31419 hY hU₁ hU₂ hN₁ hK₁ hK₂

end aux_sym_10207.Base

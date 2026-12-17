import Proofs.Integration.IntegralIntermediateFieldNumberField
import Proofs.Submodule.SubmoduleLinearMapExp

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open AuxNs6225 AuxNs6225.AuxStruct29 AuxNs6225.AuxStruct29.aux_sym_4585
open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem aux_sym_2266 : auxDef_11528 := by
  intro T
  refine ⟨fun g => ⌈(2 * g - 2 : ℝ) * (4 * ((2 * 2 - 1) * (g - 1)) + 5 : ℕ)⌉₊, by fun_prop, fun g => ?_⟩
  have hA := Loc.AuxNs2861.aux_lem_21987 T g
  obtain ⟨A, eA⟩ : ∃ A, A = (2 * g - 2 : ℝ) * (4 * dim g 2 + 5 : ℕ) := ⟨_, rfl⟩
  dsimp only
  rw [← eA] at hA ⊢
  intro L Ω F _ _ _ _ _ _ t ht X β hg2 s b hb hg r J κ u ξ G q δ θ hδ hθ hξ hc hc' ε hε
  obtain ⟨S, M, P, w, h3, h_step_54981, h4⟩ := hA L Ω F t ht X β hg2 s b hb hg r κ.ν κ.m u ξ G q κ.α δ θ κ.aux_le_lem_5012 κ.aux_lt_lem_22
    κ.aux_le_lem_980 κ.aux_sym_2839 hδ hθ hξ hc hc' ε hε
  refine ⟨S, M, P, w, h3, h_step_54981, h4.trans ?_⟩
  rw [AuxNs75.z]
  have : A * δ ≤ (⌈A⌉₊ : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.le_ceil A) hδ
  linarith

end aux_sym_5167.aux_sym_7037

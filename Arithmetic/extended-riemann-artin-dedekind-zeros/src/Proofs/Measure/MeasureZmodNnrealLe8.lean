module
public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Measure.MeasureZmodDist41
public import Proofs.Measure.MeasureZmodExpLe6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem zmod_nnreal_le_lem_2 (hH : expNnrealDef_4) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : AuxNs1686), distDef_18 w.A →
    ∀ (sc : AuxStruct286) (g : aux_sym_6503) (S z : ℝ), aux_sym_7899 c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.AuxNs3805 sc (q α) (a α)) (ch : Finset σ) (q' aux_sym_9563 : σ → ℕ) [∀ α, NeZero (q' α)]
      [∀ α, NeZero (aux_sym_9563 α)] (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) → (∀ α ∈ ch, aux_sym_9563 α = finsetProdDef_17 Q A α) →
      (∀ α ∈ ch, (aux_sym_9563 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∀ (X₁ : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1)) (E : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (aux_sym_9563 k.1))
      (X' : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q' k.1)), AuxNs2909 (fun ω k => (X₁ k ω, E k ω, X' k ω)) →
    ∀ j, w.auxDef_10495 (Q j) (w.zmodNnrealDef_11 N J (zmodFinsetDef_18 ch X₁ E X'))
          (w.aux_decl_8 N (expDef_80 sc g) Ω (Q j) (A j) (zmodFinsetDef_18 ch X₁ E X')) -
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 ≤
      w.auxDef_10495 (Q j) (w.zmodNnrealDef_11 N J (zmodFinsetDef_18 ch X₁ E X'))
        ((expDef_80 sc g).toNNReal • w.zmodFinsetDef_3 ch X₁ E) := by
  obtain ⟨c1, h1⟩ := zmod_nnreal_le_lem hH
  obtain ⟨c2, h2⟩ := zmod_nnreal_le_lem_4 hH
  refine ⟨max c1 c2, ?_⟩
  intro c' hc' w hw sc g S z hm σ _ _ N a q Ω _ hfr J ch q' aux_sym_9563 _ _ m Q A hQ h_step_49029 hA h_step_45970 h_step_48168 X₁ E X' hU j
  have e1 := h1 c' (le_trans (le_max_left _ _) hc') w hw sc g S z hm σ N a q Ω hfr J ch q' aux_sym_9563 m Q A hQ h_step_49029 hA
    h_step_45970 h_step_48168 X₁ E X' hU j
  have e2 := h2 c' (le_trans (le_max_right _ _) hc') w hw sc g S z hm σ N a q Ω hfr J ch q' aux_sym_9563 m Q A hQ h_step_49029 hA
    h_step_45970 h_step_48168 X₁ E X' hU j
  have hsplit : ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 =
      ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) + ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) := by ring
  rw [hsplit]
  linarith

end aux_sym_10207

module
public import Proofs.NumberField.NumberFieldMod13
public import Mathlib.Computability.Ackermann

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6654

open NumberField Module

theorem aux_lem_11151 {C C' : ℕ → ℕ → ℕ → ℕ} (h : intermediateFieldNumberFieldFinrankDef_20 C)
    (hC : ∀ g n d, C g n d ≤ C' g n d) : intermediateFieldNumberFieldFinrankDef_20 C' := by
  intro g n d K _ A hd hg aux_sym_10215 S hS m hm
  refine (h g n d K A hd hg aux_sym_10215 S hS m hm).trans (EReal.coe_le_coe_iff.mpr ?_)
  have : (C g n d : ℝ) ≤ C' g n d := by exact_mod_cast hC g n d
  linarith

def auxDef_13551 (r x : ℕ) : ℕ := ack r (x + 5)

def auxDef_13177 : Prop :=
  ∀ (r : ℕ) (M₁ : ℕ → ℕ → ℕ) (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (L₁ L₂ R : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ)
    (b : ℕ → ℕ → ℝ), r ≤ 26 → (∀ g n, M₁ g n ≤ auxDef_13551 r (g + n)) →
    (∀ g n M d, C₁ g n M d ≤ auxDef_13551 r (g + n + M + d)) → (∀ g, L₁ g ≤ auxDef_13551 r g) →
    (∀ g, L₂ g ≤ auxDef_13551 r g) → (∀ g, R g ≤ auxDef_13551 r g) →
    (∀ g M, N g M ≤ auxDef_13551 r (g + M)) → (∀ g M, δ g M ≤ auxDef_13551 r (g + M)) →
    (∀ g M, 1 ≤ b g M * auxDef_13551 r (g + M)) → ∀ g n d,
      finsetSumDef_45 (fun g n => M₁ g n * ((L₁ g * L₂ g * R g) * (L₁ g * L₂ g * R g)))
        (fun g n M d => C₁ g n M d + ⌈logSqrtDef_9 N δ b g M d⌉₊) auxDef_11521
        logDef_144 g n d ≤ ack 40 (g + n + d + 5)

theorem aux_lem_13445 (hA : auxDef_13177) {r : ℕ} {M₁ : ℕ → ℕ → ℕ}
    {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L₁ L₂ R : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (hθ : numberFieldMatrixFinrankDef_7 M₁ C₁) (hP : auxDef_6070 L₁ N) (hT : auxDef_5499 L₂ δ b)
    (hR : ∀ g, 0 < R g) (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → numberFieldMvpolyMatrixDef_8 g M hM)
    (hD : auxDef_4270) (hb : intermediateFieldNumberFieldMatrixDef_7) (hgen : intermediateFieldNumberFieldMvpolyDef_17)
    (h_step_9363 : matrixDetRingHomDef_13) (hr : r ≤ 26) (h_step_54465 : ∀ g n, M₁ g n ≤ auxDef_13551 r (g + n))
    (h_step_4662 : ∀ g n M d, C₁ g n M d ≤ auxDef_13551 r (g + n + M + d))
    (h_step_31857 : ∀ g, L₁ g ≤ auxDef_13551 r g) (h_step_43098 : ∀ g, L₂ g ≤ auxDef_13551 r g)
    (h_step_33566 : ∀ g, R g ≤ auxDef_13551 r g) (bN : ∀ g M, N g M ≤ auxDef_13551 r (g + M))
    (aux_sym_4334 : ∀ g M, δ g M ≤ auxDef_13551 r (g + M)) (aux_sym_1749 : ∀ g M, 1 ≤ b g M * auxDef_13551 r (g + M)) :
    intermediateFieldNumberFieldFinrankDef_20 fun g n d => ack 40 (g + n + d + 5) :=
  aux_lem_11151 (aux_lem_659 hθ hP hT hR hC hD hb hgen h_step_9363)
    (hA r M₁ C₁ L₁ L₂ R N δ b hr h_step_54465 h_step_4662 h_step_31857 h_step_43098 h_step_33566 bN aux_sym_4334 aux_sym_1749)

end aux_sym_5167.aux_sym_6953.AuxNs6654

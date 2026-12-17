module
public import Proofs.Measure.MeasureNnreal13

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs5455
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

def auxDef_11608 (η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (s : ℕ) : ℝ :=
  ∑ ℓ : Λ, (aux_sym_2427.aux_decl_583 fun j => f ℓ j + s - m).wt η m 0 (logDef_54 η)

def logNnrealDef_7 (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (θ : ℝ≥0) (Hn J h_step_37746 h_step_30203 lo U h_step_53366 h_step_30160 h_step_47098 h_step_4971 aux_sym_2821 aux_sym_10459 aux_sym_7733 h_step_22307 h_step_44938 h_step_23554 h_step_16434 : ℝ) : Prop :=
  ∀ (s : ℕ) (e : ℕ → ℕ) (A : ℝ≥0) (D R o ε Uc : ℝ), s < m → 1 ≤ e s →
    Hn * J * 2 ^ e s ≤ (2 : ℝ) ^ e (s + 1) → (∀ α ≤ m, h_step_37746 ≤ e α ∧ (e α : ℝ) + 1 ≤ h_step_30203) →
    1 / 2 + 2 * (θ : ℝ) ≤ A → A ≤ 1 → 0 ≤ D → D + h * auxDef_11608 η m f (s + 1) * Real.log 2 + aux_sym_2821 ≤ h_step_53366 →
    R + aux_sym_10459 ≤ h_step_30160 → 0 ≤ o → o + aux_sym_7733 ≤ h_step_47098 → 0 ≤ ε → ε ≤ h_step_4971 → Uc ≤ U →
    h_step_30203 * Real.log 2 + h_step_16434 ≤ Uc →
    ∀ st : nnrealDef_42 w sc h η m f e A D R o ε,
      ∃ st' : nnrealDef_42 w sc h η m f (auxDef_1222 e s) (A - 2 * θ)
          (D + A * h * (auxDef_11608 η m f (s + 1) - auxDef_11608 η m f s) * Real.log 2 + aux_sym_2821) (R + aux_sym_10459) (o + aux_sym_7733) (ε + h_step_22307),
        ∀ δ : ℝ, aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_179 A (auxDef_4878 m f))) st.y lo Uc δ →
          aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_179 (A - 2 * θ) (auxDef_4878 m f))) st'.y lo (Uc - h_step_44938) (δ + h_step_23554)

def logNnrealDef_3 (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (h_step_37746 h_step_30203 lo U h_step_53366 h_step_30160 h_step_47098 aux_sym_2821 aux_sym_10459 aux_sym_7733 h_step_22307 h_step_44938 h_step_23554 h_step_16434 : ℝ) : Prop :=
  ∀ (e₀ : ℕ) (e : ℕ → ℕ) (A : ℝ≥0) (D R o ε Uc : ℝ), (∀ α ≤ m, h_step_37746 ≤ e α ∧ (e α : ℝ) + 1 ≤ h_step_30203) →
    h_step_37746 ≤ e₀ ∧ (e₀ : ℝ) + 1 ≤ h_step_30203 → A ≤ 1 → 0 ≤ D → D + aux_sym_2821 ≤ h_step_53366 → R + aux_sym_10459 ≤ h_step_30160 → 0 ≤ o → o + aux_sym_7733 ≤ h_step_47098 →
    Uc ≤ U → h_step_30203 * Real.log 2 + h_step_16434 ≤ Uc →
    ∀ st : nnrealDef_42 w sc h η m f e A D R o ε,
      ∃ st' : nnrealDef_42 w sc h η m f (Function.update e 0 e₀) A (D + aux_sym_2821) (R + aux_sym_10459) (o + aux_sym_7733) (ε + h_step_22307),
        ∀ δ : ℝ, aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_179 A (auxDef_4878 m f))) st.y lo Uc δ →
          aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_179 A (auxDef_4878 m f))) st'.y lo (Uc - h_step_44938) (δ + h_step_23554)

end aux_sym_10207.AuxNs5455

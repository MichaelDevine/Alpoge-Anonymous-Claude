module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs11
public import Proofs.Measure.MeasureGaloisNumberField183
public import Proofs.Measure.MeasureGaloisNumberField175

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_10207.AuxNs316
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def numberFieldDistLogDef (c : ℕ) (w : AuxNs1686 L) {cp : FinsetStruct w.toExt} {p : aux_sym_360 L} (S : AuxNs2966 w.toAuxStruct6 cp p) : Prop :=
  ∀ (sc : AuxStruct286) (g : aux_sym_6503), w.AuxNs3444 c sc g → ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (h_step_41925 h_step_39495 : Type) [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
      (N : ℕ) [NeZero N] (aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)] (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014),
    ∀ (lo hi : ℝ), g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 → hi / lo ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      aux_sym_7877.AuxNs6111 lo hi →
    ∀ (u u' : 𝓞 L), p.1.ι (aux_sym_7877.τ • u) = 0 → p.1.ι (aux_sym_7877.τ • u') = 0 →
      Real.log (1 + NumberField.house (u : L)) ≤ sc.T → Real.log (1 + NumberField.house (u' : L)) ≤ sc.T →
    ∀ (V₀ V₀' : aux_sym_1797 → 𝓞 L), Loc V₀ → Loc V₀' →
      aux_sym_297 (fun o => V₀ o ≠ w.algHomDef_175 1 aux_sym_7877.X o + u * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o) ≤ sc.τ / 4 →
      aux_sym_297 (fun o => V₀' o ≠ w.algHomDef_175 1 aux_sym_7877.X o + u' * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o) ≤ sc.τ / 4 →
    ∀ x x' : w.W.M.F,
      w.AuxNs6522 sc aux_sym_7877.a (fun α => α.elim V₀ fun γ => w.algHomDef_175 1 (aux_sym_7877.U γ)) x →
      w.AuxNs6522 sc aux_sym_7877.a (fun α => α.elim V₀' fun γ => w.algHomDef_175 1 (aux_sym_7877.U γ)) x' →
      dist (S.aux_sym_344 (aux_sym_7877.aux_sym_998.toNNReal • x)) (S.aux_sym_344 (aux_sym_7877.aux_sym_998.toNNReal • x')) ≤ g.β / sc.T

def numberFieldAlgHomZmodDef (c : ℕ) (w : AuxNs1686 L) {cp : FinsetStruct w.toExt} {p : aux_sym_360 L} (S : AuxNs2966 w.toAuxStruct6 cp p) : Prop :=
  ∀ (sc : AuxStruct286) (g : aux_sym_6503), w.AuxNs3444 c sc g → ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ sc.T →
    ∀ (τ : L ≃ₐ[ℚ] L) (AuxStruct242 : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → AuxNs38 g), (∀ α i, (AuxStruct242 α).φ i = 1) →
      (∀ α i, (AuxStruct242 α).f i ≤ sc.n) →
    ∀ (l Lw : ℕ), (∀ i, l ≤ i → i < l + Lw → (AuxStruct242 (none, τ)).f i = (AuxStruct242 (some (.inr j), τ)).f i + 1) →
      (∀ i, (i < l ∨ l + Lw ≤ i) → (AuxStruct242 (none, τ)).f i = (AuxStruct242 (some (.inr j), τ)).f i) →
      Real.exp (Lw * g.η) ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      (∀ τ', τ' ≠ τ → ∀ i, (AuxStruct242 (none, τ')).f i = (AuxStruct242 (some (.inr j), τ')).f i) →
    ∀ (N : ℕ) [NeZero N] (h_step_41925 h_step_39495 : Type) [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
      (X : aux_sym_1797 → aux_sym_8728 w.D N) (T₀ : aux_sym_1797 → h_step_41925) (T₁ : aux_sym_1797 → h_step_39495),
      (Fintype.card h_step_41925 : ℝ) ≤ Real.exp sc.T → (Fintype.card h_step_39495 : ℝ) ≤ Real.exp sc.T →
      AuxNs2909 (fun o => (X o, T₀ o, T₁ o)) →
    ∀ (aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)] (U : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)),
      (∀ γ, AuxNs2909 (U γ)) → (∀ a, auxDef_10189 (U (.inl a)) T₀) → (∀ b, auxDef_10189 (U (.inr b)) T₁) →
      (∀ γ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ aux_sym_4014 γ ∧ (Fintype.card w.D : ℝ) * Real.log (aux_sym_4014 γ) ≤ sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
        w.algHomZmodDef_5 P sc.n (sc.τ / 4) E (fun γ => w.algHomDef_175 1 (U γ))) →
      (aux_sym_4014 (.inr j) : ℝ) * sc.T ^ c ≤ N → (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T →
    ∀ (u u' : 𝓞 L), p.1.ι (τ • u) = 0 → p.1.ι (τ • u') = 0 →
      Real.log (1 + NumberField.house (u : L)) ≤ sc.T → Real.log (1 + NumberField.house (u' : L)) ≤ sc.T →
    ∀ (V₀ V₀' : aux_sym_1797 → 𝓞 L), Loc V₀ → Loc V₀' →
      aux_sym_297 (fun o => V₀ o ≠ w.algHomDef_175 1 X o + u * w.algHomDef_175 1 (U (.inr j)) o) ≤ sc.τ / 4 →
      aux_sym_297 (fun o => V₀' o ≠ w.algHomDef_175 1 X o + u' * w.algHomDef_175 1 (U (.inr j)) o) ≤ sc.τ / 4 →
    ∀ x x' : w.W.M.F,
      w.AuxNs6522 sc (fun i => (AuxStruct242 i).aux_sym_3831) (fun α => α.elim V₀ fun γ => w.algHomDef_175 1 (U γ)) x →
      w.AuxNs6522 sc (fun i => (AuxStruct242 i).aux_sym_3831) (fun α => α.elim V₀' fun γ => w.algHomDef_175 1 (U γ)) x' →
      dist (S.aux_sym_344 (g.β.toNNReal • x)) (S.aux_sym_344 (g.β.toNNReal • x')) ≤ g.β / sc.T

end aux_sym_10207.AuxNs316

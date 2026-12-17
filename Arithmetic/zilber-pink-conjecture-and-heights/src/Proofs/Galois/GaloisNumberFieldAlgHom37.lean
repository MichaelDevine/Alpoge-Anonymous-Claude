module
public import Proofs.Measure.MeasureGaloisNumberField347

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs6897
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

def aux_sym_9275 (N : ℕ) {σ : Type} (aux_sym_4014 : σ → ℕ) : Option σ → ℕ := fun α => α.elim N aux_sym_4014

instance h_step_12517 (N : ℕ) [NeZero N] {σ : Type} (aux_sym_4014 : σ → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)] (α : Option σ) :
    NeZero (aux_sym_9275 N aux_sym_4014 α) := by
  cases α with
  | none => exact (inferInstance : NeZero N)
  | some γ => exact (inferInstance : NeZero (aux_sym_4014 γ))

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
  {N : ℕ} [NeZero N] {aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014)

def aux_sym_3073 (v : ℤ) : aux_sym_1797 → aux_sym_8728 w.D N :=
  w.auxDef_6287 1 aux_sym_7877.X fun o => (v : 𝓞 L) * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o

def aux_sym_8101 (v : ℤ) : ∀ α : Option (σ₀ ⊕ σ₁), aux_sym_1797 → aux_sym_8728 w.D (aux_sym_9275 N aux_sym_4014 α) := fun α =>
  Option.rec (motive := fun α => aux_sym_1797 → aux_sym_8728 w.D (aux_sym_9275 N aux_sym_4014 α)) (aux_sym_3073 aux_sym_7877 v) (fun γ => aux_sym_7877.U γ) α

def algHomZmodOptionDef {m : ℕ} (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod m) (s : ZMod m) :
    Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod m := fun i o =>
  Option.elim i.1 (E i o + s * E (some (.inr aux_sym_7877.j), i.2) o) fun _ => E i o

end aux_sym_9833.Field.AuxNs305.AuxNs6897

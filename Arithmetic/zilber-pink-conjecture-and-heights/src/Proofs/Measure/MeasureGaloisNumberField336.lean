module
public import Proofs.Measure.MeasureGaloisNumberField286

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs4982
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def finsetDef_419 {κ : Type} [DecidableEq κ] (S : Finset κ) (N N' : κ → ℕ) (α : κ) : ℕ :=
  if α ∈ S then N' α else N α

instance finsetDef_419.h_step_28693 {κ : Type} [DecidableEq κ] (S : Finset κ) (N N' : κ → ℕ) [∀ α, NeZero (N α)]
    [∀ α, NeZero (N' α)] (α : κ) : NeZero (finsetDef_419 S N N' α) :=
  ⟨by unfold finsetDef_419; split_ifs <;> exact NeZero.ne _⟩

def finsetDef_300 (w : AuxNs1686 L) {κ : Type} [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    (Y : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N α)) (Y' : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N' α)) :
    ∀ α, aux_sym_1797 → aux_sym_8728 w.D (finsetDef_419 S N N' α) :=
  fun α => if h : α ∈ S then cast (by simp [finsetDef_419, h]) (Y' α) else cast (by simp [finsetDef_419, h]) (Y α)

def auxDef_14196 (w : AuxNs1686 L) {κ ν : Type} {aux_sym_4014 : ν → ℕ} (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) (pos : κ → ν) {ω : ℕ}
    (W : κ → aux_sym_1797 → aux_sym_8728 w.D ω) (α : κ) : aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 (pos α)) :=
  w.auxDef_6287 1 (X (pos α)) fun o => -w.algHomDef_175 1 (W α) o

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs4982

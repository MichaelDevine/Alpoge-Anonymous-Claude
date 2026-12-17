module

public import Proofs.Measure.MeasureZmodNnrealDefs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

def Le {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (act : Γ → Δ → Γ) (ξ : AuxStruct302 w Γ) (y : AuxStruct302 w Δ) (δ : ℝ) :
    Prop :=
  (∀ d, Function.Bijective fun a => act a d) ∧
    ∀ (A : aux_sym_1797 → Γ) (X : aux_sym_1797 → Δ), AuxNs2909 (fun o => (A o, X o)) →
      dist (ξ.Y A ⊞₂ y.Y X) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) ≤ δ

def zmodDef_292 {σ : Type} {Q q : σ → ℕ} (a : ∀ α, ZMod (Q α)) (d : ∀ α, ZMod (q α)) : ∀ α, ZMod (Q α) :=
  fun α => a α + ((d α).val : ZMod (Q α))

end aux_sym_10207

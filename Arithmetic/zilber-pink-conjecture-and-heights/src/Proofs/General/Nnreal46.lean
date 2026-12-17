module
public import Proofs.Measure.MeasureGaloisNumberField289
public import Proofs.Galois.GaloisNumberFieldDist18
public import Proofs.Metric.DistLogNnreal11

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs5402
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

theorem aux_lem_9280 {κ : Type} [Fintype κ] [DecidableEq κ] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
    {V : ∀ α, aux_sym_1797 → Θ α} (hV : AuxNs2909 fun o α => V α o) (a : κ) : AuxNs2909 (V a) :=
  (aux_iff_lem_1763.mp hV).1 a

theorem aux_ne_lem_97 {Γ₁ : Type} {W₁ : aux_sym_1797 → Γ₁} {κ : Type} [Fintype κ] [DecidableEq κ] {Θ : κ → Type}
    [∀ α, Fintype (Θ α)] {V : ∀ α, aux_sym_1797 → Θ α} (hV : AuxNs2909 fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) (a : κ) :
    Indep (V a) (aux_sym_352 W₁ fun o (β : {β : κ // β ≠ a}) => V β.1 o) := by
  have hsplit : AuxNs2909 (aux_sym_352 (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o) :=
    aux_sym_1069.aux_lem_17925 hV (Equiv.piSplitAt a Θ)
  have h' : Indep (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o := (aux_sym_3104.mp hsplit).2.2
  have h : Indep W₁ (aux_sym_352 (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o) :=
    (hVW.mono (fun ω ω' hω => Prod.ext (congrFun hω a) (funext fun β => congrFun hω β.1))
      (aux_sym_1069.aux_lem_22342 W₁)).symm
  exact (h.aux_lem_58 h').2

end aux_sym_9833.Field.AuxNs305.AuxNs5402

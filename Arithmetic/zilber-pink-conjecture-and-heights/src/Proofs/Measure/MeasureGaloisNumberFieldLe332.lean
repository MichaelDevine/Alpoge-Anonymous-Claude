module
public import Proofs.Measure.MeasureGaloisNumberField289
public import Proofs.Measure.MeasureGaloisNumberFieldLe334
public import Proofs.Measure.MeasureGaloisNumberField359
public import Proofs.Galois.GaloisNumberFieldDist18
public import Proofs.Metric.DistLogNnreal11

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem log_card_le_of_nnreal_lem_4 (p : aux_sym_360 L) {Γ₁ : Type} {W₁ : aux_sym_1797 → Γ₁} (hW₁ : Loc W₁) {κ : Type} [Fintype κ] [DecidableEq κ]
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] {V : ∀ α, aux_sym_1797 → Θ α} (hV : AuxNs2909 fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Λ : w.W.M.F} (hΛ : AuxNs3846 Λ) (h_step_54117 : aux_sym_1256.aux_sym_34 W₁ Λ)
    {Γ : κ → Type} {E : ∀ α, aux_sym_1797 → Γ α} (hE : ∀ α, auxDef_10189 (E α) W₁) (h_step_53596 : AuxNs2970 E) (s : κ → ℝ≥0) :
    (w.aux_sym_195 p).b (Λ ⊞₂ aux_sym_9505 w.W fun o α => V α o)
        ((w.aux_sym_195 p).aux_sym_344 (aux_sym_9833.aux_sym_4646 w.W (fun α => aux_sym_352 (E α) (V α)) s)) ≤
      (w.aux_sym_195 p).b Λ ((w.aux_sym_195 p).aux_sym_344 (aux_sym_9833.aux_sym_4646 w.W E s)) +
        ∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α)) := by
  have h1 := AuxNs4267.log_card_le_of_nnreal_lem_5 w p hW₁ hV hVW hΛ h_step_54117 hE h_step_53596 s
  have h2 := AuxNs4267.le_of_nnreal_lem_73 w p hW₁ hV hVW hΛ h_step_54117 hE h_step_53596 s
  linarith

end AuxNs1686

end aux_sym_9833.Field.AuxNs305

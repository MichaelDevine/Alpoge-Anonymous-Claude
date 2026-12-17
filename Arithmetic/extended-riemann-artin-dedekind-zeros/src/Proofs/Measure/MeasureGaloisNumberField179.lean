module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.AuxNs1073
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_29902 (w : AuxNs1686 L) {q q' : ℕ} [NeZero q] [NeZero q'] {κ : Type} [Fintype κ] [DecidableEq κ]
    (X : aux_sym_1797 → aux_sym_8728 w.D q') (h_step_54834 : κ → aux_sym_1797 → aux_sym_8728 w.D q) (hU : AuxNs2909 (aux_sym_352 X fun o k => h_step_54834 k o)) :
    AuxNs2909 (aux_sym_352 X fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o) := by
  classical
  let s : aux_sym_8728 w.D q' → aux_sym_8728 w.D q := fun x => zmodDef_268 (w.aux_decl_33 1) q (-aux_sym_1850 (w.aux_decl_33 1) x)
  let e : aux_sym_8728 w.D q' × (κ → aux_sym_8728 w.D q) ≃ aux_sym_8728 w.D q' × (κ → aux_sym_8728 w.D q) :=
    { toFun := fun p => (p.1, fun k => p.2 k + s p.1)
      invFun := fun p => (p.1, fun k => p.2 k - s p.1)
      left_inv := fun p => Prod.ext rfl (funext fun k => add_sub_cancel_right (p.2 k) (s p.1))
      right_inv := fun p => Prod.ext rfl (funext fun k => sub_add_cancel (p.2 k) (s p.1)) }
  exact aux_sym_1069.aux_lem_17925 hU e

end aux_sym_10207.AuxNs205.AuxNs1073

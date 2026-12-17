module

public import Proofs.Measure.MeasureGaloisNumberField210

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2764
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : AuxNs3964 L}

def aux_sym_4646 (F : E.AuxNs1635) (k : ℕ) : E.w.W.M.F :=
  E.finsetDef_88 (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j)
    (fun j => if (j : ℕ) < k then F.X.X' j else F.X.X j)

theorem aux_eq_lem_9782 (F : E.AuxNs1635) : F.u = E.A • aux_sym_4646 F F.r := by
  have h : ∀ j : Fin F.S.r, (j : ℕ) < F.r := fun j => F.r_eq ▸ j.isLt
  simp only [AuxNs1635.u, aux_sym_4646, h, ite_true]

end aux_sym_10207.AuxNs3964.AuxNs2764

end

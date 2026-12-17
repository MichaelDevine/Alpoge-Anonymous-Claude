module
public import Proofs.Measure.MeasureIntegrableGalois
public import Proofs.Galois.GaloisNumberFieldMatrix22
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero26

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256

namespace AuxStruct6
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

variable (ν : h.AuxNs3) (s : Finset (aux_sym_360 L)) (u : ∀ p : aux_sym_360 L, (h.A.res p.1.P).M.F)

theorem aux_decl_805 : ∃ c : ℝ, ∀ aux_sym_9065 ≥ c, h.logDef_47 aux_sym_9065 := by
  exact AuxNs5846.aux_decl_805 h

end AuxStruct6

end aux_sym_9833.Field

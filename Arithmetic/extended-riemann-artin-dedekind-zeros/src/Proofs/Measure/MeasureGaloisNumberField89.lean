module

public import Proofs.Measure.MeasureGaloisNumberField39

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs1851
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : AuxNs3964 L}

def auxDef_8770 (F : E.AuxNs1635) (i : ℕ) : E.w.W.M.F :=
  if h : i < F.S.r then E.ℛ.aux_sym_3555 (F.e i) F.S.aux_sym_3030 (fun ω => F.X.U ω ⟨i, h⟩) else 0

def aux_sym_4070 (F : E.AuxNs1635) (j : ℕ) : E.w.W.M.F :=
  aux_sym_4518 (Finset.range (F.S.r - j)) fun i => auxDef_8770 F (i + j)

def wt (F : E.AuxNs1635) (j : ℕ) : E.w.W.M.F := aux_sym_4070 F (j + 1) ⊞₂ (E.A)⁻¹ • F.finsetDef_305

end aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs1851

end

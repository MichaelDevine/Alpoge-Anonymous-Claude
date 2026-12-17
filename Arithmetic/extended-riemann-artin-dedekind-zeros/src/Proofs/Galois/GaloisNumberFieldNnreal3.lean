module

public import Proofs.Galois.GaloisNumberFieldLog6

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs3964

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : AuxNs3964 L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def finsetSumDef_124 (aux_sym_7739 : κ → ι) (f : κ → AuxNs2220 L) (b : ι) : AuxNs2220 L :=
  fun τ j => ∑ k ∈ Finset.univ.filter (fun k => aux_sym_7739 k = b), f k τ j

def finsetDef_131 (aux_sym_7739 : κ → ι) (f : κ → AuxNs2220 L) (q' : ℕ) [NeZero q'] (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q') : E.w.W.M.F :=
  aux_sym_4518 Finset.univ fun b => E.ℛ.aux_sym_3555 (E.aux_sym_205 (finsetSumDef_124 aux_sym_7739 f b)) q' (aux_sym_7894 b)

end aux_sym_10207.AuxNs3964

end

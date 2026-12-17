module
public import Proofs.Polynomial.PolyMatrixDet54

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs359.AuxNs1675

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

def polyDef_51 (q aux_sym_7579 k : ℕ) (A : M.Sub (Fin (2 * aux_sym_7579))) : M.Sub (Fin q) :=
  A.map (polyMatrixCoeffDef_3 ((X : K[X]) ^ k) (2 * aux_sym_7579) q) ⊔ (auxDef_6773 (0 : M.F) q).step ((k + 2 * aux_sym_7579 : ℕ) : ℝ)

end aux_sym_10207.aux_sym_4778.AuxNs359.AuxNs1675

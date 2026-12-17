import Proofs.MvPolynomial.MvpolyMatrixDet55
import Proofs.MvPolynomial.MvpolyMatrixTraceLe

namespace aux_sym_4033.aux_sym_8701
theorem aux_lem_27941 : matrixTraceComplexDef → aux_decl_493 → linearMapComplexAnalyticDef → matrixLinearMapComplexDef_10 := fun aux_sym_2124 sl aux_sym_2765 _ _ r _ h _ _ _ _ _ _ _ _ =>
  AuxNs6376.aux_decl_22 sl aux_sym_2765 (fun Y i j => PiLp.norm_apply_le (aux_sym_317 Y) (i, j)) (fun Y Z => let ⟨a, b, c, d, _⟩ := (aux_sym_2124 r).2 Y Z; ⟨a, b, c, d⟩) h
end aux_sym_4033.aux_sym_8701

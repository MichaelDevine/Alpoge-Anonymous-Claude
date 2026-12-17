import Proofs.MvPolynomial.Mvpoly43

noncomputable section
namespace aux_sym_5167.A
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349

def mvpolyDef_163 (r : ℕ) : MvPolynomial (AuxStruct24 r) ℤ :=
  aux_sym_9569 r 0 * (aux_sym_9569 r 2 * X (AuxStruct24.q 1) + X AuxStruct24.aux_sym_246 ^ r * aux_sym_9569 r 1 * X (AuxStruct24.q 2))
def mvpolyDef_45 (r : ℕ) : MvPolynomial (AuxStruct24 r) ℤ :=
  aux_sym_9569 r 1 * (aux_sym_9569 r 2 * X (AuxStruct24.q 0) - X AuxStruct24.aux_decl_274 ^ r * aux_sym_9569 r 0 * X (AuxStruct24.q 2))

end aux_sym_5167.A

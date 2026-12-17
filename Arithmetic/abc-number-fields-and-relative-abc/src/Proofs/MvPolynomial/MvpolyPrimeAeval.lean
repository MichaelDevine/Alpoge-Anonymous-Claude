import Proofs.MvPolynomial.Mvpoly44
import Proofs.WittVector.WittMvpolyRingHomDefs2

noncomputable section
namespace aux_sym_5167.A
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349
open aux_sym_4249.AuxNs4096 (sig)
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex aux_lem_6415)

namespace MvpolyPrimeNs2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

variable {r m : ℕ}

variable (p K r m) in
def aux_sym_363 : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_994 r m)) :=
  ![aux_sym_3790 p (auxDef_994 r m) K AuxStruct24.aux_decl_274 ^ r * aeval (aux_sym_3790 p (auxDef_994 r m) K) (mvpolyDef_163 r),
    aux_sym_3790 p (auxDef_994 r m) K AuxStruct24.aux_sym_246 ^ r * aeval (aux_sym_3790 p (auxDef_994 r m) K) (mvpolyDef_45 r)]

end MvpolyPrimeNs2
open MvpolyPrimeNs2

end aux_sym_5167.A

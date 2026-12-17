module
public import Proofs.Galois.GaloisNumberFieldMatrixEq20

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

def ringHomDef_154 {P : Nat.Primes} (ι : 𝓞 L →+* aux_sym_7243 P) (S : h.W.M.Sub κ) : (h.A.res P).M.Sub κ :=
  (h.A.red P (h.e κ S)).map (matrixDef_116 h.ω ι κ)

variable {P : Nat.Primes} (ι : 𝓞 L →+* aux_sym_7243 P)

theorem aux_eq_lem_5815 (hP : aux_sym_8606 L P) (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.ringHomDef_154 ι (S.aux_sym_6126 S') = (h.ringHomDef_154 ι S).aux_sym_6126 (h.ringHomDef_154 ι S') :=
  h.aux_sym_1430 P hP ι S S'

theorem le_of_matrix_lem_157 (hP : aux_sym_8606 L P) (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.ringHomDef_154 ι S).map (t.map ι) ≤ h.ringHomDef_154 ι (S.map (toF t)) :=
  h.aux_sym_8319 P hP ι t S

end Ext

end aux_sym_9833.Field

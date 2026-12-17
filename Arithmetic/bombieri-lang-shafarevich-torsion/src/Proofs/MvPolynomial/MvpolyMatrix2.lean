import Proofs.General.AuxDefs6
import Proofs.Derivation.DerivationMvpolyMatrixEq26
set_option autoImplicit false
open MvPolynomial
namespace aux_sym_7646
theorem aux_lem_3027 : derivationMvpolyMatrixDef_5 → matrixDef_3 := fun aux_sym_9404 s N _ k _ _ F Y _ hY => by
  obtain ⟨g, y, Z, aux_sym_5944, cm, e⟩ := AuxNs6332.split Y
  have h0 : mvpolyMatrixSumDef_6 (Matrix.diagonal y + Z) (aux_sym_6299 g.val F) = 0 := by
    rw [(aux_sym_9404 s N k F).2.2.2.2.2.2.2.1, ← e, hY, aux_sym_6299, map_zero]
  have := AuxNs6332.both y Z aux_sym_5944 cm (aux_sym_6299 g.val F) h0
  exact ⟨g, y, Z, aux_sym_5944, e, this⟩
end aux_sym_7646

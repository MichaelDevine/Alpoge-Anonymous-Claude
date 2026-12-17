import Proofs.NumberField.NumberFieldMatrixDet7
import Proofs.Matrix.MatrixFilter2

namespace AuxNs4304

open SchemeGaloisNs

theorem of_ring_hom_complex_lem_76 {K : AuxStruct297} (X : AuxNs4256 K) (σ : K →+* ℂ) :
    ∃ (U : _) (t : Fin (dim X) → _) (u : _ →+ aux_sym_3628 X σ), RingHomComplexDerivStruct (U := U) t u := by
  obtain ⟨c⟩ := AuxNs372.aux_lem_22947 K ⟨X.X, X.grp, X.proper, X.integral⟩
  obtain ⟨u, h⟩ := c.exp σ
  exact ⟨c.U, c.t, u, h.1, h.2, h.3, h.4⟩

end AuxNs4304

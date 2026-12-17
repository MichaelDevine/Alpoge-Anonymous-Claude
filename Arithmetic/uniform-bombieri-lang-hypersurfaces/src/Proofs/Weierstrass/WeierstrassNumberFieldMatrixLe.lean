module
public import Proofs.NumberField.NumberFieldMatrixDet47
public import Proofs.NumberField.NumberFieldValuationPoly5

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem le_of_ring_hom_zmod_lem_3 (f : Frame W p L) (w : HeightOneSpectrum (𝓞 L))
    (hw : aux_sym_7900 w (6 * p : L) = 0) (a : F →+* L) (h_step_26083 : 0 ≤ aux_sym_7900 w (a (aux_sym_4971 W))) (k : Fin 3)
    {v : Fin 2 → ZMod p} (aux_sym_6589 : v ≠ 0) : w.valuation L (f.ξ a k v) ≤ 1 := by
  have hj : w.valuation L (a (aux_sym_4971 W)) ≤ 1 := by
    unfold aux_sym_7900 at h_step_26083
    by_cases h0 : w.valuation L (a (aux_sym_4971 W)) = 0
    · rw [h0]
      exact zero_le_one
    · rw [neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero] at h_step_26083
      exact h_step_26083
  exact le_of_zmod_lem_50 f.root hw (f.invariant a) hj (f.fld_2317 a) k aux_sym_6589

end AuxNs3019.AuxNs273

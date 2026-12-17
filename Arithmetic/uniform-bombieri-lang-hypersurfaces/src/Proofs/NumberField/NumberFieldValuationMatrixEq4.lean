module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix15

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem eq_of_number_field_lem_16 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (x : L) (hx : x ≠ 0) :
    (WithZeroMulInt.toNNReal (e := 2) two_ne_zero (w.valuation L x) : ℝ) = (2 : ℝ) ^ (-aux_sym_7900 w x) := by
  have h0 : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [WithZeroMulInt.toNNReal_neg_apply _ h0]
  unfold aux_sym_7900
  rw [neg_neg]
  generalize w.valuation L x = v at h0 ⊢
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 h0
  simp only [WithZero.unzero_coe, NNReal.coe_zpow, NNReal.coe_ofNat]
  rfl

end AuxNs3019

module
public import Proofs.Polynomial.PolyFinsetCard9

@[expose] public section

namespace aux_sym_5167.AuxNs6011.AuxNs3439

theorem aux_lem_5290 (hR : AuxNs4025) (hO : AuxNs5152) : polyCoeffDef_30 := by
  intro f H k hsep aux_sym_8921 hH hk d hd
  have aux_sym_1538 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd.ne_zero
  have hρ : (aux_sym_6625 f (d ^ k) : ℝ) ≤
      (auxDef_6022 f.natDegree H k : ℝ) * (f.natDegree : ℝ) ^ d.primeFactors.card := by
    exact_mod_cast hR f H k hsep aux_sym_8921 hH hk d hd
  have hω : (f.natDegree : ℝ) ^ d.primeFactors.card ≤
      (auxDef_12130 f.natDegree 100 : ℝ) * (d : ℝ) ^ (1 / (100 : ℝ)) := by
    have h := hO f.natDegree 100 d (by norm_num) aux_sym_1538
    simpa only [Nat.cast_ofNat] using h
  calc (aux_sym_6625 f (d ^ k) : ℝ)
      ≤ (auxDef_6022 f.natDegree H k : ℝ) * (f.natDegree : ℝ) ^ d.primeFactors.card := hρ
    _ ≤ (auxDef_6022 f.natDegree H k : ℝ) * ((auxDef_12130 f.natDegree 100 : ℝ) * (d : ℝ) ^ (1 / (100 : ℝ))) :=
        mul_le_mul_of_nonneg_left hω (Nat.cast_nonneg _)
    _ = ((auxDef_6022 f.natDegree H k * auxDef_12130 f.natDegree 100 : ℕ) : ℝ) * (d : ℝ) ^ (1 / (100 : ℝ)) := by
        push_cast; ring

end aux_sym_5167.AuxNs6011.AuxNs3439

module

public import Proofs.Measure.MeasureZmodLog14

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838

open aux_sym_9833

structure aux_sym_6649 (c : ℕ) (Θ : ℝ) (sc : AuxStruct286) (h η : ℝ) (M : ℕ) : Prop where
  aux_sym_4140 : aux_sym_7357.auxDef_12108 sc
  aux_sym_2272 : sc.e ≤ (sc.T ^ c)⁻¹
  fld_2017 : h⁻¹ ≤ sc.τ
  aux_sym_4805 : (h * sc.T) ^ c ≤ sc.lo
  fld_1990 : (h * sc.T) ^ c ≤ sc.ω.Λ
  fld_1650 : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  thin : sc.ω.AuxNs397 ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  aux_sym_3345 : sc.Y ≤ 2 * sc.lo
  fld_2759 : (h * sc.T) ^ c ≤ sc.G
  fld_1300 : Θ ^ c ≤ sc.T
  aux_sym_10381 : sc.T ^ c ≤ h
  aux_sym_2731 : (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
  fld_2681 : 0 < η
  fld_1681 : η ≤ Θ ^ (-(c : ℝ))
  aux_sym_10458 : Real.log sc.T ≤ Θ
  log_fld_49 : Real.log sc.Y ≤ Θ
  log_fld_55 : sc.n * Real.log sc.Y ≤ Θ
  fld_2507 : sc.T ^ (-(1 / 2 : ℝ)) ≤ η
  fld_2092 : sc.G ^ c ≤ sc.ω.Λ

end aux_sym_10207.aux_sym_5838

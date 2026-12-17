module
public import Proofs.Galois.GaloisNumberFieldLogDefs

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs4777
open aux_sym_9833

structure LogStruct9 (ce c : ℕ) (B x : ℝ) (sc : AuxStruct286) (h : ℝ) : Prop where
  aux_sym_5686 : x ^ c ≤ sc.T
  aux_sym_9024 : sc.n ≤ ⌈x⌉₊
  fld_2017 : h⁻¹ ≤ sc.τ
  fld_2143 : sc.T ^ c ≤ h
  aux_sym_4805 : (h * sc.T) ^ c ≤ sc.lo
  fld_1990 : (h * sc.T) ^ c ≤ sc.ω.Λ
  fld_1650 : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  thin : sc.ω.AuxNs397 ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  aux_sym_3345 : sc.Y ≤ 2 * sc.lo
  log_fld_51 : Real.log sc.Y ≤ B * Real.log x
  fld_2759 : (h * sc.T) ^ c ≤ sc.G
  fld_1383 : sc.G ^ c ≤ sc.ω.Λ
  aux_sym_3761 : sc.e = (sc.T ^ ce)⁻¹
  fld_2550 : sc.T * h⁻¹ ≤ sc.τ

end aux_sym_10207.AuxNs4777

module

public import Proofs.Galois.GaloisNumberFieldDistEq11
public import Proofs.Metric.DistNnrealFinset21

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824.aux_sym_223
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def finsetDef_49 (h : Ext L) (r' : ℝ) : Set h.W.M.F :=
  {z | auxDef_1821 z ∧ auxDef_9217 z ∧ aux_sym_2804 z ≤ r' ∧ ∃ I : Finset aux_sym_247, AuxNs3832 I ∧ AuxNs6681 I z}

structure AuxStruct10 (h : AuxStruct6 L) (p : aux_sym_360 L) {ι : Type} (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (ρ o : ℝ) where
  aux_sym_3989 : ι → h.W.M.F × h.W.M.F
  I₀ : Finset aux_sym_247
  aux_sym_1635 : ∀ i, AuxNs6681 I₀ (aux_sym_3989 i).1 ∧ AuxNs6681 I₀ (aux_sym_3989 i).2
  θ : ℝ
  fld_2680 : 0 < θ
  aux_sym_3679 : ∀ i, o + dist (aux_sym_3989 i).1 (ℓ i).1 ≤ θ ∧ o + dist (aux_sym_3989 i).2 (ℓ i).2 ≤ θ
  norm_le : ∀ i, aux_sym_2804 (aux_sym_3989 i).1 ≤ ρ ∧ aux_sym_2804 (aux_sym_3989 i).2 ≤ ρ
  s : AuxNs343 h p
  Y : Finset h.W.M.F
  aux_sym_7730 : Finset (h.W.M.F × h.W.M.F)
  mem : ∀ i, (auxDef_8594 h.toExt).φ (aux_sym_3989 i).1 ∈ Y ∧ A • (auxDef_8594 h.toExt).φ (aux_sym_3989 i).2 ∈ Y ∧
    ((auxDef_8594 h.toExt).φ (aux_sym_3989 i).1, A • (auxDef_8594 h.toExt).φ (aux_sym_3989 i).2) ∈ aux_sym_7730 ∧
    ((auxDef_8594 h.toExt).φ (aux_sym_3989 i).1, 0) ∈ aux_sym_7730
  e : ℝ
  ε : ℝ
  κ : ℝ
  r : ℝ
  r' : ℝ
  t : ℝ≥0
  aux_sym_5172 : aux_sym_688 Y aux_sym_7730 r
  adm : finsetDef_281 Y r' κ (finsetDef_49 h.toExt r')
  aux_sym_940 : (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).AuxNs99 (finsetDef_49 h.toExt r') Y aux_sym_7730 e ε s.aux_sym_283
  fld_2906 : 0 ≤ κ
  aux_sym_2272 : e + 2 * κ ≤ 1
  aux_sym_2130 : 0 < t
  aux_sym_3801 : t * (ρ + θ) ≤ r'
  aux_sym_10029 : 1 ≤ A
  aux_sym_4136 : A * (ρ + θ) ≤ r'
  one_le : 1 ≤ r'

end aux_sym_10207.AuxNs1824

import Mathlib
import Proofs.NumberField.NumberFieldPlaceIdeal15
import Proofs.Galois.GaloisNumberFieldPlace34
import Proofs.General.AuxLemmas1410
import Proofs.General.AuxLemmas1430
import Proofs.General.AuxLemmas1418

namespace AuxNs288.aux_sym_340

open NumberField

variable {K : Type*} [Field K] [NumberField K]

def auxDef_2212 (c : AuxNs288.aux_sym_851 K) : aux_sym_10207.aux_sym_851 K where
  toFun := c.toFun
  modulus := c.modulus
  aux_sym_4017 := c.aux_sym_4017
  aux_sym_10837 := c.aux_sym_10837
  map_top := c.map_top
  map_mul := c.map_mul
  norm_le_one := c.norm_le_one
  eq_zero_iff := c.eq_zero_iff
  map_span := c.map_span

def auxDef_11924 (c : aux_sym_10207.aux_sym_851 K) : AuxNs288.aux_sym_851 K where
  toFun := c.toFun
  modulus := c.modulus
  aux_sym_4017 := c.aux_sym_4017
  aux_sym_10837 := c.aux_sym_10837
  map_top := c.map_top
  map_mul := c.map_mul
  norm_le_one := c.norm_le_one
  eq_zero_iff := c.eq_zero_iff
  map_span := c.map_span

theorem aux_sym_8944 : aux_sym_10207.numberFieldComplexDerivDef := AuxNs288.aux_sym_8944

theorem aux_lem_31251 : aux_sym_10207.numberFieldComplexDerivDef_4 :=
  fun K _ _ c => AuxNs288.aux_lem_31251 K (auxDef_11924 c)

theorem aux_lem_10602 : aux_sym_10207.galoisNumberFieldPlaceDef := by
  intro K L _ _ _ _ _ _ ψ
  obtain ⟨c, h1, h2⟩ := AuxNs288.aux_lem_10602 K L ψ
  exact ⟨auxDef_2212 c, h1, h2⟩

end AuxNs288.aux_sym_340

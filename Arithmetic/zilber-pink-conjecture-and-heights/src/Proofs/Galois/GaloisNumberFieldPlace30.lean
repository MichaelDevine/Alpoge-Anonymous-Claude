import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace13

namespace AuxNs288

namespace AuxNs3766

namespace aux_sym_28

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

noncomputable def aux_sym_10301 (hm : m ≠ ⊥) [Finite (aux_sym_5508 K M m)] (χ : aux_sym_5508 K M m →* ℂˣ) :
    aux_sym_851 K where
  toFun := auxDef_113 χ
  modulus := m
  aux_sym_4017 := placeComplexFinsetDef χ
  aux_sym_10837 := hm
  map_top := eq_of_complex_lem_465 χ
  map_mul := eq_of_ideal_complex_lem_5 χ
  norm_le_one := norm_le_of_ideal_complex_lem χ
  eq_zero_iff := iff_of_ideal_complex_lem χ
  map_span := ideal_prod_eq_of_complex_lem χ

end aux_sym_28

end AuxNs3766

end AuxNs288

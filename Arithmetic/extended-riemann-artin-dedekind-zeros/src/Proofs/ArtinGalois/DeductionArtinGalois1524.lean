import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionZmod4

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs4

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

noncomputable def artinGaloisDef_1524 (hm : m ≠ ⊥) [Finite (IdealCoprimeStruct K M m)] (χ : IdealCoprimeStruct K M m →* ℂˣ) :
    ZetaLSeriesNs6 K where
  toFun := zmodDef_4 χ
  modulus := m
  inf_place_fld := infPlaceDef_2 χ
  val_fld_6644 := hm
  map_top := ideal_eq_lem_216 χ
  map_mul := artin_galois_eq_of_ideal_lem_66 χ
  norm_le_one := norm_le_of_ideal_lem_2 χ
  eq_zero_iff := coprime_iff_of_ideal_lem χ
  map_span := ideal_prod_mem_lem_16 χ

end WittSubspaceNs4

end ArtinGaloisNs1706

end Deduction

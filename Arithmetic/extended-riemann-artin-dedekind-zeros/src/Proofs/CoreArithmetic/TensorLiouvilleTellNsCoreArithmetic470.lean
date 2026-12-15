import Mathlib
import Proofs.ZetaLSeries.ArtinDedekindLSeriesZetaLseriesLt
import Proofs.ArtinGalois.ArtinDedekindLSeriesInfPlaceGalois
import Proofs.CoreArithmetic.DeductionCoreArithmeticEq
import Proofs.CoreArithmetic.DeductionCoreArithmeticEqPart5
import Proofs.CoreArithmetic.DeductionCoreArithmeticEqPart4

namespace Deduction.TensorLiouvilleTellNs

open NumberField

variable {K : Type*} [Field K] [NumberField K]

def coreArithmeticDef_470 (c : Deduction.ZetaLSeriesNs6 K) : ArtinDedekindLSeries.ZetaLSeriesNs6 K where
  toFun := c.toFun
  modulus := c.modulus
  inf_place_fld := c.inf_place_fld
  val_fld_6644 := c.val_fld_6644
  map_top := c.map_top
  map_mul := c.map_mul
  norm_le_one := c.norm_le_one
  eq_zero_iff := c.eq_zero_iff
  map_span := c.map_span

def coreArithmeticDef_2452 (c : ArtinDedekindLSeries.ZetaLSeriesNs6 K) : Deduction.ZetaLSeriesNs6 K where
  toFun := c.toFun
  modulus := c.modulus
  inf_place_fld := c.inf_place_fld
  val_fld_6644 := c.val_fld_6644
  map_top := c.map_top
  map_mul := c.map_mul
  norm_le_one := c.norm_le_one
  eq_zero_iff := c.eq_zero_iff
  map_span := c.map_span

theorem core_arithmetic_eq_lem_20824 : ArtinDedekindLSeries.DedekindZetaDiscrDiffStruct := Deduction.core_arithmetic_eq_lem_20824

theorem core_arithmetic_eq_lem_24156 : ArtinDedekindLSeries.DiffNormStruct :=
  fun K _ _ c => Deduction.core_arithmetic_eq_lem_24156 K (coreArithmeticDef_2452 c)

theorem core_arithmetic_eq_lem_8202 : ArtinDedekindLSeries.InfPlaceGaloisIdealStruct := by
  intro K L _ _ _ _ _ _ ψ
  obtain ⟨c, h1, h2⟩ := Deduction.core_arithmetic_eq_lem_8202 K L ψ
  exact ⟨coreArithmeticDef_470 c, h1, h2⟩

end Deduction.TensorLiouvilleTellNs

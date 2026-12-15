module

public import Proofs.ArtinGalois.ArtinGaloisNs748DisjointExists62
public import Proofs.CoreArithmetic.ArtinGaloisNs748Drop

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def IsAbsExistsPred58 (h : Ext L) (r' : ℝ) : Set h.W.M.F :=
  {z | IsCardLePred12 z ∧ IsCoreArithmeticExistsPred342 z ∧ norm_integral_eq_of_measurable_lem z ≤ r' ∧ ∃ I : Finset CombinatoricsGraphNs16, CoreArithmeticNs2236 I ∧ ConvexMeasureConeNs26 I z}

structure ConvexMeasureNs30 (h : ConvexMeasureReductionNs L) (p : CoreArithmeticNs226 L) {ι : Type} (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (ρ o : ℝ) where
  val_fld_2370 : ι → h.W.M.F × h.W.M.F
  I₀ : Finset CombinatoricsGraphNs16
  abs_eq_zero_fld : ∀ i, ConvexMeasureConeNs26 I₀ (val_fld_2370 i).1 ∧ ConvexMeasureConeNs26 I₀ (val_fld_2370 i).2
  θ : ℝ
  val_fld_6056 : 0 < θ
  sum_ne_zero_of_abs_lem : ∀ i, o + dist (val_fld_2370 i).1 (ℓ i).1 ≤ θ ∧ o + dist (val_fld_2370 i).2 (ℓ i).2 ≤ θ
  norm_le : ∀ i, norm_integral_eq_of_measurable_lem (val_fld_2370 i).1 ≤ ρ ∧ norm_integral_eq_of_measurable_lem (val_fld_2370 i).2 ≤ ρ
  s : MatrixLinearStateNs h p
  Y : Finset h.W.M.F
  CoreArithmeticInjNs2 : Finset (h.W.M.F × h.W.M.F)
  mem : ∀ i, (injDef_80 h.toExt).φ (val_fld_2370 i).1 ∈ Y ∧ A • (injDef_80 h.toExt).φ (val_fld_2370 i).2 ∈ Y ∧
    ((injDef_80 h.toExt).φ (val_fld_2370 i).1, A • (injDef_80 h.toExt).φ (val_fld_2370 i).2) ∈ CoreArithmeticInjNs2 ∧
    ((injDef_80 h.toExt).φ (val_fld_2370 i).1, 0) ∈ CoreArithmeticInjNs2
  e : ℝ
  ε : ℝ
  κ : ℝ
  r : ℝ
  r' : ℝ
  t : ℝ≥0
  IsCoreArithmeticMemPred22 : IsComputableExistsPred12 Y CoreArithmeticInjNs2 r
  adm : IsAbsLePred120 Y r' κ (IsAbsExistsPred58 h.toExt r')
  schemes_curves_eq_lem_248 : (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).CoreArithmeticNs50 (IsAbsExistsPred58 h.toExt r') Y CoreArithmeticInjNs2 e ε s.IsConvexMeasureExistsPred2
  prop_fld_2326 : 0 ≤ κ
  tot_deg_le_lem_36 : e + 2 * κ ≤ 1
  convex_measure_le_lem_750 : 0 < t
  matrix_linear_le_lem_810 : t * (ρ + θ) ≤ r'
  ideal_prime_card_le_lem_2 : 1 ≤ A
  core_arithmetic_le_lem_2526 : A * (ρ + θ) ≤ r'
  one_le : 1 ≤ r'

end ArtinDedekindLSeries.ArtinGaloisNs748

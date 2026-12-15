module
public import Proofs.CoreArithmetic.BaseCoreArithmetic1666
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ArtinGaloisMem
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodZmodEq
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.MatrixLinearNs28

def coreArithmeticDef_2856 (h : ℝ) : ℝ≥0 := (2 / 5 * h).toNNReal

open Classical in
def coreArithmeticDef_2620 (η : ℝ) (m i : ℕ) : AbelianHeightsNs136 := fun j k => if CoreArithmeticNs130.IsExpLePred24 η k then CoreArithmeticNs130.artinGaloisDef_26 m i j k else 0

def coreArithmeticDef_780 (η : ℝ) (m i : ℕ) : AbelianHeightsNs136 := fun j k => coreArithmeticDef_2620 η m i j k / 5

structure CoreArithmeticNs1966 (ce C c : ℕ) (B x : ℝ) (sc : CoreArithmeticNs3364) (h η ε Θ : ℝ) (m κ kl val_fld_1420 N R : ℕ) : Prop where
  prime_val_lt_lem_2 : ConvexMeasureNs1532.LogStruct46 ce c B x sc h
  hh : 0 < h
  hη : 0 < η
  val_fld_128 : η ≤ 1 / 50
  wide : ArtinGaloisNs1314 c sc (coreArithmeticDef_1666 h η hh hη val_fld_128 kl val_fld_1420) sc.T
  prop_fld_1720 : ((coreArithmeticDef_1666 h η hh hη val_fld_128 kl val_fld_1420).β * sc.T) ^ c ≤ sc.G
  polynomial_rings_exists_lem_300 : ConvexMeasureNs1482.IsTendstoEqPred20 sc
  prop_fld_1062 : (coreArithmeticDef_1666 h η hh hη val_fld_128 kl val_fld_1420).β⁻¹ ≤ sc.τ
  prop_fld_194 : 2 ≤ sc.n
  ε_pos : 0 < ε
  card_le_lem_534 : ε ≤ 1 / 10
  prop_fld_498 : κ = ⌈ε⁻¹ ^ 2⌉₊
  m_pos : 1 ≤ m
  combinatorics_graph_le_lem_680 : m ≤ sc.n
  prop_fld_2256 : (m : ℝ) ≤ Θ
  prop_fld_1410 : (κ : ℝ) ≤ Θ
  prop_fld_2344 : ε⁻¹ ≤ Θ
  log_le_fld_52 : Real.log sc.Y ≤ Θ
  core_arithmetic_le_lem_686 : 100 ≤ Θ
  prop_fld_1952 : Θ ^ c ≤ sc.T
  prop_fld_1402 : (C : ℝ) ≤ Θ
  log_le_fld_36 : sc.n * Real.log sc.Y ≤ Θ
  log_le_fld_6 : Real.log (h * sc.T) ≤ Θ
  prop_fld_134 : η⁻¹ ≤ Θ
  log_eq_fld_2 : val_fld_1420 = ⌈Real.log 2 / η⌉₊
  core_arithmetic_ne_lem_212 : kl = ⌈Real.log ε⁻¹ / η⌉₊
  convex_measure_le_lem_1188 : ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N
  exp_le_lem_612 : Real.log N ≤ Θ
  prop_fld_1190 : (coreArithmeticDef_2856 h : ℝ) * Θ ^ C ≤ R

def CoreArithmeticNs1966.measurableDef_6 {ce C c : ℕ} {B x : ℝ} {sc : CoreArithmeticNs3364} {h η ε Θ : ℝ} {m κ kl val_fld_1420 N R : ℕ}
    (hS : CoreArithmeticNs1966 ce C c B x sc h η ε Θ m κ kl val_fld_1420 N R) : CoreArithmeticNs2422 :=
  coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 kl val_fld_1420

def IsInjAbsZmodLePred (C : ℕ) {κ m : ℕ} (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (N : ℕ) : Prop :=
  𝓔.Nonempty ∧ Function.Injective (convexMeasureDef_790 𝓔 N) ∧
    ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C

def zmodZmodDef_238 {κ m : ℕ} (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (N Q : ℕ) (a : MatrixLinearNs1586 κ m → ZMod Q) (x : MatrixLinearNs2330 𝓔 N) :
    MatrixLinearNs1586 κ m → ZMod Q :=
  fun α => a α + ((convexMeasureDef_790 𝓔 N x α : ℤ) : ZMod Q)

abbrev CoreArithmeticStruct66 (κ N n : ℕ) : Type := (Fin κ × Fin N) × Fin (n + 1)

open Classical in
def coreArithmeticDef_384 {κ N : ℕ} (η : ℝ) (n : ℕ) (α : CoreArithmeticStruct66 κ N n) : AbelianHeightsNs136 := fun j k =>
  if CoreArithmeticNs130.IsExpLePred24 η k then CoreArithmeticNs130.artinGaloisDef_26 n α.2 j k else 0

end ArtinDedekindLSeries.Base

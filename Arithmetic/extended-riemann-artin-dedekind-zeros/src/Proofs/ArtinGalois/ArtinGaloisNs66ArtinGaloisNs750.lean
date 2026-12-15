module
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisStruct10
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart24
public import Proofs.CoreArithmetic.FieldConvexMeasureEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinDedekindLSeries.ArtinGaloisNs66
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure ArtinGaloisNs750 (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (h_step_hyp_47426 h_step_hyp_44734 : Type) [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] (N : ℕ) [NeZero N]
    (AlgebraicNumbers : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)] (C : Type) [Fintype C] [DecidableEq C] {cp : ArtinGaloisStruct10 w.toExt} {p : CoreArithmeticNs226 L}
    (S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p) where
  MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ Unit h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers
  exp_eventually_lem_18 : w.ArtinGaloisNs1530 c sc g
  prop_fld_1388 : 1000 ≤ c
  F : Finset (𝓞 L)
  cur : ArtinGaloisStruct100 MatrixLinearNs2022 F
  lo : ℝ
  hi : ℝ
  convex_measure_le_lem_1784 : g.β ≤ lo
  lo_le : lo ≤ hi
  sum_le_lem_802 : hi ≤ g.β * sc.T ^ 2
  coreArithmeticDef_804 : MatrixLinearNs2022.ConvexMeasureNs1968 lo hi
  ratio : hi / lo ≤ Fintype.card C * (1 - 1 / sc.T)
  c₀ : C
  ul : C → 𝓞 L
  val_fld_3358 : ul c₀ = 0
  card_eq : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C
  card_le : (Fintype.card C : ℝ) ≤ sc.T
  inj : Function.Injective fun v => p.1.ι (MatrixLinearNs2022.τ • ul v)
  off : ∀ v v', MatrixLinearNs2022.τ • ul v ≠ (cur.cN v' : 𝓞 L)
  inf_place_exp_le_lem_6 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62
  ord : ∀ v q, S.res.CoreArithmeticNs28 cur.D.matrixLinearDef_38 ((p.1.ι (MatrixLinearNs2022.τ • ul v) : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) q ≤
    g.β ^ 2 * sc.T ^ 40

namespace ArtinGaloisNs750

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ArtinGaloisStruct10 w.toExt} {p : CoreArithmeticNs226 L}
  {S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p} (D : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S)

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ArtinGaloisStruct10 w.toExt} {p : CoreArithmeticNs226 L}
  {S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p} (D : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S)

abbrev Y : towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers (.inr ())) := D.MatrixLinearNs2022.U (.inr ())

def polynomialRingsDef_44 : ConvexMeasureNs1422 (primePrimeDef_4 p.1.P) S.R := S.res.IsConvexMeasureEqZeroPred14 D.cur.D.matrixLinearDef_38 D.cur.k D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal

def IsConvexMeasureExistsPred2 (v : C) : OnePoint (PrimeZmodPrimeStruct p.1.P) := ((p.1.ι (D.MatrixLinearNs2022.τ • D.ul v) : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P))

def zmodDef_102 (v : C) : towerBound → convexMeasureDef_696 w.D N := w.zmodDef_188 1 D.MatrixLinearNs2022.X fun o => D.ul v * w.artinGaloisDef_1058 1 D.Y o

def sumDef_106 : ℝ := ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.a (some (.inr ()), τ'))

def sumDef_244 : ℝ := ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.a (none, τ'))

def mvpolyPolyProdDef_8 : ℝ := D.sumDef_244 + ∑ γ : σ₀, ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.a (some (.inl γ), τ'))

def o (h_step_hyp_58908 : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S) : ℝ := 20 * g.β * sc.T ^ (-20 : ℤ)

def artinGaloisDef_346 (h_step_hyp_58908 : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S) : ℝ := 4 * sc.T ^ (-9 : ℤ)

variable {D}

abbrev CoreArithmeticNs2796 {Γ : Type} (h_step_hyp_58908 : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S) (Z : towerBound → Γ) : S.R.F := S.CoreArithmeticNs2796 Z

variable (D)

theorem convex_measure_eq_lem_2858 : D.polynomialRingsDef_44.ConvexMeasureNs310 :=
  S.res.core_arithmetic_eq_lem_9992 D.cur.D.matrixLinearDef_38 D.cur.k D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal

end ArtinGaloisNs750

end ArtinDedekindLSeries.ArtinGaloisNs66

module
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodZmodEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureExists
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNePart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyArtinGalois72
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic2Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExactPart2
public import Proofs.CoreArithmetic.ConvexMeasureNs2076CoreArithmeticEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.CombinatoricsGraph.ConvexMeasureNs182CombinatoricsGraphIffPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1308DerivNormLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
public import Proofs.MatrixLinear.MatrixLinearNs370ZmodEqZeroPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs210Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}
namespace PolynomialRingsNs52

section Comap

variable {Γ Γ' : Type} [Fintype Γ] [Fintype Γ']

theorem convex_measure_eq_lem_5558 {f : Γ' → Γ} (hf : CoreArithmeticNs118 f) (X : towerBound → Γ') (hX : MatrixLinearNs1134 X) :
    MatrixLinearNs1134 fun o => f (X o) :=
  hX.comp hf

def tensorLiouvilleDef_10 (f : Γ' → Γ) (hf : CoreArithmeticNs118 f) (y : ConvexMeasureNs1988 w Γ) : ConvexMeasureNs1988 w Γ' :=
  y.tensorLiouvilleDef_10 f (convex_measure_eq_lem_5558 hf)

end Comap

section Zero

variable {Γ : Type} [Fintype Γ]

theorem convex_measure_eq_zero_lem_576 : Eqv fun _ : towerBound → Γ => (0 : w.A.M.F) := by
  intro g _ _
  exact convex_measure_eq_zero_lem_972 g

theorem convex_measure_eq_zero_lem_180 : (0 : w.A.M.F).integrable_integral_eq_of_tendsto_lem = 0 :=
  FilteredRingGrading.convex_measure_eq_zero_lem_854

theorem convex_measure_eq_lem_4236 (X : towerBound → Γ) : ConvexMeasureConeNs2 X (0 : w.A.M.F) := by
  intro g _
  exact convex_measure_eq_zero_lem_972 g

def mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Γ where
  Y _ := 0
  eqv := convex_measure_eq_zero_lem_576
  mean _ _ := convex_measure_eq_zero_lem_180
  fix X _ := convex_measure_eq_lem_4236 X

def add (y y' : ConvexMeasureNs1988 w Γ) : ConvexMeasureNs1988 w Γ := y.convexMeasureDef_800 y'

end Zero

section h_step_hyp_37502

variable {Γ Θ : Type} [Fintype Γ] [Fintype Θ]

theorem convex_measure_eq_zero_lem_636 (Z : towerBound → Θ) (IsConvexMeasureExistsPred82 : Loc Z) : (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z).integrable_integral_eq_of_tendsto_lem = 0 :=
  (w.A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 IsConvexMeasureExistsPred82)).1

theorem convex_measure_eq_lem_354 (ρ : ℝ≥0) (φ : Γ → Θ) (y : ConvexMeasureNs1988 w Γ) :
    Eqv fun X : towerBound → Γ => y.Y X ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X o) := by
  intro g X hX
  have hL : Loc fun o => φ (X o) := hX.1.comp φ
  simp only
  rw [convex_measure_eq_lem_3814, smul_comm, convex_measure_eq_lem_5350 g hL, y.eqv g X hX]
  rfl

theorem convex_measure_eq_zero_lem_760 (ρ : ℝ≥0) (φ : Γ → Θ) (y : ConvexMeasureNs1988 w Γ) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) :
    (y.Y X ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X o)).integrable_integral_eq_of_tendsto_lem = 0 := by
  have hL : Loc fun o => φ (X o) := hX.1.comp φ
  rw [FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.integral_le_lem_12, y.mean X hX, convex_measure_eq_zero_lem_636 _ hL, mul_zero, add_zero]

theorem convex_measure_eq_lem_3496 (ρ : ℝ≥0) (φ : Γ → Θ) (y : ConvexMeasureNs1988 w Γ) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) :
    ConvexMeasureConeNs2 X (y.Y X ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X o)) := by
  have h₁ := y.fix X hX
  have hL : Loc fun o => φ (X o) := hX.1.comp φ
  have h₂ : ConvexMeasureConeNs2 X (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X o)) :=
    (convex_measure_eq_lem_6708 hL).mono fun ω ω' h => congrArg φ h
  intro g hg
  rw [convex_measure_eq_lem_3814, smul_comm, h₁ g hg, h₂ g hg]

def convex_measure_prop_lem_130 (ρ : ℝ≥0) (φ : Γ → Θ) (y : ConvexMeasureNs1988 w Γ) : ConvexMeasureNs1988 w Γ where
  Y X := y.Y X ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X o)
  eqv := convex_measure_eq_lem_354 ρ φ y
  mean := convex_measure_eq_zero_lem_760 ρ φ y
  fix := convex_measure_eq_lem_3496 ρ φ y

end h_step_hyp_37502

section Push

variable {Γ Φ : Type} [Fintype Γ] [Fintype Φ]

open Classical in
def IsConvexMeasureExistsPred14 (y : ConvexMeasureNs1988 w (Γ × Φ)) (X : towerBound → Γ) : w.A.M.F :=
  if h : ∃ U : towerBound → Φ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X U) then absDef_484 X (y.Y (mvpoly_poly_eq_lem_28 X h.choose)) else 0

theorem convex_measure_eq_lem_3938 (y : ConvexMeasureNs1988 w (Γ × Φ)) (X : towerBound → Γ) (U : towerBound → Φ) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X U)) :
    IsConvexMeasureExistsPred14 y X = absDef_484 X (y.Y (mvpoly_poly_eq_lem_28 X U)) := by
  have hex : ∃ U : towerBound → Φ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X U) := ⟨U, h⟩
  rw [IsConvexMeasureExistsPred14, dif_pos hex]
  obtain ⟨g, h_le_hyp_11190, hgU⟩ := MatrixLinearNs1134.combinatorics_graph_eq_lem_380 hex.choose_spec h
  have hfix : ConvexMeasureConeNs2 X (absDef_484 X (y.Y (mvpoly_poly_eq_lem_28 X hex.choose))) := CoreArithmeticNs24.convex_measure_le_lem_1530 X _
  have hp : convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 X hex.choose) = mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g X) (convex_measure_eq_lem_1760 g hex.choose) := rfl
  calc absDef_484 X (y.Y (mvpoly_poly_eq_lem_28 X hex.choose))
      = g • absDef_484 X (y.Y (mvpoly_poly_eq_lem_28 X hex.choose)) := (hfix g h_le_hyp_11190).symm
    _ = absDef_484 (convex_measure_eq_lem_1760 g X) (g • y.Y (mvpoly_poly_eq_lem_28 X hex.choose)) := convex_measure_eq_lem_4778 g X _
    _ = absDef_484 X (y.Y (mvpoly_poly_eq_lem_28 X U)) := by rw [y.eqv g _ hex.choose_spec, hp, h_le_hyp_11190, hgU]

theorem convex_measure_exists_lem_484 (y : ConvexMeasureNs1988 w (Γ × Φ)) : Eqv (IsConvexMeasureExistsPred14 y) := by
  intro g X hX
  by_cases hex : ∃ U : towerBound → Φ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X U)
  · obtain ⟨U, hU⟩ := hex
    have hp : convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 X U) = mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g X) (convex_measure_eq_lem_1760 g U) := rfl
    have hU' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g X) (convex_measure_eq_lem_1760 g U)) := by rw [← hp]; exact hU.convex_measure_eq_lem_1760 g
    rw [convex_measure_eq_lem_3938 y X U hU, convex_measure_eq_lem_3938 y _ _ hU', convex_measure_eq_lem_4778, y.eqv g _ hU, hp]
  · have hex' : ¬ ∃ U : towerBound → Φ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g X) U) := by
      rintro ⟨U', hU'⟩
      apply hex
      refine ⟨convex_measure_eq_lem_1760 g⁻¹ U', ?_⟩
      have hu := hU'.convex_measure_eq_lem_1760 g⁻¹
      have hp : convex_measure_eq_lem_1760 g⁻¹ (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g X) U') = mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g⁻¹ (convex_measure_eq_lem_1760 g X)) (convex_measure_eq_lem_1760 g⁻¹ U') := rfl
      rwa [hp, ConvexMeasureNs182.core_arithmetic_eq_lem_12090] at hu
    rw [IsConvexMeasureExistsPred14, dif_neg hex, IsConvexMeasureExistsPred14, dif_neg hex', convex_measure_eq_zero_lem_972]

theorem convex_measure_exists_lem_370 (y : ConvexMeasureNs1988 w (Γ × Φ)) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) : (IsConvexMeasureExistsPred14 y X).integrable_integral_eq_of_tendsto_lem = 0 := by
  by_cases hex : ∃ U : towerBound → Φ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X U)
  · obtain ⟨U, hU⟩ := hex
    rw [convex_measure_eq_lem_3938 y X U hU]
    exact CoreArithmeticNs24.core_arithmetic_eq_zero_lem_502 X (y.mean _ hU)
  · rw [IsConvexMeasureExistsPred14, dif_neg hex]
    exact FilteredRingGrading.convex_measure_eq_zero_lem_854

theorem convex_measure_exists_lem_468 (y : ConvexMeasureNs1988 w (Γ × Φ)) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) : ConvexMeasureConeNs2 X (IsConvexMeasureExistsPred14 y X) := by
  by_cases hex : ∃ U : towerBound → Φ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X U)
  · obtain ⟨U, hU⟩ := hex
    rw [convex_measure_eq_lem_3938 y X U hU]
    exact CoreArithmeticNs24.convex_measure_le_lem_1530 X _
  · rw [IsConvexMeasureExistsPred14, dif_neg hex]
    intro g _
    exact convex_measure_eq_zero_lem_972 g

def push (y : ConvexMeasureNs1988 w (Γ × Φ)) : ConvexMeasureNs1988 w Γ where
  Y := IsConvexMeasureExistsPred14 y
  eqv := convex_measure_exists_lem_484 y
  mean := convex_measure_exists_lem_370 y
  fix := convex_measure_exists_lem_468 y

end Push

section PolynomialRingsNs2300

variable {Γ : Type} [Fintype Γ]

theorem convex_measure_eq_zero_lem_416 (θ : ℝ≥0) (y : ConvexMeasureNs1988 w Γ) : Eqv fun X => core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (y.Y X) := by
  intro g X hX
  simp only
  rw [convex_measure_eq_lem_7094 g ((y.fix X hX).convex_measure_eq_lem_7594 hX.1) θ, y.eqv g X hX]

theorem convex_measure_eq_zero_lem_702 (θ : ℝ≥0) (y : ConvexMeasureNs1988 w Γ) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) :
    (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (y.Y X)).integrable_integral_eq_of_tendsto_lem = 0 := by
  unfold MatrixLinearNs370.core_arithmetic_prop_lem_2
  split_ifs with h
  · have hn : (convexMeasureDef_424 w.A.toConvexMeasureNs210 h.choose).integrable_integral_eq_of_tendsto_lem = 0 :=
      (w.A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_3806 h.choose)).1
    refine CoreArithmeticNs24.core_arithmetic_eq_zero_lem_502 _ ?_
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.integral_le_lem_12, y.mean X hX, hn, mul_zero, add_zero]
  · exact y.mean X hX

theorem convex_measure_prop_lem_1802 (θ : ℝ≥0) (y : ConvexMeasureNs1988 w Γ) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) :
    ConvexMeasureConeNs2 X (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (y.Y X)) :=
  convex_measure_le_lem_1146 hX.1 (y.fix X hX) θ

def card_prop_lem_8 (θ : ℝ≥0) (y : ConvexMeasureNs1988 w Γ) : ConvexMeasureNs1988 w Γ where
  Y X := core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (y.Y X)
  eqv := convex_measure_eq_zero_lem_416 θ y
  mean := convex_measure_eq_zero_lem_702 θ y
  fix := convex_measure_prop_lem_1802 θ y

end PolynomialRingsNs2300

end PolynomialRingsNs52
end ArtinDedekindLSeries

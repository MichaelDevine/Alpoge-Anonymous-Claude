module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart16
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {Γ Δ : Type}

theorem core_arithmetic_eq_zero_of_prime_lem (hI : IsArtinGaloisEqPred1330 h) (p : CoreArithmeticNs226 L) {Z : towerBound → Γ} {Z' : towerBound → Δ} (IsConvexMeasureExistsPred82 : Indep Z Z')
    {a : ConvexMeasureNs406 CombinatoricsGraphNs16} (ha : a.CombinatoricsGraphNs34) (hu : ConvexMeasureConeNs2 Z (h.W.F a)) {x : h.W.M.F} (hx : ConvexMeasureConeNs2 Z' x) (hx0 : x.integrable_integral_eq_of_tendsto_lem = 0) :
    defect (h.norm_iff_lem p) (h.W.F a) x = 0 := by
  have hu0 : (h.W.F a).integrable_integral_eq_of_tendsto_lem = 0 := (h.W.convex_measure_eq_zero_lem_364 ha).1
  haveI := h.artin_galois_eq_lem_1964
  have hip : tensorLiouvilleDef_126 (h.W.F a) x = 0 := convex_measure_eq_zero_lem_192 IsConvexMeasureExistsPred82 (convex_measure_eq_lem_858 ha) hu hx
  have hnn := prime_le_lem_114 (h.norm_iff_lem p) hu0 hx0
  have hb := artin_galois_le_lem_2376 hI p IsConvexMeasureExistsPred82 ha hu hx hx0
  unfold defect at hnn ⊢
  rw [hip] at hnn ⊢
  linarith

theorem core_arithmetic_le_of_prime_lem_84 (hI : IsArtinGaloisEqPred1330 h) (p : CoreArithmeticNs226 L) {Z : towerBound → Γ} {Z' : towerBound → Δ} (IsConvexMeasureExistsPred82 : Indep Z Z')
    {a : ConvexMeasureNs406 CombinatoricsGraphNs16} (ha : a.CombinatoricsGraphNs34) (hu : ConvexMeasureConeNs2 Z (h.W.F a)) {x : h.W.M.F} (hx : ConvexMeasureConeNs2 Z' x) (hx0 : x.integrable_integral_eq_of_tendsto_lem = 0)
    {y : h.W.M.F} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) :
    (h.norm_iff_lem p).b y ((h.norm_iff_lem p).nu_2 x) + tensorLiouvilleDef_126 y (h.W.F a) ≤ (h.norm_iff_lem p).b y ((h.norm_iff_lem p).nu_2 (x ⊞₂ h.W.F a)) := by
  have hd := core_arithmetic_eq_zero_of_prime_lem hI p IsConvexMeasureExistsPred82 ha hu hx hx0
  have h' := core_arithmetic_le_lem_4506 (h.norm_iff_lem p) hy hx0 (h.W.convex_measure_eq_zero_lem_364 ha).1
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h'
  exact h'

end AnalyticZeroFree.Field.Quantitative

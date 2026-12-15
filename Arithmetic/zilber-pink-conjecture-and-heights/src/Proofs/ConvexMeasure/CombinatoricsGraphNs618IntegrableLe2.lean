module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart8
import Proofs.ArtinGalois.CombinatoricsGraphNs618CutArtinGaloisEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart51
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralLeIntegrablePart4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleAbsMem34Part2
import Proofs.ConvexMeasure.CombinatoricsGraphNs618BasicConvexMeasureEq
import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart8
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs976
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart14

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {y z : h.W.M.F}

theorem integrable_le_lem_2 (hy : h.ConvexMeasureReductionNs2 y) : Integrable fun a => h.sumDef_304 (y.step a) := ConvexMeasureBasicNs2.integrable_le_lem_2 h hy

theorem sum_le_lem_770 (hy : h.ConvexMeasureReductionNs2 y) : 0 ≤ h.height_2 y := ConvexMeasureBasicNs2.sum_le_lem_770 h hy

theorem log_height_eq_zero_lem_44 : h.height_2 0 = 0 := ConvexMeasureBasicNs2.log_height_eq_zero_lem_44 h

theorem convex_measure_eq_lem_6412 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (hy : h.ConvexMeasureReductionNs2 y) : h.height_2 (h.W.matrix_linear_eq_lem_120 g y) = h.height_2 y := ConvexMeasureBasicNs2.convex_measure_eq_lem_6412 h g hy

theorem convex_measure_exists_lem_176 (ξ : ℝ≥0) (c : ℝ) (y : h.W.M.F) : h.height_2 ((ξ • y).convex_measure_eq_lem_126 c) = ξ * h.height_2 y :=
  ConvexMeasureBasicNs2.convex_measure_exists_lem_176 h ξ c y

theorem convex_measure_exists_lem_156 (hy : h.ConvexMeasureReductionNs2 y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ ∈ Set.Ico 0 δ, h.height_2 (y.convex_measure_prop_lem δ θ hδ) ≤ h.height_2 y := ConvexMeasureBasicNs2.convex_measure_exists_lem_156 h hy hδ

theorem convex_measure_le_lem_2430 (hy : h.ConvexMeasureReductionNs2 y) (a : ℝ≥0) : h.height_2 (y.convex_measure_le_lem_8 a) ≤ h.height_2 y := ConvexMeasureBasicNs2.convex_measure_le_lem_2430 h hy a

theorem convex_measure_eq_lem_7216 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (hy : h.ConvexMeasureReductionNs2 y) : h.ConvexMeasureReductionNs2 (h.W.matrix_linear_eq_lem_120 g y) := ConvexMeasureBasicNs2.convex_measure_eq_lem_7216 h g hy

theorem convex_measure_lt_lem_70 (ξ : ℝ≥0) (c : ℝ) (hy : h.ConvexMeasureReductionNs2 y) : h.ConvexMeasureReductionNs2 ((ξ • y).convex_measure_eq_lem_126 c) := ConvexMeasureBasicNs2.convex_measure_lt_lem_70 h ξ c hy

theorem convex_measure_eq_lem_5512 {δ θ : ℝ} (hδ : 0 < δ) (hy : h.ConvexMeasureReductionNs2 y) : h.ConvexMeasureReductionNs2 (y.convex_measure_prop_lem δ θ hδ) := ConvexMeasureBasicNs2.convex_measure_eq_lem_5512 h hδ hy

theorem convex_measure_eq_lem_4956 (a : ℝ≥0) (hy : h.ConvexMeasureReductionNs2 y) : h.ConvexMeasureReductionNs2 (y.convex_measure_le_lem_8 a) := ConvexMeasureBasicNs2.convex_measure_eq_lem_4956 h a hy

theorem abs_le_lem_2318 (hy : h.ConvexMeasureReductionNs2 y) (hz : h.ConvexMeasureReductionNs2 z) : h.ConvexMeasureReductionNs2 (y ⊞₂ z) := ConvexMeasureBasicNs2.abs_le_lem_2318 h hy hz

namespace IsRat
variable {h} {R B : ℝ}

theorem mono (hr : h.IsRat y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : h.IsRat y R' B' :=
  ConvexMeasureBasicNs2.mono hr hR hB

theorem mvpoly_poly_eq_lem_20 : h.IsRat 0 0 0 := ConvexMeasureBasicNs2.mvpoly_poly_eq_lem_20

theorem matrix_linear_eq_lem_120 (hr : h.IsRat y R B) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) : h.IsRat (h.W.matrix_linear_eq_lem_120 g y) R B := ConvexMeasureBasicNs2.matrix_linear_eq_lem_120 hr g

theorem smul (hr : h.IsRat y R B) (c : ℝ≥0) : h.IsRat (c • y) (c * R) (c * B) := ConvexMeasureBasicNs2.smul hr c

theorem matrix_linear_eq_lem_3254 (hy : h.ConvexMeasureReductionNs2 y) (hR : ConvexMeasureExactNs y R) : h.IsRat y.matrix_linear_eq_lem_3254 (R + |y.integrable_integral_eq_of_tendsto_lem|) (h.height_2 y) := ConvexMeasureBasicNs2.matrix_linear_eq_lem_3254 hy hR

theorem convex_measure_le_lem_8 (hr : h.IsRat y R B) (a : ℝ≥0) : h.IsRat (y.convex_measure_le_lem_8 a).matrix_linear_eq_lem_3254 (a + |(y.convex_measure_le_lem_8 a).integrable_integral_eq_of_tendsto_lem|) B := ConvexMeasureBasicNs2.convex_measure_le_lem_8 hr a

theorem convex_measure_prop_lem (hr : h.IsRat y R B) {δ R' : ℝ} (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, h.ConvexMeasureReductionNs2 w ∧ IsConvexMeasureEqPred84 w δ R' ∧ h.height_2 w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.integrable_integral_eq_of_tendsto_lem| ≤ 2 * δ :=
  ConvexMeasureBasicNs2.convex_measure_prop_lem hr hδ hR

end IsRat

end Ext

namespace ConvexMeasureReductionNs
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L) (p : CoreArithmeticNs226 L) {y z : h.W.M.F}

theorem convex_measure_eq_lem_7158 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : h.W.M.F) : h.primeDef_126 p (h.W.matrix_linear_eq_lem_120 g y) = (h.A.res p.1.P).matrix_linear_eq_lem_120 g (h.primeDef_126 p y) :=
  ArtinGaloisNs1374.convex_measure_eq_lem_7158 h p g y

theorem convex_measure_eq_lem_1674 (y : h.W.M.F) : (h.primeDef_126 p y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem ∧ norm_integral_eq_of_measurable_lem (h.primeDef_126 p y) = norm_integral_eq_of_measurable_lem y :=
  ArtinGaloisNs1374.convex_measure_eq_lem_1674 h p y

theorem convex_measure_le_lem_2554 (y z : h.W.M.F) : dist (h.primeDef_126 p y) (h.primeDef_126 p z) ≤ dist y z :=
  ArtinGaloisNs1374.convex_measure_le_lem_2554 h p y z

theorem convex_measure_prop_lem_1016 {δ R : ℝ} :
    (ConvexMeasureExactNs y R → ConvexMeasureExactNs (h.primeDef_126 p y) R) ∧ (IsConvexMeasureEqPred84 y δ R → IsConvexMeasureEqPred84 (h.primeDef_126 p y) δ R) :=
  ArtinGaloisNs1374.convex_measure_prop_lem_1016 h p

theorem witt_subspace_eq_of_prime_lem_82 (x : ConvexMeasureNs406 CombinatoricsGraphNs16) (hx : x.CombinatoricsGraphNs34) : h.primeDef_126 p (h.W.F x) = (h.A.res p.1.P).F x :=
  ArtinGaloisNs1374.witt_subspace_eq_of_prime_lem_82 h p x hx

theorem artin_galois_eq_lem_2948 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : h.W.M.F) :
    (h.norm_iff_lem p).nu_2 (h.W.matrix_linear_eq_lem_120 g y) = (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 g ((h.norm_iff_lem p).nu_2 y) :=
  ArtinGaloisNs3136.artin_galois_eq_lem_2948 h p g y

theorem core_arithmetic_eq_lem_3396 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (z : h.W.M.F) (n : (h.norm_iff_lem p).T.toConvexMeasureNs1682.X) :
    (h.norm_iff_lem p).b (h.W.matrix_linear_eq_lem_120 g z) ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 g n) = (h.norm_iff_lem p).b z n :=
  ArtinGaloisNs3136.core_arithmetic_eq_lem_3396 h p g z n

theorem convex_measure_eq_lem_1334 {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) :
    dist ((h.norm_iff_lem p).nu_2 (h.W.F x)) ((h.norm_iff_lem p).nu_2 (h.W.F x')) = dist (h.W.F x).matrix_linear_eq_lem_3254 (h.W.F x').matrix_linear_eq_lem_3254 :=
  ArtinGaloisNs3136.convex_measure_eq_lem_1334 h p hx hx'

theorem convex_measure_le_lem_492 (y z : h.W.M.F) : tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254 ≤ (h.norm_iff_lem p).b y ((h.norm_iff_lem p).nu_2 z) :=
  ArtinGaloisNs3136.convex_measure_le_lem_492 h p y z

theorem combinatorics_graph_le_of_prime_lem_58 (y z : h.W.M.F) : tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254 ≤ tensorLiouvilleDef_126 (h.primeDef_126 p y).matrix_linear_eq_lem_3254 (h.primeDef_126 p z).matrix_linear_eq_lem_3254 :=
  ArtinGaloisNs3136.combinatorics_graph_le_of_prime_lem_58 h p y z

theorem artin_galois_eq_lem_6914 (hy : h.ConvexMeasureReductionNs2 y) (hz : h.ConvexMeasureReductionNs2 z) {R : ℝ} (hR : 0 < R) :
    dist (h.primeDef_126 p (y ⊞₂ z)) (h.primeDef_126 p y ⊞₂ h.primeDef_126 p z) ^ 2 +
        2 * (tensorLiouvilleDef_126 (h.primeDef_126 p y).matrix_linear_eq_lem_3254 (h.primeDef_126 p z).matrix_linear_eq_lem_3254 - tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254) = 8 * R * h.artinGaloisDef_154 p y z R :=
  ArtinGaloisNs1670.artin_galois_eq_lem_6914 h p hy hz hR

theorem log_prime_sum_exists_lem {artinGaloisDef_1328 : ℝ} (hB : h.IsLogLePred24 artinGaloisDef_1328) {R R' B B' δ S : ℝ} (hy : h.IsRat y R B)
    (hz : h.IsRat z R' B') (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) :
    ∃ (y' z' : h.W.M.F) (f : CoreArithmeticNs226 L → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ h.ConvexMeasureReductionNs2 (y' ⊞₂ z') ∧ ConvexMeasureExactNs (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      h.height_2 (y' ⊞₂ z') ≤ B + B' + artinGaloisDef_1328 * S * Real.log (2 * S / δ) ∧ (∀ q, 0 ≤ f q) ∧
      (∀ T : Finset (CoreArithmeticNs226 L), ∑ q ∈ T, f q * h.galoisLogCardDef q ≤ B + B' + artinGaloisDef_1328 * S * Real.log (2 * S / δ)) ∧
      ∀ q, dist (h.primeDef_126 q (y' ⊞₂ z')) (h.primeDef_126 q y' ⊞₂ h.primeDef_126 q z') ^ 2 ≤ 8 * S * f q ∧
        dist y' z' ^ 2 ≤ dist (h.primeDef_126 q y') (h.primeDef_126 q z') ^ 2 + 8 * S * f q :=
  ArtinGaloisNs1670.log_prime_sum_exists_lem h hB hy hz hδ hR hR'

end ConvexMeasureReductionNs

end AnalyticZeroFree.Field

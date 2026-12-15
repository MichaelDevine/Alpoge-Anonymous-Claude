module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisStruct10
public import Proofs.CoreArithmetic.ArtinGaloisNs748Abs84
public import Proofs.CoreArithmetic.ArtinGaloisNs748ClosedCoreArithmeticLe
public import Proofs.CoreArithmetic.ArtinGaloisNs748CoreArithmetic1458
public import Proofs.ArtinGalois.ArtinGaloisNs748ArtinGaloisEq
public import Proofs.CombinatoricsGraph.ArtinGaloisNs748CombinatoricsGraph552
import Proofs.ConvexMeasure.FieldIntegrableLe2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748.ArtinGaloisNs562

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748 ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem artin_galois_ne_zero_lem_598 (h : ConvexMeasureReductionNs L) {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) : (h.W.F x).matrix_linear_eq_lem_3254 = h.W.F x := by
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, (h.W.convex_measure_eq_zero_lem_364 hx).1, neg_zero, FilteredRingGrading.convex_measure_eq_lem_2798]

private theorem artin_galois_le_lem_464 (h : ConvexMeasureReductionNs L) (p : CoreArithmeticNs226 L) {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34)
    (h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs (h.W.F x) (h.W.F x')) (n : (h.norm_iff_lem p).T.toConvexMeasureNs1682.X) (hn : (h.norm_iff_lem p).convex_measure_eq_lem_7024 n = 0)
    (ξ : ℝ≥0) (hξ : ξ ≠ 0) :
    (ξ : ℝ) * ((h.norm_iff_lem p).b (h.W.F x) n + (h.norm_iff_lem p).b (h.W.F x') n) ≤ dist n Chain2.o ^ 2 := by
  set y := h.W.F x with hy
  set y' := h.W.F x' with hy'
  have h_ne_zero_hyp_416 : (0 : ℝ) < ξ := lt_of_le_of_ne ξ.2 (fun e => hξ (NNReal.coe_eq_zero.mp e.symm))
  obtain ⟨hr, -, hd⟩ := convex_measure_eq_lem_916 (show y ⊞₂ y' = 0 from h_eq_hyp_3362)
  have hxs : (x.tensorLiouvilleDef_6 ξ).CombinatoricsGraphNs34 := convex_measure_eq_lem_7592.scale hx h_ne_zero_hyp_416
  have hxs' : (x'.tensorLiouvilleDef_6 ξ).CombinatoricsGraphNs34 := convex_measure_eq_lem_7592.scale hx' h_ne_zero_hyp_416
  have hs : h.W.F (x.tensorLiouvilleDef_6 ξ) = ξ • y := h.W.scale ξ x hξ hx
  have hs' : h.W.F (x'.tensorLiouvilleDef_6 ξ) = ξ • y' := h.W.scale ξ x' hξ hx'
  have iso := h.convex_measure_eq_lem_1334 p hxs hxs'
  rw [artin_galois_ne_zero_lem_598 h hxs, artin_galois_ne_zero_lem_598 h hxs', hs, hs', CoreArithmeticNs3666.convex_measure_eq_zero_lem, hd] at iso
  have hc : (ξ • y).matrix_linear_eq_lem_3254 = ξ • y := by rw [← hs]; exact artin_galois_ne_zero_lem_598 h hxs
  have hc' : (ξ • y').matrix_linear_eq_lem_3254 = ξ • y' := by rw [← hs']; exact artin_galois_ne_zero_lem_598 h hxs'
  have B := ((h.norm_iff_lem p).convex_measure_eq_zero_lem_526 (ξ • y) (ξ • y)).2 n hn
  have B' := ((h.norm_iff_lem p).convex_measure_eq_zero_lem_526 (ξ • y') (ξ • y')).2 n hn
  rw [hc, convex_measure_eq_lem_6884] at B
  rw [hc', convex_measure_eq_lem_6884, hr] at B'
  have e := (h.norm_iff_lem p).convex_measure_eq_lem_1024 ξ 0 y n
  have e' := (h.norm_iff_lem p).convex_measure_eq_lem_1024 ξ 0 y' n
  rw [FilteredRingGrading.convex_measure_eq_lem_2798] at e e'
  rw [e] at B
  rw [e'] at B'
  have det_eq_lem_342 := dist_triangle_left ((h.norm_iff_lem p).nu_2 (ξ • y)) ((h.norm_iff_lem p).nu_2 (ξ • y')) n
  rw [iso] at det_eq_lem_342
  have hr0 : 0 ≤ norm_integral_eq_of_measurable_lem y := convex_measure_eq_zero_lem_728 y
  have ha := dist_nonneg (x := n) (y := (h.norm_iff_lem p).nu_2 (ξ • y))
  have hb := dist_nonneg (x := n) (y := (h.norm_iff_lem p).nu_2 (ξ • y'))
  nlinarith [sq_nonneg (dist n ((h.norm_iff_lem p).nu_2 (ξ • y)) - dist n ((h.norm_iff_lem p).nu_2 (ξ • y'))),
    mul_nonneg h_ne_zero_hyp_416.le hr0, mul_le_mul det_eq_lem_342 det_eq_lem_342 (by positivity) (by positivity)]

theorem artin_galois_le_lem_2402 (h : ConvexMeasureReductionNs L) (p : CoreArithmeticNs226 L) {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34)
    (h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs (h.W.F x) (h.W.F x')) (n : (h.norm_iff_lem p).T.toConvexMeasureNs1682.X) (hn : (h.norm_iff_lem p).convex_measure_eq_lem_7024 n = 0) :
    (h.norm_iff_lem p).b (h.W.F x) n + (h.norm_iff_lem p).b (h.W.F x') n ≤ 0 := by
  by_contra hc
  rw [not_le] at hc
  set s := (h.norm_iff_lem p).b (h.W.F x) n + (h.norm_iff_lem p).b (h.W.F x') n with h_step_hyp_2560
  set N := dist n Chain2.o ^ 2 with hN
  have val_fld_4070 : 0 ≤ N := sq_nonneg _
  set ξ : ℝ≥0 := ⟨(N + 1) / s, by positivity⟩ with h_step_hyp_45016
  have hξ : ξ ≠ 0 := by
    intro e
    have : ((N + 1) / s : ℝ) = 0 := congrArg NNReal.toReal e
    rw [div_eq_zero_iff] at this
    rcases this with h1 | h1 <;> linarith
  have key := artin_galois_le_lem_464 h p hx hx' h_eq_hyp_3362 n hn ξ hξ
  have : (ξ : ℝ) * s = N + 1 := by
    show (N + 1) / s * s = N + 1
    field_simp
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs748.ArtinGaloisNs562

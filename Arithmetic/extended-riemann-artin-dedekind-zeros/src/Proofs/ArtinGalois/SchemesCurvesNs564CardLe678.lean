module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois1584
public import Proofs.ArtinGalois.ArtinGaloisNs36ConvexMeasureLe
public import Proofs.ArtinGalois.ArtinGaloisNs36ZmodIff8
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart10
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2074

theorem card_le_lem_678 (E : SchemesCurvesNs564 L) (hc : 1 ≤ E.matrixDef_284) (hZT : E.Z ≤ E.sc.T) :
    (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ≤ E.sc.τ / 8 := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have h_mem_hyp_2884 : E.g.β⁻¹ ≤ E.sc.τ := E.exp_eventually_lem_18.1.1.2
  have h_step_hyp_55652 : E.sc.T ^ E.matrixDef_284 ≤ E.g.β := E.exp_eventually_lem_18.1.2.2.2.1
  have h_le_hyp_10894 : (E.g.β * E.sc.T) ^ E.matrixDef_284 ≤ E.sc.lo := E.exp_eventually_lem_18.1.2.2.2.2.1
  have h_le_hyp_2972 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) h_step_hyp_55652
  have h_mem_hyp_3552 : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) h_le_hyp_10894
  have h_le_hyp_814 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.prop_fld_1228
    unfold SchemesCurvesNs564.Υ
    push_cast
    exact this
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < 5 ^ Fintype.card E.w.D := Nat.lt_pow_self (by norm_num)
    have h2 : (5 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast E.core_arithmetic_le_lem_6742) _
    have h3 : (Fintype.card E.w.D : ℝ) < 5 ^ Fintype.card E.w.D := by exact_mod_cast h1
    linarith [E.pow_le]
  have h_ne_zero_hyp_1696 : 0 < E.g.β := by linarith
  have h_le_hyp_8702 : 0 ≤ E.sc.τ := le_trans (inv_pos.2 h_ne_zero_hyp_1696).le h_mem_hyp_2884
  have hlo : 0 < E.sc.lo := by nlinarith
  have h_lt_hyp_836 : (0 : ℝ) < (E.Υ : ℝ) := lt_of_lt_of_le (by positivity) h_le_hyp_814
  have h1 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 ≤ E.sc.τ * (E.Υ : ℝ) :=
    mul_le_mul h_mem_hyp_2884 (le_trans (pow_le_pow_left₀ (by positivity) h_mem_hyp_3552 2) h_le_hyp_814) (by positivity) h_le_hyp_8702
  have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = (E.g.β⁻¹ * E.g.β) * E.g.β * E.sc.T ^ 2 := by ring
  rw [inv_mul_cancel₀ h_ne_zero_hyp_1696.ne', one_mul] at h2
  have h3 : E.sc.T ^ 2 ≤ E.g.β * E.sc.T ^ 2 := le_mul_of_one_le_left (by positivity) h_le_hyp_2972
  rw [div_le_div_iff₀ h_lt_hyp_836 (by norm_num)]
  nlinarith

theorem artin_galois_eq_lem_4344 (E : SchemesCurvesNs564 L) {q q' : ℕ} (X : towerBound → convexMeasureDef_696 E.w.D q) (Y : towerBound → convexMeasureDef_696 E.w.D q') :
    computable_eq_lem_108 X Y = E.w.zmodDef_188 1 X ((fun y => -core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) y) ∘ Y) := by
  funext o j
  show X o j - (((Y o j).val : ℕ) : ZMod q) =
    X o j + (((E.w.matrix_linear_eq_of_mvpoly_poly_lem 1).repr (-core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Y o)) j : ℤ) : ZMod q)
  rw [map_neg, Finsupp.neg_apply, E.w.artin_galois_eq_lem_4590 1]
  push_cast
  ring

theorem artin_galois_le_lem_256 (E : SchemesCurvesNs564 L) {q : ℕ} [NeZero q] (y : convexMeasureDef_696 E.w.D q) :
    coreArithmeticDef_548 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (-core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) y) ≤ q := by
  unfold coreArithmeticDef_548
  refine Finset.sup_le fun j _ => ?_
  rw [map_neg, Finsupp.neg_apply, E.w.artin_galois_eq_lem_4590 1, Int.natAbs_neg, Int.natAbs_natCast]
  exact (ZMod.val_lt _).le

theorem artin_galois_prop_lem_922 {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q q' : ι → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, towerBound → convexMeasureDef_696 D (q i)} {Y : ∀ i, towerBound → convexMeasureDef_696 D (q' i)}
    (h : MatrixLinearNs1134 (fun ω => ((fun i => X i ω), (fun i => Y i ω)))) (i : ι) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (X i) (Y i)) := by
  obtain ⟨hX, hY, hXY⟩ := convex_measure_iff_lem_102.1 (show MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω i => X i ω) (fun ω i => Y i ω)) from h)
  exact convex_measure_iff_lem_102.2 ⟨(convex_measure_iff_lem_316.1 hX).1 i, (convex_measure_iff_lem_316.1 hY).1 i,
    hXY.mono (fun ω ω' e => congrFun e i) (fun ω ω' e => congrFun e i)⟩

theorem artin_galois_eq_lem_5214 {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q q' : ι → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, towerBound → convexMeasureDef_696 D (q i)} {Y : ∀ i, towerBound → convexMeasureDef_696 D (q' i)}
    (h : MatrixLinearNs1134 (fun ω => ((fun i => X i ω), (fun i => Y i ω)))) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω i => computable_eq_lem_108 (X i) (Y i) ω) (fun ω i => Y i ω)) := by
  have h' := MatrixLinearNs1134.matrix_linear_eq_lem_2346 (show MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω i => X i ω) (fun ω i => Y i ω)) from h)
    (fun y i j => -(((y i j).val : ℕ) : ZMod (q i)))
  have e : (fun ω i => computable_eq_lem_108 (X i) (Y i) ω) =
      fun ω => (fun i => X i ω) + (fun y i j => -(((y i j).val : ℕ) : ZMod (q i))) (fun i => Y i ω) := by
    funext ω i j
    simp only [computable_eq_lem_108, Pi.add_apply, sub_eq_add_neg]
  rw [e]
  exact h'

end ArtinGaloisNs2074

end ArtinDedekindLSeries.SchemesCurvesNs564

end

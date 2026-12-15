module
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureExists
public import Proofs.MatrixLinear.MatrixLinearNs532DetMatrix44
public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.ConvexMeasure.ConeMeasurableEq68
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart86
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleHomConvexMeasureEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDensePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n r : ℕ}

theorem convex_measure_le_lem_4118 {U : Set ℝ} (hUI : U ⊆ matrix_linear_eq_lem_80 p) (μ : ℝ) : artinGaloisDef_1432 U μ ≤ (p : ℝ≥0) := by
  unfold artinGaloisDef_1432
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ, Real.toNNReal_le_iff_le_coe, NNReal.coe_natCast]
    have h := (hUI hμ).2
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  · simp [Set.indicator_apply, hμ]

theorem convex_measure_eq_lem_4526 {a : ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureNs1910 n a) (t : ℝ≥0) : AnalyticZeroFree.ConvexMeasureNs1910 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · show t • a m μ ≤ t * B
    rw [smul_eq_mul]
    exact mul_le_mul' le_rfl (hB m μ)
  · show t • a (m + 1) μ ≤ t • a m μ
    rw [smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' le_rfl (hd m μ)
  · show t • a m = 0
    rw [hz m hm', _root_.smul_zero]

theorem convex_measure_prop_of_measurable_lem_124 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : IsConvexMeasureEqZeroPred4 n y) : IsConvexMeasureEqPred56 n (convexMeasureDef_830 y U) := by
  intro i
  refine ⟨fun m => (measurable_real_toNNReal.indicator hU).const_smul (y i m),
    ⟨y i 0 * p, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show y i m • artinGaloisDef_1432 U μ ≤ y i 0 * p
    rw [smul_eq_mul]
    exact mul_le_mul' (hy.1 i (Nat.zero_le m)) (convex_measure_le_lem_4118 hUI μ)
  · show y i (m + 1) • artinGaloisDef_1432 U μ ≤ y i m • artinGaloisDef_1432 U μ
    rw [smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' (hy.1 i (Nat.le_succ m)) le_rfl
  · show y i m • artinGaloisDef_1432 U = 0
    rw [hy.2 i m hm, _root_.zero_smul]

theorem convex_measure_eq_of_measurable_lem_108 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) : IsConvexMeasureEqPred56 n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) := by
  intro i
  have hb : AnalyticZeroFree.ConvexMeasureNs1910 n (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (artinGaloisDef_1432 U)) :=
    AnalyticZeroFree.Cone.convex_measure_prop_of_measurable_lem_60 (measurable_real_toNNReal.indicator hU) ⟨p, convex_measure_le_lem_4118 hUI⟩ le_rfl
  show AnalyticZeroFree.ConvexMeasureNs1910 n ((r - (i : ℕ)) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (artinGaloisDef_1432 U))
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0]
  exact convex_measure_eq_lem_4526 hb _

variable {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

theorem convex_measure_eq_lem_6768 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (g : convexMeasureDef_312) (v : ℤ) :
    g • zmodZmodDef_46 S n a Z v = zmodZmodDef_46 S n a (convex_measure_eq_lem_1760 g Z) v := by
  unfold zmodZmodDef_46
  rw [(AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 S ha).eqv g _ (MatrixLinearNs532.zmod_eq_lem_1144 IsConvexMeasureExistsPred82 _)]
  rfl

theorem convex_measure_eq_lem_2726 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (g : convexMeasureDef_312) :
    g • zmodDef_228 S n a Z = zmodDef_228 S n a (convex_measure_eq_lem_1760 g Z) := by
  unfold zmodDef_228
  exact (AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 S fun i => ha (Fin.rev i)).eqv g Z IsConvexMeasureExistsPred82

theorem convex_measure_eq_lem_2676 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (g : convexMeasureDef_312) (v : Node2) :
    g • IsAbsZmodPropPred8 S n a Z v = IsAbsZmodPropPred8 S n a (convex_measure_eq_lem_1760 g Z) v := by
  cases v with
  | none => exact convex_measure_eq_lem_2726 S ha IsConvexMeasureExistsPred82 g
  | some v => exact convex_measure_eq_lem_6768 S ha IsConvexMeasureExistsPred82 g v

theorem convex_measure_eq_lem_1672 (g : convexMeasureDef_312) (η : CurveReduction p W.M) (s : OnePoint (AlgClosureLoc6 p)) :
    (ConvexMeasureNs1422.hom (W.act.hom g) (W.prop_fld_1460 g Unit) η).convex_measure_eq_lem_120 s = g • η.convex_measure_eq_lem_120 s := by
  rw [ConvexMeasureNs1422.matrix_eq_lem_2718]
  rfl

theorem convex_measure_eq_lem_686 (g : convexMeasureDef_312) (η : CurveReduction p W.M) (s : OnePoint (AlgClosureLoc6 p)) (z : W.M.F) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 s (g • z) (ConvexMeasureNs1422.hom (W.act.hom g) (W.prop_fld_1460 g Unit) η) = ConvexMeasureNs1422.convex_measure_le_lem_46 s z η :=
  ConvexMeasureNs1422.convex_measure_eq_lem_1708 η s z (W.act.hom g) (W.prop_fld_1460 g Unit)

theorem convex_measure_eq_lem_2098 (g : convexMeasureDef_312) (z : W.M.F) :
    ConvexMeasureNs1422.hom (W.act.hom g) (W.prop_fld_1460 g Unit) (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ z : CurveReduction p W.M) = (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (g • z) : CurveReduction p W.M) :=
  ConvexMeasureNs1422.convex_measure_eq_lem_374 _ _ fun s => by rw [convex_measure_eq_lem_1672, ConvexMeasureNs1422.convex_measure_eq_lem_5472, ConvexMeasureNs1422.convex_measure_eq_lem_5472]

theorem convex_measure_eq_lem_7104 (g : convexMeasureDef_312) (η η' : CurveReduction p W.M) :
    tensorLiouvilleDef_126 (ConvexMeasureNs1422.hom (W.act.hom g) (W.prop_fld_1460 g Unit) η) (ConvexMeasureNs1422.hom (W.act.hom g) (W.prop_fld_1460 g Unit) η') = tensorLiouvilleDef_126 η η' := by
  unfold ConvexMeasureNs1422.hom
  exact FilteredRingGrading.convex_measure_eq_lem_206 _ _ _ (ConvexMeasureNs1758.convex_measure_eq_lem_4958 _ _) η η'

theorem convex_measure_eq_lem_3372 (g : convexMeasureDef_312) (η : CurveReduction p W.M) : norm_integral_eq_of_measurable_lem (ConvexMeasureNs1422.hom (W.act.hom g) (W.prop_fld_1460 g Unit) η) = norm_integral_eq_of_measurable_lem η := by
  unfold ConvexMeasureNs1422.hom
  exact (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ η η).2

theorem convex_measure_eq_lem_304 (g : convexMeasureDef_312) (z : W.M.F) (η : CurveReduction p W.M) :
    tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (g • z) : CurveReduction p W.M) (ConvexMeasureNs1422.hom (W.act.hom g) (W.prop_fld_1460 g Unit) η) = tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ z) η := by
  rw [← convex_measure_eq_lem_2098, convex_measure_eq_lem_7104]

theorem convex_measure_eq_lem_6064 (g : convexMeasureDef_312) (u : W.M.F) (η : CurveReduction p W.M) :
    tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u : CurveReduction p W.M) (ConvexMeasureNs1422.hom (W.act.hom g) (W.prop_fld_1460 g Unit) η) = tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (g⁻¹ • u)) η := by
  rw [← convex_measure_eq_lem_304 g (g⁻¹ • u) η, smul_inv_smul]

theorem witt_subspace_prop_lem_170 (g : convexMeasureDef_312) (η : CurveReduction p W.M) : (ConvexMeasureNs1422.hom (W.act.hom g) (W.prop_fld_1460 g Unit) η).PolynomialRingsNs64 ≤ η.PolynomialRingsNs64 := by
  unfold ConvexMeasureNs1422.PolynomialRingsNs64 ConvexMeasureNs1422.hom
  refine lintegral_mono fun a => ?_
  rw [FilteredRingGrading.convex_measure_eq_lem_466]
  exact ConvexMeasureNs1758.convex_measure_le_lem_2832 _ _ _

theorem convex_measure_prop_of_measurable_zmod_lem_8 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {Z Z' : towerBound → Fin (r + 1) → ZMod (p ^ n)}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {g : convexMeasureDef_312}
    (hg : convex_measure_eq_lem_1760 g Z = Z') {v₀ : ℤ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsConvexMeasureEqZeroPred4 n c) {η : CurveReduction p W.M}
    (hη : ZmodStruct46 S n U Z v₀ c η) : ZmodStruct46 S n U Z' v₀ c (ConvexMeasureNs1422.hom (W.act.hom g) (W.prop_fld_1460 g Unit) η) := by
  subst hg
  have h_card_hyp_30 : ∀ {y : Fin (r + 1) → ℕ → ℝ≥0}, IsConvexMeasureEqZeroPred4 n y → IsConvexMeasureEqPred56 n (convexMeasureDef_830 y U) := fun hy => convex_measure_prop_of_measurable_lem_124 hU hUI hy
  have hD := witt_subspace_prop_lem_170 g η
  refine ⟨ne_top_of_le_ne_top hη.convex_measure_eq_lem_2858 hD, fun s => ?_, fun u hu => ?_, fun B => ?_, ?_, fun y hy hgy => ?_,
    fun val_fld_2332 => ?_, fun hf => ?_, fun hf x hx => ?_, fun hf y hy hfy hgy => ?_, fun hf y hy hfy v => ?_,
    fun hi v => ?_, fun hi v y hy hgy => ?_⟩
  · rw [convex_measure_eq_lem_1672]
    exact (hη.fix s).smul g
  · rw [convex_measure_eq_lem_6064 g]
    obtain ⟨I, hI⟩ := hu
    exact hη.pos _ ((hI.smul g⁻¹).convex_measure_eq_lem_7594 ((CombinatoricsGraphNs104.convex_measure_eq_lem_7544 I).convex_measure_eq_lem_1760 g⁻¹))
  · rw [convex_measure_eq_lem_6064 g, show g⁻¹ • B.mvpoly_poly_eq_lem_14 W = (B.move g⁻¹).mvpoly_poly_eq_lem_14 W from (mul_smul g⁻¹ B.g _).symm]
    exact hη.neg _
  · rw [convex_measure_eq_lem_3372]
    exact hη.finrank_abs_zmod_eq_lem
  · rw [← convex_measure_eq_lem_6768 S (h_card_hyp_30 hy) IsConvexMeasureExistsPred82, convex_measure_eq_lem_686]
    exact hη.con y hy hgy
  · rw [convex_measure_eq_lem_1672, hη.fib val_fld_2332, convex_measure_eq_lem_6768 S (h_card_hyp_30 hc) IsConvexMeasureExistsPred82]
  · exact (ENNReal.toReal_mono hη.convex_measure_eq_lem_2858 hD).trans (hη.dg hf)
  · rw [← convex_measure_eq_lem_2726 S (convex_measure_eq_of_measurable_lem_108 hU hUI) IsConvexMeasureExistsPred82, ← smul_comm g x, convex_measure_eq_lem_686]
    exact hη.val_fld_3192 hf x hx
  · rw [← convex_measure_eq_lem_2726 S (h_card_hyp_30 hy) IsConvexMeasureExistsPred82, convex_measure_eq_lem_686]
    exact hη.prop_fld_408 hf y hy hfy hgy
  · rw [← convex_measure_eq_lem_2676 S (h_card_hyp_30 hy) IsConvexMeasureExistsPred82, convex_measure_eq_lem_304]
    exact hη.gen hf y hy hfy v
  · rw [convex_measure_eq_lem_1672, hη.val_fld_6112 hi v, convex_measure_eq_lem_2676 S (h_card_hyp_30 hc) IsConvexMeasureExistsPred82]
  · rw [← convex_measure_eq_lem_6768 S (h_card_hyp_30 hy) IsConvexMeasureExistsPred82, convex_measure_eq_lem_686]
    exact hη.val_fld_2860 hi v y hy hgy

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904

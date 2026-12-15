module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.ArtinGalois.ArtinGaloisNs36ZmodIff8
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGalois1838
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGaloisEq
public import Proofs.CoreArithmetic.ConvexMeasureIncNsCoreArithmeticLe
public import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureLePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
public import Proofs.ArtinGalois.QuantitativeConvexMeasureEqPart7
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticMemPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs682
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def lift {D : Type} {Ω M : ℕ} (X : towerBound → convexMeasureDef_696 D Ω) (V : towerBound → convexMeasureDef_696 D M) : towerBound → convexMeasureDef_696 D (Ω * M) :=
  fun o j => (((X o j).val + Ω * (V o j).val : ℕ) : ZMod (Ω * M))

theorem artin_galois_prop_lem_2300 {D : Type} [Fintype D] [DecidableEq D] {Ω M : ℕ} [NeZero Ω] [NeZero M] (X : towerBound → convexMeasureDef_696 D Ω)
    (V : towerBound → convexMeasureDef_696 D M) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X V)) : MatrixLinearNs1134 (lift X V) :=
  (ArtinGaloisNs36.artin_galois_prop_of_card_lem_82 X V h).1

theorem artin_galois_eq_lem_5542 (E : SchemesCurvesNs564 L) {Ω M : ℕ} [NeZero Ω] [NeZero M] (X : towerBound → convexMeasureDef_696 E.w.D Ω)
    (V : towerBound → convexMeasureDef_696 E.w.D M) (o : towerBound) :
    E.w.artinGaloisDef_1058 1 (lift X V) o = 1 * E.w.artinGaloisDef_1058 1 X o + (Ω : 𝓞 L) * core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (V o) := by
  simp only [Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058, AnalyticZeroFree.Field.core_arithmetic_iff_lem_206, lift, one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hx : (X o j).val < Ω := ZMod.val_lt _
  have core_arithmetic_eq_lem_15176 : (V o j).val < M := ZMod.val_lt _
  have hlt : (X o j).val + Ω * (V o j).val < Ω * M := by
    calc (X o j).val + Ω * (V o j).val < Ω + Ω * (V o j).val := by omega
      _ = Ω * ((V o j).val + 1) := by ring
      _ ≤ Ω * M := Nat.mul_le_mul_left _ core_arithmetic_eq_lem_15176
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem log_card_eq_lem_6 {D : Type} [Fintype D] [DecidableEq D] {M : ℕ} [NeZero M] (V : towerBound → convexMeasureDef_696 D M) (hV : MatrixLinearNs1134 V) :
    H V = Fintype.card D * Real.log M := by
  rw [MatrixLinearNs1134.H hV, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]

theorem log_card_le_lem_306 (E : SchemesCurvesNs564 L) : (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) ≤ E.Z ^ 7 := by
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_step_hyp_29356 : 5 ≤ E.P := E.core_arithmetic_le_lem_6742
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast (by omega : 1 ≤ E.P)
  have h_eq_hyp_4996 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h_eq_hyp_4996
  have h_log_card_le_hyp_24 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have htop : Real.log (E.top : ℝ) = ⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ) := by
    rw [SchemesCurvesNs564.top, Nat.cast_pow, Real.log_pow]
  have a1 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ val_fld_588 (by norm_num)
  have a2 : 2 * E.Z ^ 6 ≤ E.Z ^ 7 := by
    rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 6, E.prop_fld_1142]
  rw [htop]
  calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
      = ⌈E.Z ^ 5⌉₊ * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hceil (hd.trans h_log_card_le_hyp_24) (by positivity) (by positivity)
    _ = E.Z ^ 6 + E.Z := by ring
    _ ≤ E.Z ^ 7 := by linarith

theorem witt_subspace_prop_lem_2 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m : ℕ) (a : ConvexMeasureNs884 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ConvexMeasureNs884.ArtinGaloisNs2186 E.g m a →
      ∀ (Ω M N : ℕ) [NeZero Ω] [NeZero M] [NeZero N], ConvexMeasureNs1540 E.w E.sc m Ω → ConvexMeasureNs1540 E.w E.sc m (Ω * M) →
        ConvexMeasureNs1540 E.w E.sc m N → Ω * M ≤ E.top → ∀ (X : towerBound → convexMeasureDef_696 E.w.D Ω) (V : towerBound → convexMeasureDef_696 E.w.D M)
        {Θ : Type} [Fintype Θ] (W : towerBound → Θ) (Y : towerBound → convexMeasureDef_696 E.w.D N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 V (mvpoly_poly_eq_lem_28 X W)) →
        IsConvexMeasureEqPred184 Y (mvpoly_poly_eq_lem_28 X W) → MatrixLinearNs1134 Y →
        dist (E.core_arithmetic_le_lem_14 a (Ω * M) (lift X V)) (E.core_arithmetic_le_lem_14 a N Y) ≤ (E.Z ^ k')⁻¹ →
          dist (E.core_arithmetic_le_lem_14 a Ω X) (E.core_arithmetic_le_lem_14 a N Y) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨2 * k + 10, 2 * k + 12, ?_⟩
  intro E hE m a hm h_mem_hyp_2948 hmn ha Ω M N _ _ _ h_step_hyp_61992 h_le_hyp_13848 hN hle X V Θ _ W Y h_step_hyp_57782 hY h_mem_hyp_1758 hd
  haveI : E.w.toConvexMeasureReductionNs.W.IsDense := E.w.toConvexMeasureReductionNs.artin_galois_eq_lem_1964
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have hV : MatrixLinearNs1134 V := h_step_hyp_57782.computable_eq_lem_10
  have h_le_hyp_4652 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X W) := h_step_hyp_57782.snd
  have hX : MatrixLinearNs1134 X := h_le_hyp_4652.computable_eq_lem_10
  have h_step_hyp_28058 : MatrixLinearNs370.Indep V X := Indep.mono h_step_hyp_57782.mvpoly_poly_val_le_lem (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 V) (ConvexMeasureNs506.convex_measure_eq_lem_7102 X W)
  have h_step_hyp_5732 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X V) := ConvexMeasureNs506.matrix_linear_prop_of_lin_indep_zmod_lem_2 hX hV h_step_hyp_28058.symm
  have hL : MatrixLinearNs1134 (lift X V) := artin_galois_prop_lem_2300 X V h_step_hyp_5732
  have core_arithmetic_prop_lem_2528 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a := ⟨hm, hmn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, ha⟩
  have hc1 : 1 ≤ E.matrixDef_284 := le_trans (by omega) hE.1
  have val_fld_5230 : H V = Fintype.card E.w.D * Real.log M := log_card_eq_lem_6 V hV
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have h_le_hyp_3986 : Real.log (M : ℝ) ≤ Real.log ((Ω * M : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_mul_of_pos_left M (NeZero.pos Ω))
  have h_log_hyp_222 : Real.log ((Ω * M : ℕ) : ℝ) ≤ Real.log (E.top : ℝ) :=
    Real.log_le_log (by exact_mod_cast Nat.mul_pos (NeZero.pos Ω) (NeZero.pos M)) (by exact_mod_cast hle)
  have hHT : H V ≤ E.sc.T ^ 2 := by
    rw [val_fld_5230]
    calc (Fintype.card E.w.D : ℝ) * Real.log (M : ℝ)
        ≤ (Fintype.card E.w.D : ℝ) * Real.log ((Ω * M : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h_le_hyp_3986 core_arithmetic_exists_lem_828
      _ ≤ E.sc.T := h_le_hyp_13848.2
      _ ≤ E.sc.T ^ 2 := le_self_pow₀ val_fld_5822 (by norm_num)
  have h_mem_hyp_2262 : H V ≤ E.Z ^ 7 := by
    rw [val_fld_5230]
    exact (mul_le_mul_of_nonneg_left (h_le_hyp_3986.trans h_log_hyp_222) core_arithmetic_exists_lem_828).trans (log_card_le_lem_306 E)
  have hshift := E.ℛ.convex_measure_le_of_abs_zmod_lem hc1 core_arithmetic_prop_lem_2528 h_step_hyp_61992 h_le_hyp_13848 h_step_hyp_5732 hL hHT 1 (Or.inl rfl)
    (fun v => (Ω : 𝓞 L) * AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) v) (by
      rw [ConvexMeasureNs506.abs_eq_zero_lem_78 (fun o h => h (artin_galois_eq_lem_5542 E X V o))]
      exact div_nonneg E.sc.core_arithmetic_lt_lem_244.le (by norm_num))
  set ε : ℝ := (E.Z ^ (2 * k + 10))⁻¹ with hε
  have hε0 : 0 ≤ ε := by positivity
  have h_ideal_eq_hyp_18 : E.sc.e * E.sc.T ^ 2 ≤ ε := by
    have he1 : E.sc.e ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
    have hcR : 2 * k + 12 ≤ E.matrixDef_284 := hE.1
    have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ val_fld_588 (by omega)).trans hE.2.1
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
      _ ≤ (E.sc.T ^ (2 * k + 10 + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega))) (by positivity)
      _ = (E.sc.T ^ (2 * k + 10))⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ ε := inv_anti₀ (pow_pos h_diff_hyp _) (pow_le_pow_left₀ h_diff_hyp.le hZT _)
  have hd₁ : dist (E.ℛ.matrix_linear_exists_lem_470 a (Ω * M) (lift X V) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W V) (E.ℛ.matrix_linear_exists_lem_470 a Ω X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W V) ≤ ε :=
    hshift.trans h_ideal_eq_hyp_18
  obtain ⟨MatrixLinearNs2220, hIs, zmodZmodDef_144⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 hV h_step_hyp_57782.mvpoly_poly_val_le_lem
  have htop : MatrixLinearNs2220.top E.w.W = IsMvpolyPolyIdealEqZeroPred12 E.w.W V := WittSubspaceNs122.Is.top (W := E.w.W) hIs
  have h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 E.w.W) := htop ▸ WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := E.w.W) MatrixLinearNs2220
  have h_step_hyp_26412 : MatrixLinearNs2220.MatrixLinearNs2764 E.w.W (E.ℛ.matrix_linear_exists_lem_470 a Ω X) :=
    ConvexMeasureConeNs2.IsTensorLiouvilleLtPred (ConvexMeasureConeNs2.mono (E.ℛ.fix X core_arithmetic_prop_lem_2528 h_step_hyp_61992 hX) (ConvexMeasureNs506.convex_measure_eq_lem_7102 X W)) zmodZmodDef_144
  have h_step_hyp_6114 : MatrixLinearNs2220.MatrixLinearNs2764 E.w.W (E.ℛ.matrix_linear_exists_lem_470 a N Y) := ConvexMeasureConeNs2.IsTensorLiouvilleLtPred (ConvexMeasureConeNs2.mono (E.ℛ.fix Y core_arithmetic_prop_lem_2528 hN h_mem_hyp_1758) hY) zmodZmodDef_144
  have hkx : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 E.w.W) (E.ℛ.matrix_linear_exists_lem_470 a Ω X) := htop ▸ WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 h_step_hyp_26412
  have h_mvpoly_poly_hyp_4 : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 E.w.W) (E.ℛ.matrix_linear_exists_lem_470 a N Y) := htop ▸ WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 h_step_hyp_6114
  have hxf : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) (E.ℛ.matrix_linear_exists_lem_470 a Ω X) = 0 := by
    rw [← htop]; exact disjoint_eq_zero_lem_6 (WittSubspaceNs122.coreArithmeticDef_824 MatrixLinearNs2220).1 (WittSubspaceNs122.matrix_linear_eq_lem_3086 MatrixLinearNs2220).1 h_step_hyp_26412
  have hyf : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) (E.ℛ.matrix_linear_exists_lem_470 a N Y) = 0 := by
    rw [← htop]; exact disjoint_eq_zero_lem_6 (WittSubspaceNs122.coreArithmeticDef_824 MatrixLinearNs2220).1 (WittSubspaceNs122.matrix_linear_eq_lem_3086 MatrixLinearNs2220).1 h_step_hyp_6114
  have h_step_hyp_20764 : Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) := AnalyticZeroFree.Field.Quantitative.core_arithmetic_eq_lem_18084 (h := E.w.toConvexMeasureReductionNs) hV.1
  have h_step_hyp_1724 : Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 E.w.W) := AnalyticZeroFree.Field.Quantitative.core_arithmetic_eq_lem_6630 (h := E.w.toConvexMeasureReductionNs) MatrixLinearNs2220
  obtain ⟨h_step_hyp_58190, -, h_step_hyp_40258⟩ := E.S.artin_galois_eq_lem_10246 h_step_hyp_20764 h_step_hyp_1724 h_eq_hyp_3362 hkx
  obtain ⟨h_step_hyp_48918, h_step_hyp_29914, -⟩ := E.S.artin_galois_eq_lem_10246 h_step_hyp_20764 h_step_hyp_1724 h_eq_hyp_3362 h_mvpoly_poly_hyp_4
  have h_step_hyp_928 := E.S.artin_galois_prop_lem_1314 h_step_hyp_20764 h_step_hyp_1724 h_eq_hyp_3362
  have hfm : (IsMvpolyPolyIdealEqZeroPred12 E.w.W V).integrable_integral_eq_of_tendsto_lem = 0 := AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3832.convex_measure_eq_zero_lem_854 h_step_hyp_20764
  have hgm := E.S.res.convex_measure_eq_lem_1674 (IsMvpolyPolyIdealEqZeroPred12 E.w.W V)
  have submodule_le_lem_172 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) ≤ E.Z ^ 4 := by
    have h2 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) ^ 2 ≤ (E.Z ^ 4) ^ 2 := by
      rw [convex_measure_eq_lem_5852 hV.1]
      calc H V ≤ E.Z ^ 7 := h_mem_hyp_2262
        _ ≤ E.Z ^ 8 := pow_le_pow_right₀ val_fld_588 (by norm_num)
        _ = (E.Z ^ 4) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) (by positivity) two_ne_zero).mp h2
  set δ := dist (E.core_arithmetic_le_lem_14 a (Ω * M) (lift X V)) (E.core_arithmetic_le_lem_14 a N Y) with hδ
  have prop_fld_1244 : 0 ≤ δ := dist_nonneg
  have h_eq_hyp_7806 : tensorLiouvilleDef_126 (E.core_arithmetic_le_lem_14 a (Ω * M) (lift X V)) (E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W V)) ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) * δ := by
    have h := abs_le_lem_896 (E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W V)) (E.core_arithmetic_le_lem_14 a (Ω * M) (lift X V)) (E.core_arithmetic_le_lem_14 a N Y)
    rw [hgm.2] at h
    have hy0 : tensorLiouvilleDef_126 (E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W V)) (E.core_arithmetic_le_lem_14 a N Y) = 0 := by rw [convex_measure_eq_lem_500, h_step_hyp_29914, convex_measure_eq_lem_500, hyf]
    rw [convex_measure_eq_lem_500, ← sub_zero (tensorLiouvilleDef_126 _ _), ← hy0]
    exact (le_abs_self _).trans h
  have h_step_hyp_61934 : -(norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) * ε) ≤ tensorLiouvilleDef_126 (E.ℛ.matrix_linear_exists_lem_470 a (Ω * M) (lift X V)) (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) := by
    have hb := h_eq_hyp_3362.convex_measure_eq_lem_5946 hkx h_eq_hyp_3362.convex_measure_eq_lem_3640
    rw [hxf, zero_add, convex_measure_eq_zero_lem_266] at hb
    have h1 := abs_le_lem_896 (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) (E.ℛ.matrix_linear_exists_lem_470 a (Ω * M) (lift X V) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W V)
      (E.ℛ.matrix_linear_exists_lem_470 a Ω X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W V)
    have h2 := abs_le_lem_896 (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) (E.ℛ.matrix_linear_exists_lem_470 a (Ω * M) (lift X V))
      (E.ℛ.matrix_linear_exists_lem_470 a (Ω * M) (lift X V) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W V)
    rw [convex_measure_le_lem_3588] at h2
    have core_arithmetic_le_lem_1142 : 0 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) := convex_measure_eq_zero_lem_728 _
    have h_eq_hyp_8490 := (abs_le.mp (h1.trans (mul_le_mul_of_nonneg_left hd₁ core_arithmetic_le_lem_1142))).1
    have h2' := (abs_le.mp h2).1
    rw [convex_measure_eq_lem_500]
    nlinarith
  have h_eq_hyp_4928 := ConvexMeasureIncNs.core_arithmetic_le_lem_1800 E.S.res (E.ℛ.matrix_linear_exists_lem_470 a (Ω * M) (lift X V)) (IsMvpolyPolyIdealEqZeroPred12 E.w.W V)
  simp only [FilteredRingGrading.matrix_linear_eq_lem_3254, hgm.1, hfm, neg_zero, FilteredRingGrading.convex_measure_eq_lem_2798, FilteredRingGrading.convex_measure_eq_lem_1172, mul_zero, add_zero] at h_eq_hyp_4928
  set ρ : ℝ := (E.Z ^ (k + 3))⁻¹ with hρ
  have h_lt_hyp_894 : 0 ≤ ρ := by positivity
  have h_lt_hyp_1338 : ε ≤ ρ := inv_anti₀ (pow_pos h_diff_hyp _) (pow_le_pow_right₀ val_fld_588 (by omega))
  have deriv_coeff_nat_deg_le_lem_6 : E.Z ^ 4 * ε = ρ ^ 2 := by
    rw [hε, hρ]; field_simp; ring
  have hs : dist (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 a (Ω * M) (lift X V) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W V))
      (E.core_arithmetic_le_lem_14 a (Ω * M) (lift X V) ⊞₂ E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W V)) ≤ 2 * ρ := by
    have det_eq_lem_132 : dist (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 a (Ω * M) (lift X V) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W V))
        (E.core_arithmetic_le_lem_14 a (Ω * M) (lift X V) ⊞₂ E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W V)) ^ 2 ≤ (2 * ρ) ^ 2 := by
      have h_le_hyp_7184 : δ ≤ ε := hd.trans (le_of_eq rfl)
      have core_arithmetic_le_lem_1142 : 0 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) := convex_measure_eq_zero_lem_728 _
      calc _ ≤ 2 * (norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) * δ + norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) * ε) := by
            have := h_eq_hyp_4928; unfold SchemesCurvesNs564.core_arithmetic_le_lem_14 at h_eq_hyp_7806; linarith
        _ ≤ 2 * (E.Z ^ 4 * ε + E.Z ^ 4 * ε) := by gcongr
        _ = (2 * ρ) ^ 2 := by rw [deriv_coeff_nat_deg_le_lem_6]; ring
    exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).mp det_eq_lem_132
  have hA : dist (E.core_arithmetic_le_lem_14 a Ω X ⊞₂ E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W V)) (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 a (Ω * M) (lift X V) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W V)) ≤ ε := by
    rw [← h_step_hyp_40258, dist_comm]
    exact (E.S.res.core_arithmetic_le_of_prime_lem_46 _ _).trans hd₁
  have hC : dist (E.core_arithmetic_le_lem_14 a (Ω * M) (lift X V) ⊞₂ E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W V)) (E.core_arithmetic_le_lem_14 a N Y ⊞₂ E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W V)) ≤ δ := by
    have := convex_measure_eq_lem_7224 (E.core_arithmetic_le_lem_14 a (Ω * M) (lift X V)) (E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W V)) (E.core_arithmetic_le_lem_14 a N Y) (E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W V))
    rw [dist_self, add_zero] at this
    exact this
  have hcan : dist (E.core_arithmetic_le_lem_14 a Ω X) (E.core_arithmetic_le_lem_14 a N Y) =
      dist (E.core_arithmetic_le_lem_14 a Ω X ⊞₂ E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W V)) (E.core_arithmetic_le_lem_14 a N Y ⊞₂ E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W V)) :=
    (h_step_hyp_928.convex_measure_eq_lem_7224 h_step_hyp_58190 h_step_hyp_48918).symm
  have h_le_hyp_14932 : 4 * ρ ≤ (E.Z ^ k)⁻¹ := by
    have h_le_hyp_14548 : (4 : ℝ) ≤ E.Z ^ 3 := le_trans (by norm_num) (le_trans E.prop_fld_1142 (le_self_pow₀ val_fld_588 (by norm_num)))
    rw [hρ, pow_add, mul_inv]
    calc 4 * ((E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) = (E.Z ^ k)⁻¹ * (4 * (E.Z ^ 3)⁻¹) := by ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := by
          gcongr
          rw [mul_inv_le_iff₀ (by positivity)]
          linarith
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have h_le_hyp_7184 : δ ≤ ε := hd
  rw [hcan]
  calc _ ≤ dist (E.core_arithmetic_le_lem_14 a Ω X ⊞₂ E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W V)) (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 a (Ω * M) (lift X V) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W V)) +
        dist (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 a (Ω * M) (lift X V) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W V))
          (E.core_arithmetic_le_lem_14 a (Ω * M) (lift X V) ⊞₂ E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W V)) +
        dist (E.core_arithmetic_le_lem_14 a (Ω * M) (lift X V) ⊞₂ E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W V)) (E.core_arithmetic_le_lem_14 a N Y ⊞₂ E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W V)) :=
        dist_triangle4 _ _ _ _
    _ ≤ ρ + 2 * ρ + ρ := by linarith
    _ ≤ (E.Z ^ k)⁻¹ := by linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs682

end

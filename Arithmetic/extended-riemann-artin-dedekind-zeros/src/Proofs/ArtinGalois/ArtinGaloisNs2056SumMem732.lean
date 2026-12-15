module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart110
public import Proofs.ArtinGalois.SchemesCurvesNs564Star
public import Proofs.ArtinGalois.SchemesCurvesNs564IdealNormIdeal
public import Proofs.CoreArithmetic.CoreArithmeticNs2344AbsLe872
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisStruct138
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt
public import Proofs.ArtinGalois.ArtinGaloisNs318AbsMem8
public import Proofs.ArtinGalois.QuantitativeConvexMeasureEqPart7

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2796

theorem sum_mem_lem_732 (E : SchemesCurvesNs564 L) {n n' : E.w.W.M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') {σ : Type} (s : Finset σ)
    (u : σ → E.w.W.M.F) (hu : ∀ i ∈ s, FilteredRingGrading.WittSubspacePointsNs4 n n' (u i)) :
    FilteredRingGrading.WittSubspacePointsNs4 n n' (core_arithmetic_prop_lem_1546 s u) ∧ tensorLiouvilleDef_126 n (core_arithmetic_prop_lem_1546 s u) = ∑ i ∈ s, tensorLiouvilleDef_126 n (u i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  have hl : ∀ i ∈ s.toList, FilteredRingGrading.WittSubspacePointsNs4 n n' (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact ⟨h.convex_measure_eq_lem_7012 0, by simp⟩
  | cons a l ih =>
    obtain ⟨hk, hip⟩ := ih fun i hi => hl i (by simp [hi])
    have ha := hl a (by simp)
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨h.convex_measure_eq_lem_6714 ha hk, by rw [h.convex_measure_eq_lem_5946 ha hk, hip]⟩

theorem artin_galois_le_lem_3474 (k : ℕ) (E : SchemesCurvesNs564 L) (hE : E.ConvexMeasureSitesNs2 (k + 8)) {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L}
    (ha : E.ArtinGaloisNs1154 m a q) {X : towerBound → convexMeasureDef_696 E.w.D q} (hX : MatrixLinearNs1134 X) :
    tensorLiouvilleDef_126 (E.ℛ.matrix_linear_exists_lem_470 a q X) (IsMvpolyPolyIdealEqZeroPred12 E.w.W X) ≤ sumDef_566 m a + (E.Z ^ k)⁻¹ := by
  have hcR : k + 8 ≤ E.matrixDef_284 := hE.1
  have hT : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a := ⟨ha.1, ha.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, ha.2.2.2.1⟩
  have h1 := ArtinDedekindLSeries.ArtinGaloisNs36.abs_le_lem_1800 E.ℛ (by omega) (by omega) hT ha.2.2.2.2 hX
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_step_hyp_8726 : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hE.2.1
  have he : E.sc.e ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
  have he0 := E.sc.polynomial_rings_lt_lem_40
  have h3 : E.sc.e * E.sc.T ^ E.matrixDef_284 ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), one_div]; exact he
  have h2 : E.sc.T ^ (k + 2) ≤ E.sc.T ^ E.matrixDef_284 := pow_le_pow_right₀ (by linarith) (by omega)
  have h4 : E.Z ^ k ≤ E.sc.T ^ k := pow_le_pow_left₀ (by linarith) hZT _
  have h5 : E.sc.e * E.sc.T ^ 2 * E.Z ^ k ≤ 1 :=
    calc E.sc.e * E.sc.T ^ 2 * E.Z ^ k ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ k := by gcongr
      _ = E.sc.e * E.sc.T ^ (k + 2) := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.matrixDef_284 := by gcongr
      _ ≤ 1 := h3
  have key : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]; exact h5
  have := (abs_le.1 h1).2
  linarith

theorem artin_galois_prop_lem_1688 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (q : ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z)) (matrix_eq_zero_lem_168 : E.IsArtinGaloisPropPred54 X) (x : ι) :
    ∃ n : E.w.W.M.F, Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs (IsMvpolyPolyIdealEqZeroPred12 E.w.W (X x)) ∧ Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs n ∧
      FilteredRingGrading.ConvexMeasureShiftNs (IsMvpolyPolyIdealEqZeroPred12 E.w.W (X x)) n ∧ ∀ a : ι → ConvexMeasureNs884 L, (∀ z, E.ArtinGaloisNs1154 m (a z) (q z)) →
        FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 E.w.W (X x)) n (E.artinGaloisDef_332 a q X) ∧
        tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 E.w.W (X x)) (E.artinGaloisDef_332 a q X) = tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 E.w.W (X x)) (E.ℛ.matrix_linear_exists_lem_470 (a x) (q x) (X x)) := by
  set Z' : towerBound → ∀ z : {z // z ≠ x}, convexMeasureDef_696 E.w.D (q z) := fun o z => X z o with hZ'
  have hP : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (X x) Z') :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 matrix_eq_zero_lem_168 (Equiv.piSplitAt x (fun z => convexMeasureDef_696 E.w.D (q z)))
  have h_step_hyp_38152 : ∀ z, MatrixLinearNs1134 (X z) := fun z => ((PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316 (E := X)).1 matrix_eq_zero_lem_168).1 z
  have h_step_hyp_52250 : Loc (X x) := (h_step_hyp_38152 x).1
  have hF : Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs (IsMvpolyPolyIdealEqZeroPred12 E.w.W (X x)) := Quantitative.core_arithmetic_eq_lem_18084 h_step_hyp_52250
  obtain ⟨n, hn, ho, h_step_hyp_880, h_step_hyp_16402⟩ := ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_eq_lem_19906 (h := E.w.toConvexMeasureReductionNs) hP (1 : ℝ≥0)
  simp only [one_smul] at ho h_step_hyp_880 h_step_hyp_16402
  have h_step_hyp_26658 : PlacedTensorLiouville.MatrixLinearNs370.Indep (X x) Z' := PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.mvpoly_poly_val_le_lem hP
  refine ⟨n, hF, hn, ho, fun a ha => ?_⟩
  have hT : ∀ z, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (a z) := fun z =>
    ⟨(ha z).1, (ha z).2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, (ha z).2.2.2.1⟩
  have hfix : ∀ z, ConvexMeasureConeNs2 (X z) (E.ℛ.matrix_linear_exists_lem_470 (a z) (q z) (X z)) := fun z =>
    E.ℛ.fix (X z) (hT z) (ha z).2.2.2.2 (h_step_hyp_38152 z)
  have hN : ∀ z, ConvexMeasureConeNs14 (E.ℛ.matrix_linear_exists_lem_470 (a z) (q z) (X z)) := fun z =>
    E.ℛ.coreArithmeticDef_824 (X z) (hT z) (ha z).2.2.2.2 (h_step_hyp_38152 z)
  have h_step_hyp_26866 : ∀ z (hz : z ≠ x), ConvexMeasureConeNs2 Z' (E.ℛ.matrix_linear_exists_lem_470 (a z) (q z) (X z)) := fun z hz =>
    (hfix z).mono (fun o o' h => congrFun h ⟨z, hz⟩)
  have hk : ∀ z, FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 E.w.W (X x)) n (E.ℛ.matrix_linear_exists_lem_470 (a z) (q z) (X z)) := by
    intro z
    by_cases hz : z = x
    · subst hz; exact h_step_hyp_880 _ (hfix z)
    · exact h_step_hyp_16402 _ (hN z) (h_step_hyp_26866 z hz)
  have prod_prop_lem := sum_mem_lem_732 E ho Finset.univ (fun z => E.ℛ.matrix_linear_exists_lem_470 (a z) (q z) (X z)) (fun z _ => hk z)
  refine ⟨prod_prop_lem.1, ?_⟩
  rw [show E.artinGaloisDef_332 a q X = core_arithmetic_prop_lem_1546 Finset.univ (fun z => E.ℛ.matrix_linear_exists_lem_470 (a z) (q z) (X z)) from rfl, prod_prop_lem.2]
  rw [Finset.sum_eq_single x]
  · intro z _ hz
    have h2 := AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs318.artin_galois_eq_lem_8884 E.w.toConvexMeasureReductionNs h_step_hyp_26658 (a := IsMvpolyPolyIdealEqZeroPred12 E.w.W (X x)) (a' := 0) (b := 0)
      (b' := E.ℛ.matrix_linear_exists_lem_470 (a z) (q z) (X z)) ⟨convex_measure_eq_lem_6708 h_step_hyp_52250, hF.coreArithmeticDef_824⟩
      (AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs318.abs_mem_lem_8 E.w.toConvexMeasureReductionNs (X x)) (AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs318.abs_mem_lem_8 E.w.toConvexMeasureReductionNs Z')
      ⟨h_step_hyp_26866 z hz, hN z⟩
    simpa using h2
  · intro h; exact absurd (Finset.mem_univ x) h

end ArtinGaloisNs2796

open Classical in
theorem card_le_lem_682 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → ArtinGaloisNs950 L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.CoreArithmeticNs114 m r₁ F → E.CoreArithmeticNs114 m r₂ F' → E.IsArtinGaloisNeZeroPred16 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.SchemesCurvesNs40 m (r₁ + r₂) Q →
      E.SchemesCurvesNs40 m (r₁ + r₂) (Q * E.Υ ^ 2) → E.SchemesCurvesNs40 m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, ConvexMeasureNs1540 E.w E.sc m (q z)) → E.IsArtinGaloisPropPred54 X → j₁ < E.CoreArithmeticNs2718 → j₂ < E.CoreArithmeticNs2718 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ prop_fld_2348 coreArithmeticDef_1150 : E.w.W.M.F,
      Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs (IsMvpolyPolyIdealEqZeroPred12 E.w.W (X x)) ∧ Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs prop_fld_2348 ∧
      Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs (IsMvpolyPolyIdealEqZeroPred12 E.w.W (X y)) ∧ Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs coreArithmeticDef_1150 ∧
      FilteredRingGrading.ConvexMeasureShiftNs (IsMvpolyPolyIdealEqZeroPred12 E.w.W (X x)) prop_fld_2348 ∧ FilteredRingGrading.ConvexMeasureShiftNs (IsMvpolyPolyIdealEqZeroPred12 E.w.W (X y)) coreArithmeticDef_1150 ∧
      FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 E.w.W (X x)) prop_fld_2348 (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X) ∧ FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 E.w.W (X x)) prop_fld_2348 (E.artinGaloisDef_332 (IsArtinGaloisExistsPred22 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) x y) q X) ∧
      FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 E.w.W (X y)) coreArithmeticDef_1150 (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X) ∧ FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 E.w.W (X y)) coreArithmeticDef_1150 (E.artinGaloisDef_332 (IsArtinGaloisExistsPred22 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) x y) q X) ∧
      tensorLiouvilleDef_126 (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X) (IsMvpolyPolyIdealEqZeroPred12 E.w.W (X x)) ≤ sumDef_566 m (E.IsSubmoduleIffPred (F (i + 1))) + (E.Z ^ k)⁻¹ ∧
      tensorLiouvilleDef_126 (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X) (IsMvpolyPolyIdealEqZeroPred12 E.w.W (X y)) ≤ sumDef_566 m (E.IsSubmoduleIffPred (F i)) + (E.Z ^ k)⁻¹ ∧
      tensorLiouvilleDef_126 (E.artinGaloisDef_332 (IsArtinGaloisExistsPred22 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) x y) q X) (IsMvpolyPolyIdealEqZeroPred12 E.w.W (X x)) ≤ sumDef_566 m (E.IsSubmoduleIffPred (F' j)) + (E.Z ^ k)⁻¹ ∧
      tensorLiouvilleDef_126 (E.artinGaloisDef_332 (IsArtinGaloisExistsPred22 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) x y) q X) (IsMvpolyPolyIdealEqZeroPred12 E.w.W (X y)) ≤ sumDef_566 m (E.IsSubmoduleIffPred (F' (j + 1))) + (E.Z ^ k)⁻¹ := by

  intro κ k
  refine ⟨k + 8, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ _hι hm1 h_mem_hyp_2948 hmn _hr hF hF' h_step_hyp_59924 hxy htx h_step_hyp_46168 hle h_step_hyp_27508
    h_le_hyp_10998 h_step_hyp_61932 h_step_hyp_11054 h_step_hyp_41402 h_step_hyp_43586 h_step_hyp_14174 matrix_eq_zero_lem_168 h_step_hyp_41058 h_step_hyp_55904 h_step_hyp_46664 h_step_hyp_4740 h_step_hyp_61008
  have h_le_hyp_14916 : ∀ z, E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (F (t z).1)) (q z) := fun z =>
    ⟨hm1, hmn, h_mem_hyp_2948, ArtinGaloisNs1624.convex_measure_le_lem_3034 E (fun τ j => hF.2.2 _ (hle z).1 τ j), h_step_hyp_14174 z⟩
  have h_step_hyp_35244 : ∀ z, E.ArtinGaloisNs1154 m (IsArtinGaloisExistsPred22 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) x y z) (q z) := by
    intro z
    have hG : ∀ w, E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (F' (t w).2)) (q z) := fun w =>
      ⟨hm1, hmn, h_mem_hyp_2948, ArtinGaloisNs1624.convex_measure_le_lem_3034 E (fun τ j => hF'.2.2 _ (hle w).2 τ j), h_step_hyp_14174 z⟩
    unfold IsArtinGaloisExistsPred22
    split_ifs <;> exact hG _
  have h_det_hyp_82 : ∀ z, MatrixLinearNs1134 (X z) := fun z => ((PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316 (E := X)).1 matrix_eq_zero_lem_168).1 z
  obtain ⟨prop_fld_2348, hpX, h_le_hyp_11888, h_eq_hyp_3738, hX⟩ := ArtinGaloisNs2796.artin_galois_prop_lem_1688 E m q X matrix_eq_zero_lem_168 x
  obtain ⟨coreArithmeticDef_1150, card_le_fld_18, h_le_hyp_15186, h_step_hyp_59658, hY⟩ := ArtinGaloisNs2796.artin_galois_prop_lem_1688 E m q X matrix_eq_zero_lem_168 y
  obtain ⟨h_step_hyp_21956, h_step_hyp_32260⟩ := hX _ h_le_hyp_14916
  obtain ⟨h_step_hyp_1794, h_step_hyp_8198⟩ := hX _ h_step_hyp_35244
  obtain ⟨h_step_hyp_12444, h_step_hyp_15708⟩ := hY _ h_le_hyp_14916
  obtain ⟨h_step_hyp_47252, h_step_hyp_42470⟩ := hY _ h_step_hyp_35244
  refine ⟨prop_fld_2348, coreArithmeticDef_1150, hpX, h_le_hyp_11888, card_le_fld_18, h_le_hyp_15186, h_eq_hyp_3738, h_step_hyp_59658, h_step_hyp_21956, h_step_hyp_1794, h_step_hyp_12444, h_step_hyp_47252, ?_, ?_, ?_, ?_⟩
  · rw [CoreArithmeticNs3666.convex_measure_eq_lem_500, h_step_hyp_32260, CoreArithmeticNs3666.convex_measure_eq_lem_500]
    have := ArtinGaloisNs2796.artin_galois_le_lem_3474 k E hE (h_le_hyp_14916 x) (h_det_hyp_82 x)
    simpa [htx] using this
  · rw [CoreArithmeticNs3666.convex_measure_eq_lem_500, h_step_hyp_15708, CoreArithmeticNs3666.convex_measure_eq_lem_500]
    have := ArtinGaloisNs2796.artin_galois_le_lem_3474 k E hE (h_le_hyp_14916 y) (h_det_hyp_82 y)
    simpa [h_step_hyp_46168] using this
  · rw [CoreArithmeticNs3666.convex_measure_eq_lem_500, h_step_hyp_8198, CoreArithmeticNs3666.convex_measure_eq_lem_500]
    have := ArtinGaloisNs2796.artin_galois_le_lem_3474 k E hE (h_step_hyp_35244 x) (h_det_hyp_82 x)
    simpa [IsArtinGaloisExistsPred22, h_step_hyp_46168] using this
  · rw [CoreArithmeticNs3666.convex_measure_eq_lem_500, h_step_hyp_42470, CoreArithmeticNs3666.convex_measure_eq_lem_500]
    have := ArtinGaloisNs2796.artin_galois_le_lem_3474 k E hE (h_step_hyp_35244 y) (h_det_hyp_82 y)
    simpa [IsArtinGaloisExistsPred22, Ne.symm hxy, htx] using this

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2056

end

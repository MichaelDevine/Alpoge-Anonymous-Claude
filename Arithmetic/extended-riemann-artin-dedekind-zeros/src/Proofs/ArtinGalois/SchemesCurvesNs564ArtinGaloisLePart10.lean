module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt
public import Proofs.ArtinGalois.ArtinGaloisNs572ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs1624ArtinGaloisLe
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois902
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart15
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart6
public import Proofs.ArtinGalois.ArtinGaloisNs3140ArtinGaloisLePart3
public import Proofs.ConvexMeasure.CoreArithmeticNs2428SumLe320
public import Proofs.ArtinGalois.ArtinGaloisNs1624ZmodEq282
public import Proofs.ArtinGalois.ArtinGaloisNs1624ArtinGaloisLePart2
public import Proofs.ArtinGalois.ArtinGaloisNs1624ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsLe1342
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.ArtinGalois.SchemesCurvesNs564MatrixLinearEq
public import Proofs.ArtinGalois.ArtinGaloisNs720ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs720CardLe50
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs230LogCardLe
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinGaloisNs572

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_806 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r₀ : ℕ) (v : ConvexMeasureNs1294 L) (f : ArtinGaloisNs950 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r₀ : ℝ) ≤ E.Z ^ 3 →
      (∀ τ j, f τ j ≤ m) → ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (E.convex_measure_ne_zero_lem_166 v) → (∀ τ j μ, E.convex_measure_ne_zero_lem_166 v τ j μ ≤ E.IsSubmoduleIffPred f τ j μ) →
      (∀ V, E.sumDef_312 f V ≤ r₀) → E.ArtinGaloisNs1166 m r₀ (E.Z ^ k)⁻¹ (E.convex_measure_ne_zero_lem_166 v) := by
  intro k
  obtain ⟨k₁, c₁, hA⟩ := artin_galois_le_lem_2 (L := L) k
  obtain ⟨c₂, hS⟩ := ArtinGaloisNs1624.artin_galois_le_lem_1852 hH (k₁ + 3)
  obtain ⟨k₄, c₄, hL⟩ := artin_galois_le_lem_1422 (L := L) (k₁ + 3)
  obtain ⟨h_step_hyp_20200, hC⟩ := artin_galois_le_lem_3648 hH k₄
  obtain ⟨c₆, combinatoricsGraphDef_90⟩ := ArtinGaloisNs3140.artin_galois_prop_lem_2050 (L := L)
  refine ⟨c₁ + c₂ + c₄ + h_step_hyp_20200 + c₆, fun E hE m r₀ v f hm1 h_mem_hyp_2948 hmn hr hf core_arithmetic_eq_lem_15176 hvf primeSpectrumIdealPrimeDef => ?_⟩
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : 0 < E.Z := by linarith
  have h_le_hyp_14548 : E.Z ^ 3 / 4 ≤ E.Z ^ 3 := by have := pow_pos h_diff_hyp 3; linarith
  have core_arithmetic_le_lem_6836 : ∀ V, E.ArtinGaloisNs1166 m r₀ (E.Z ^ (k₁ + 3))⁻¹ (E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V)) := by
    intro V
    have abs_eq_lem_1044 : ∀ τ j, ArtinGaloisNs1624.convexMeasureDef_220 E f V τ j ≤ m := fun τ j => (artin_galois_le_lem_1562 E f {V} τ j).trans (hf τ j)
    have hc0 : ∀ τ j, E.CoreArithmeticNs2718 ≤ j → ArtinGaloisNs1624.convexMeasureDef_220 E f V τ j = 0 := fun τ j hj => artin_galois_eq_zero_lem_682 E f {V} τ hj
    have h_le_hyp_7034 : (E.matrix_linear_eq_lem_60 (ArtinGaloisNs1624.convexMeasureDef_220 E f V) : ℝ) ≤ E.Z ^ 3 :=
      (ArtinGaloisNs1624.witt_subspace_le_lem_1034 E h_mem_hyp_2948 abs_eq_lem_1044).trans h_le_hyp_14548
    have hch := hC E (hE.mono (by omega)) m _ _ hm1 h_mem_hyp_2948 hmn h_le_hyp_7034 (ArtinGaloisNs1624.convex_measure_prop_lem_208 E abs_eq_lem_1044 hc0)
    have hr' : E.ArtinGaloisNs1166 m r₀ (E.Z ^ k₄)⁻¹ (E.IsSubmoduleIffPred (ArtinGaloisNs1624.convexMeasureDef_220 E f V)) :=
      hch.mono le_rfl (by rw [ArtinGaloisNs1624.convex_measure_eq_lem_550]; exact primeSpectrumIdealPrimeDef V) le_rfl
    have hon : ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V)) := by
      rw [← ArtinGaloisNs1624.convex_measure_eq_lem_4972]
      exact ArtinGaloisNs1624.convex_measure_prop_lem_848 E core_arithmetic_eq_lem_15176 _
    have hle : ∀ τ j μ, E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V) τ j μ ≤ E.IsSubmoduleIffPred (ArtinGaloisNs1624.convexMeasureDef_220 E f V) τ j μ := by
      intro τ j μ
      rw [← ArtinGaloisNs1624.convex_measure_eq_lem_4972]
      exact ArtinGaloisNs1624.convex_measure_le_lem_408 E hvf _ τ j μ
    exact hL E (hE.mono (by omega)) m r₀ _ _ hm1 h_mem_hyp_2948 hmn hon (ArtinGaloisNs1624.convex_measure_le_lem_3034 E abs_eq_lem_1044) hr hle hr'
  refine hA E (hE.mono (by omega)) m r₀ (E.convex_measure_ne_zero_lem_166 v) hm1 h_mem_hyp_2948 hmn core_arithmetic_eq_lem_15176 hr ?_
  intro h_step_hyp_59220 X H h_mvpoly_poly_ne_zero_hyp_8
  obtain ⟨hX, -, -⟩ := convex_measure_iff_lem_102.1 (show MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X H) from h_mvpoly_poly_ne_zero_hyp_8)
  have hX' := ArtinGaloisNs1624.artin_galois_prop_lem_2910 E hr X H h_mvpoly_poly_ne_zero_hyp_8
  have htf : (E.matrix_linear_eq_lem_60 f : ℝ) ≤ E.Z ^ 3 := (ArtinGaloisNs1624.witt_subspace_le_lem_1034 E h_mem_hyp_2948 hf).trans h_le_hyp_14548
  have hSt := ArtinGaloisNs1624.convex_measure_prop_lem_1070 E htf h_step_hyp_59220.1
  have h_step_hyp_14174 := combinatoricsGraphDef_90 E (hE.mono (by omega)) m (E.matrix_linear_eq_lem_60 f) E.top hm1 h_mem_hyp_2948 hmn htf hSt
  have h1 := hS E (hE.mono (by omega)) m E.top v f X hm1 h_mem_hyp_2948 hmn hf core_arithmetic_eq_lem_15176 hvf h_step_hyp_14174 hSt hX
  have h2 := hS E (hE.mono (by omega)) m E.top v f (E.artin_galois_prop_of_card_lem_82 r₀ X H) hm1 h_mem_hyp_2948 hmn hf core_arithmetic_eq_lem_15176 hvf h_step_hyp_14174 hSt hX'
  have hres := ArtinGaloisNs1624.convex_measure_eq_lem_7320 E hr X H
  have h3 : dist (core_arithmetic_prop_lem_1546 E.IsSumProdNeZeroPred fun V => E.core_arithmetic_le_lem_14 (E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V)) E.top X)
      (core_arithmetic_prop_lem_1546 E.IsSumProdNeZeroPred fun V => E.core_arithmetic_le_lem_14 (E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V)) E.top (E.artin_galois_prop_of_card_lem_82 r₀ X H)) ≤
        E.IsSumProdNeZeroPred.card * (E.Z ^ (k₁ + 3))⁻¹ := by
    refine (ArtinDedekindLSeries.CoreArithmeticNs2428.sum_le_lem_320 _ _ _).trans ?_
    calc ∑ V ∈ E.IsSumProdNeZeroPred, dist (E.core_arithmetic_le_lem_14 (E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V)) E.top X)
          (E.core_arithmetic_le_lem_14 (E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V)) E.top (E.artin_galois_prop_of_card_lem_82 r₀ X H))
        ≤ ∑ _V ∈ E.IsSumProdNeZeroPred, (E.Z ^ (k₁ + 3))⁻¹ := by
          refine Finset.sum_le_sum fun V _ => core_arithmetic_le_lem_6836 V E.top E.top X (E.artin_galois_prop_of_card_lem_82 r₀ X H) h_step_hyp_59220 h_step_hyp_59220 hX hX' ?_
          rw [CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 (fun o ho => ho (by rw [hres]))]
          have := E.sc.core_arithmetic_lt_lem_244
          positivity
      _ = E.IsSumProdNeZeroPred.card * (E.Z ^ (k₁ + 3))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := ArtinGaloisNs1624.card_le_lem_596 E
  have he : (E.Z ^ (k₁ + 3))⁻¹ = (E.Z ^ k₁)⁻¹ / E.Z ^ 3 := by
    rw [pow_add, mul_inv, div_eq_mul_inv]
  have hk : 0 < (E.Z ^ k₁)⁻¹ := by positivity
  have h_lt_hyp_2272 : 0 < E.Z ^ 3 := by positivity
  have hsum : (2 + (E.IsSumProdNeZeroPred.card : ℝ)) * (E.Z ^ (k₁ + 3))⁻¹ ≤ (E.Z ^ k₁)⁻¹ := by
    rw [he, ← mul_div_assoc, div_le_iff₀ h_lt_hyp_2272]
    have hZ2 : 2 + (E.IsSumProdNeZeroPred.card : ℝ) ≤ E.Z ^ 3 := by nlinarith
    nlinarith
  calc dist (E.core_arithmetic_le_lem_14 (E.convex_measure_ne_zero_lem_166 v) E.top X) (E.core_arithmetic_le_lem_14 (E.convex_measure_ne_zero_lem_166 v) E.top (E.artin_galois_prop_of_card_lem_82 r₀ X H))
      ≤ dist (E.core_arithmetic_le_lem_14 (E.convex_measure_ne_zero_lem_166 v) E.top X) (core_arithmetic_prop_lem_1546 E.IsSumProdNeZeroPred fun V => E.core_arithmetic_le_lem_14 (E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V)) E.top X) +
          dist (core_arithmetic_prop_lem_1546 E.IsSumProdNeZeroPred fun V => E.core_arithmetic_le_lem_14 (E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V)) E.top X)
            (core_arithmetic_prop_lem_1546 E.IsSumProdNeZeroPred fun V => E.core_arithmetic_le_lem_14 (E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V)) E.top (E.artin_galois_prop_of_card_lem_82 r₀ X H)) +
          dist (core_arithmetic_prop_lem_1546 E.IsSumProdNeZeroPred fun V => E.core_arithmetic_le_lem_14 (E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V)) E.top (E.artin_galois_prop_of_card_lem_82 r₀ X H))
            (E.core_arithmetic_le_lem_14 (E.convex_measure_ne_zero_lem_166 v) E.top (E.artin_galois_prop_of_card_lem_82 r₀ X H)) := dist_triangle4 _ _ _ _
    _ ≤ (E.Z ^ (k₁ + 3))⁻¹ + E.IsSumProdNeZeroPred.card * (E.Z ^ (k₁ + 3))⁻¹ + (E.Z ^ (k₁ + 3))⁻¹ := by
        rw [dist_comm _ (E.core_arithmetic_le_lem_14 (E.convex_measure_ne_zero_lem_166 v) E.top (E.artin_galois_prop_of_card_lem_82 r₀ X H))]
        gcongr
    _ = (2 + (E.IsSumProdNeZeroPred.card : ℝ)) * (E.Z ^ (k₁ + 3))⁻¹ := by ring
    _ ≤ (E.Z ^ k₁)⁻¹ := hsum

theorem card_le_lem_74 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₀ : ℕ) (f f' : ArtinGaloisNs950 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z →
      m ≤ E.sc.n → (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.IsArtinGaloisNeZeroPred16 f f' →
      ((E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ V, E.sumDef_312 f V ≤ r₀) → (∀ V, E.sumDef_312 f' V ≤ r₀) →
      (∀ i, ConvexMeasureNs1540 E.w E.sc m (q i)) → (∀ i, E.SchemesCurvesNs40 m r₀ (q i)) → E.IsArtinGaloisPropPred54 X →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => E.IsSubmoduleIffPred f) q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => E.IsSubmoduleIffPred f') q X)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₂, c₁, hM⟩ := card_le_lem_912 (L := L) κ (k + κ + 4)
  obtain ⟨c₂, hR⟩ := artin_galois_le_lem_806 hH k₂
  obtain ⟨c₃, hO⟩ := matrix_linear_eq_zero_lem_1342 hH κ (k + κ + 4)
  obtain ⟨c₄, h_step_hyp_58680⟩ := ArtinGaloisNs1624.matrix_linear_eq_lem_76 (L := L)
  obtain ⟨h_step_hyp_20200, combinatoricsGraphDef_90⟩ := ArtinGaloisNs3140.artin_galois_prop_lem_2050 (L := L)
  obtain ⟨c₆, hN⟩ := card_le_lem_698 (L := L)
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_step_hyp_20200 + c₆, fun E hE ι _ _ m r₀ f f' q _ X hι hm1 h_mem_hyp_2948 hmn hf hf' hap h_le_hyp_7034 primeSpectrumIdealPrimeDef hts'
    hadm h_step_hyp_57970 hX => ?_⟩
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_le_hyp_7490 : ((E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f' : ℕ) : ℝ) ≤ E.Z ^ 3 := h_le_hyp_7034
  set r₁ := min r₀ (E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f') with h_step_hyp_50804
  have hr₁ : (r₁ : ℝ) ≤ E.Z ^ 3 := le_trans (by exact_mod_cast min_le_right _ _) h_le_hyp_7490
  have h_step_hyp_23832 : ∀ i, E.SchemesCurvesNs40 m r₁ (q i) := fun i => artin_galois_le_lem_594 E (h_step_hyp_57970 i) (min_le_left _ _)
  have h_le_hyp_15078 : ∀ V, E.sumDef_312 f V ≤ r₁ := fun V =>
    le_min (primeSpectrumIdealPrimeDef V) ((artin_galois_le_lem_64 E f V).trans (Nat.le_add_right _ _))
  have h_le_hyp_10922 : ∀ V, E.sumDef_312 f' V ≤ r₁ := fun V =>
    le_min (hts' V) ((artin_galois_le_lem_64 E f' V).trans (Nat.le_add_left _ _))
  have h_mem_hyp_2456 : ∀ g : ArtinGaloisNs950 L, (∀ τ j, g τ j ≤ m) → (∀ V, E.sumDef_312 g V ≤ r₁) →
      E.ArtinGaloisNs1166 m r₁ (E.Z ^ k₂)⁻¹ (E.IsSubmoduleIffPred g) := by
    intro g hg hgs
    have h := hR E (hE.mono (by omega)) m r₁ (IsArtinGaloisLtPred18 g) g hm1 h_mem_hyp_2948 hmn hr₁ hg
      (by rw [sum_le_lem_316]; exact ArtinGaloisNs1624.convex_measure_le_lem_3034 E hg) (by rw [sum_le_lem_316]; exact fun _ _ _ => le_rfl) hgs
    rwa [sum_le_lem_316] at h
  obtain ⟨CombinatoricsGraphNs270, hXs, h_le_hyp_8424⟩ := h_step_hyp_58680 E (hE.mono (by omega)) m r₁ q X hr₁ h_step_hyp_23832 hX
  have h_step_hyp_38152 : ∀ i, MatrixLinearNs1134 (X i) := (convex_measure_iff_lem_316.1 hX).1
  have h_step_hyp_57858 : ∀ i, MatrixLinearNs1134 (CombinatoricsGraphNs270 i) := (convex_measure_iff_lem_316.1 hXs).1
  have hY : ∀ i, E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.top := fun i => (h_step_hyp_57970 i).1.trans (artin_galois_le_lem_1716 E (h_step_hyp_57970 i))
  have h_ne_hyp_300 : ∀ i : ι, E.SchemesCurvesNs40 m r₁ E.top := fun i => ArtinGaloisNs1624.convex_measure_prop_lem_1070 E hr₁ (hY i)
  have h_step_hyp_45212 : ∀ i : ι, E.SchemesCurvesNs40 m (E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f') E.top := fun i => ArtinGaloisNs1624.convex_measure_prop_lem_1070 E h_le_hyp_7490 (hY i)
  have h_ne_hyp_24 : ∀ i : ι, ConvexMeasureNs1540 E.w E.sc m E.top := fun i =>
    combinatoricsGraphDef_90 E (hE.mono (by omega)) m r₁ E.top hm1 h_mem_hyp_2948 hmn hr₁ (h_ne_hyp_300 i)
  have hpr : ∀ i, card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r₁ (X i) o ≠ E.tensor_liouville_le_lem_2 r₁ (CombinatoricsGraphNs270 i) o) ≤ E.sc.τ / 8 := by
    intro i
    have := E.sc.core_arithmetic_lt_lem_244
    refine le_trans (le_of_eq ?_) ((h_le_hyp_8424 i).trans (by linarith))
    exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun o => ne_comm
  have matrix_linear_mem_of_ideal_lem_42 : ∀ g : ArtinGaloisNs950 L, (∀ τ j, g τ j ≤ m) → (∀ V, E.sumDef_312 g V ≤ r₁) →
      dist (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => E.IsSubmoduleIffPred g) q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => E.IsSubmoduleIffPred g) (fun _ => E.top) CombinatoricsGraphNs270)) ≤
        (E.Z ^ (k + κ + 4))⁻¹ := fun g hg hgs =>
    hM E (hE.mono (by omega)) m r₁ (fun _ => E.IsSubmoduleIffPred g) q (fun _ => E.top) X CombinatoricsGraphNs270 hι
      (fun i => ⟨hm1, hmn, h_mem_hyp_2948, ArtinGaloisNs1624.convex_measure_le_lem_3034 E hg, hadm i⟩)
      (fun i => ⟨hm1, hmn, h_mem_hyp_2948, ArtinGaloisNs1624.convex_measure_le_lem_3034 E hg, h_ne_hyp_24 i⟩) (fun _ => h_mem_hyp_2456 g hg hgs) h_step_hyp_23832 h_ne_hyp_300 hX hXs hpr
  have core_arithmetic_eq_lem_3242 := matrix_linear_mem_of_ideal_lem_42 f hf h_le_hyp_15078
  have has_deriv_eq_lem_62 := matrix_linear_mem_of_ideal_lem_42 f' hf' h_le_hyp_10922
  have ho := hO E (hE.mono (by omega)) m f f' (fun _ => E.top) CombinatoricsGraphNs270 hι hm1 h_mem_hyp_2948 hmn hf hf' hap h_le_hyp_7034 h_ne_hyp_24 h_step_hyp_45212 hXs
  have hn1 := hN E (hE.mono (by omega)) m (fun _ => E.IsSubmoduleIffPred f) q X
    (fun i => ⟨hm1, hmn, h_mem_hyp_2948, ArtinGaloisNs1624.convex_measure_le_lem_3034 E hf, hadm i⟩) h_step_hyp_38152
  have hn2 := hN E (hE.mono (by omega)) m (fun _ => E.IsSubmoduleIffPred f') (fun _ => E.top) CombinatoricsGraphNs270
    (fun i => ⟨hm1, hmn, h_mem_hyp_2948, ArtinGaloisNs1624.convex_measure_le_lem_3034 E hf', h_ne_hyp_24 i⟩) h_step_hyp_57858
  exact artin_galois_le_lem_2734 E hι _ _ _ _ core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62 hn1 hn2 ho

theorem matrix_card_le_lem_36 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r₀ : ℕ) (f f' : ArtinGaloisNs950 L) (a c : Option μ → ConvexMeasureNs884 L)
      (G : Matrix (Option μ) (Option μ) ℤ) (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (W : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q' i)), G = 1 ∨ G = IsMatrixNePred2 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.IsArtinGaloisNeZeroPred16 f f' →
      ((E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ V, E.sumDef_312 f V ≤ r₀) → (∀ V, E.sumDef_312 f' V ≤ r₀) →
      (∀ i, E.ArtinGaloisNs1154 m (a i) (q i)) → (∀ i, E.ArtinGaloisNs1154 m (c i) (q' i)) →
      (∀ i τ j μ', a i τ j μ' ≤ E.IsSubmoduleIffPred f τ j μ') → (∀ i τ j μ', c i τ j μ' ≤ E.IsSubmoduleIffPred f' τ j μ') →
      (∀ i, E.SchemesCurvesNs40 m r₀ (q i)) → (∀ i, E.SchemesCurvesNs40 m r₀ (q' i)) → E.IsArtinGaloisPropPred54 X → E.IsArtinGaloisPropPred54 W →
      (∀ i, card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r₀ (W i) ω ≠ E.matrixDef_884 G r₀ X i ω) ≤ E.sc.τ / 16) →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 a q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₂, c₁, hM⟩ := card_le_lem_912 (L := L) κ (k + κ + 4)
  obtain ⟨k₃, c₂, h_step_hyp_41426⟩ := artin_galois_le_lem_1422 (L := L) k₂
  obtain ⟨c₃, hR⟩ := artin_galois_le_lem_806 hH k₃
  obtain ⟨c₄, hO⟩ := matrix_card_le_lem_26 hH κ (k + κ + 4)
  obtain ⟨h_step_hyp_20200, h_step_hyp_58680⟩ := ArtinGaloisNs1624.matrix_linear_eq_lem_76 (L := L)
  obtain ⟨c₆, combinatoricsGraphDef_90⟩ := ArtinGaloisNs3140.artin_galois_prop_lem_2050 (L := L)
  obtain ⟨h_le_hyp_1694, hN⟩ := card_le_lem_698 (L := L)
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_step_hyp_20200 + c₆ + h_le_hyp_1694, fun E hE μ _ _ m r₀ f f' a c G q q' _ _ X W hG hι hm1 h_mem_hyp_2948 hmn hf hf'
    hap h_le_hyp_7034 primeSpectrumIdealPrimeDef hts' hFa hFc hale hcle h_step_hyp_57970 h_step_hyp_47326 hX hW hres => ?_⟩
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_le_hyp_7490 : ((E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f' : ℕ) : ℝ) ≤ E.Z ^ 3 := h_le_hyp_7034
  set r₁ := min r₀ (E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f') with h_step_hyp_50804
  have hr₁ : (r₁ : ℝ) ≤ E.Z ^ 3 := le_trans (by exact_mod_cast min_le_right _ _) h_le_hyp_7490
  have h_step_hyp_23832 : ∀ i, E.SchemesCurvesNs40 m r₁ (q i) := fun i => artin_galois_le_lem_594 E (h_step_hyp_57970 i) (min_le_left _ _)
  have h_step_hyp_9582 : ∀ i, E.SchemesCurvesNs40 m r₁ (q' i) := fun i => artin_galois_le_lem_594 E (h_step_hyp_47326 i) (min_le_left _ _)
  have h_le_hyp_15078 : ∀ V, E.sumDef_312 f V ≤ r₁ := fun V =>
    le_min (primeSpectrumIdealPrimeDef V) ((artin_galois_le_lem_64 E f V).trans (Nat.le_add_right _ _))
  have h_le_hyp_10922 : ∀ V, E.sumDef_312 f' V ≤ r₁ := fun V =>
    le_min (hts' V) ((artin_galois_le_lem_64 E f' V).trans (Nat.le_add_left _ _))
  have h_mem_hyp_2456 : ∀ g : ArtinGaloisNs950 L, (∀ τ j, g τ j ≤ m) → (∀ V, E.sumDef_312 g V ≤ r₁) →
      ∀ b : ConvexMeasureNs884 L, ConvexMeasureNs884.ArtinGaloisNs2186 E.g m b → (∀ τ j μ', b τ j μ' ≤ E.IsSubmoduleIffPred g τ j μ') → E.ArtinGaloisNs1166 m r₁ (E.Z ^ k₂)⁻¹ b := by
    intro g hg hgs b hb hbg
    have h := hR E (hE.mono (by omega)) m r₁ (IsArtinGaloisLtPred18 g) g hm1 h_mem_hyp_2948 hmn hr₁ hg
      (by rw [sum_le_lem_316]; exact ArtinGaloisNs1624.convex_measure_le_lem_3034 E hg) (by rw [sum_le_lem_316]; exact fun _ _ _ => le_rfl) hgs
    rw [sum_le_lem_316] at h
    exact h_step_hyp_41426 E (hE.mono (by omega)) m r₁ b (E.IsSubmoduleIffPred g) hm1 h_mem_hyp_2948 hmn hb (ArtinGaloisNs1624.convex_measure_le_lem_3034 E hg) hr₁ hbg h
  obtain ⟨CombinatoricsGraphNs270, hXs, h_le_hyp_8424⟩ := h_step_hyp_58680 E (hE.mono (by omega)) m r₁ q X hr₁ h_step_hyp_23832 hX
  obtain ⟨hWs, h_eq_hyp_6030⟩ := ArtinGaloisNs1624.sum_le_of_matrix_lem_4 E G CombinatoricsGraphNs270 hG hXs
  set MatrixLinearNs2862 : Option μ → towerBound → convexMeasureDef_696 E.w.D E.top := fun i ω => ∑ j, G i j • CombinatoricsGraphNs270 j ω with h_step_hyp_16770
  have h_step_hyp_38152 : ∀ i, MatrixLinearNs1134 (X i) := (convex_measure_iff_lem_316.1 hX).1
  have h_step_hyp_51274 : ∀ i, MatrixLinearNs1134 (MatrixLinearNs2862 i) := (convex_measure_iff_lem_316.1 hWs).1
  have hY : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.top := (h_step_hyp_57970 none).1.trans (artin_galois_le_lem_1716 E (h_step_hyp_57970 none))
  have h_ne_hyp_300 : E.SchemesCurvesNs40 m r₁ E.top := ArtinGaloisNs1624.convex_measure_prop_lem_1070 E hr₁ hY
  have h_step_hyp_45212 : E.SchemesCurvesNs40 m (E.matrix_linear_eq_lem_60 f + E.matrix_linear_eq_lem_60 f') E.top := ArtinGaloisNs1624.convex_measure_prop_lem_1070 E h_le_hyp_7490 hY
  have h_ne_hyp_24 : ConvexMeasureNs1540 E.w E.sc m E.top := combinatoricsGraphDef_90 E (hE.mono (by omega)) m r₁ E.top hm1 h_mem_hyp_2948 hmn hr₁ h_ne_hyp_300
  have hτ := E.sc.core_arithmetic_lt_lem_244
  have h_step_hyp_37514 : ∀ i, card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r₁ (X i) o ≠ E.tensor_liouville_le_lem_2 r₁ (CombinatoricsGraphNs270 i) o) ≤ E.sc.τ / 32 := fun i =>
    le_trans (le_of_eq (CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun o => ne_comm)) (h_le_hyp_8424 i)
  have h_step_hyp_55754 : ∀ i, card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r₁ (W i) o ≠ E.tensor_liouville_le_lem_2 r₁ (MatrixLinearNs2862 i) o) ≤ E.sc.τ / 8 := by
    intro i
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r₁ (W i) o ≠ E.matrixDef_884 G r₁ X i o) ≤ E.sc.τ / 16 :=
      le_trans (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 fun o ho h' =>
        ho (artin_galois_eq_of_matrix_lem_88 E G (r := r₀) (r' := r₁) (min_le_left _ _) (W i) X i o h')) (hres i)
    have h_eq_hyp_8270 : card_abs_prod_le_lem (fun o => E.matrixDef_884 G r₁ X i o ≠ E.matrixDef_884 G r₁ CombinatoricsGraphNs270 i o) ≤ E.sc.τ / 16 := by
      refine le_trans (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_le_lem_1206 (B := fun o => E.tensor_liouville_le_lem_2 r₁ (X i) o ≠ E.tensor_liouville_le_lem_2 r₁ (CombinatoricsGraphNs270 i) o)
        (C := fun o => E.tensor_liouville_le_lem_2 r₁ (X none) o ≠ E.tensor_liouville_le_lem_2 r₁ (CombinatoricsGraphNs270 none) o) fun o h1 h2 => ?_) ?_
      · push_neg at h1 h2
        refine not_not.2 (artin_galois_eq_of_matrix_lem_86 E G r₁ X CombinatoricsGraphNs270 i o fun j hj => ?_)
        rcases core_arithmetic_eq_lem_13464 hG i j hj with rfl | rfl
        · exact h1
        · exact h2
      · linarith [h_step_hyp_37514 i, h_step_hyp_37514 none]
    have hWr : ∀ o, E.tensor_liouville_le_lem_2 r₁ (MatrixLinearNs2862 i) o = E.matrixDef_884 G r₁ CombinatoricsGraphNs270 i o := fun o => by rw [h_eq_hyp_6030 r₁ hr₁ i]
    refine le_trans (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_le_lem_1206
      (B := fun o => E.tensor_liouville_le_lem_2 r₁ (W i) o ≠ E.matrixDef_884 G r₁ X i o)
      (C := fun o => E.matrixDef_884 G r₁ X i o ≠ E.matrixDef_884 G r₁ CombinatoricsGraphNs270 i o) fun o h1 h2 => ?_) ?_
    · push_neg at h1 h2
      push_neg
      rw [hWr o, h1, h2]
    · linarith
  have h_step_hyp_32008 : ∀ i, E.ArtinGaloisNs1154 m (a i) E.top := fun i => ⟨hm1, hmn, h_mem_hyp_2948, (hFa i).2.2.2.1, h_ne_hyp_24⟩
  have h_step_hyp_58694 : ∀ i, E.ArtinGaloisNs1154 m (c i) E.top := fun i => ⟨hm1, hmn, h_mem_hyp_2948, (hFc i).2.2.2.1, h_ne_hyp_24⟩
  have core_arithmetic_eq_lem_3242 := hM E (hE.mono (by omega)) m r₁ a q (fun _ => E.top) X CombinatoricsGraphNs270 hι hFa h_step_hyp_32008
    (fun i => h_mem_hyp_2456 f hf h_le_hyp_15078 (a i) (hFa i).2.2.2.1 (hale i)) h_step_hyp_23832 (fun _ => h_ne_hyp_300) hX hXs
    (fun i => le_trans (le_of_eq (CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun o => Iff.rfl)) ((h_step_hyp_37514 i).trans (by linarith)))
  have has_deriv_eq_lem_62 := hM E (hE.mono (by omega)) m r₁ c q' (fun _ => E.top) W MatrixLinearNs2862 hι hFc h_step_hyp_58694
    (fun i => h_mem_hyp_2456 f' hf' h_le_hyp_10922 (c i) (hFc i).2.2.2.1 (hcle i)) h_step_hyp_9582 (fun _ => h_ne_hyp_300) hW hWs h_step_hyp_55754
  have ho := hO E (hE.mono (by omega)) m f f' a c G (fun _ => E.top) (fun _ => E.top) CombinatoricsGraphNs270 MatrixLinearNs2862 hG hι hm1 h_mem_hyp_2948 hmn hf hf'
    hap h_le_hyp_7034 h_step_hyp_32008 h_step_hyp_58694 hale hcle (fun _ => h_step_hyp_45212) (fun _ => h_step_hyp_45212) hXs hWs (fun i => by
      rw [CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 fun o h' => h' (by rw [h_eq_hyp_6030 _ h_le_hyp_7490 i])]
      positivity)
  have hn1 := hN E (hE.mono (by omega)) m a q X hFa h_step_hyp_38152
  have hn2 := hN E (hE.mono (by omega)) m c (fun _ => E.top) MatrixLinearNs2862 h_step_hyp_58694 h_step_hyp_51274
  exact artin_galois_le_lem_2734 E hι _ _ _ _ core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62 hn1 hn2 ho

theorem artin_galois_eq_zero_lem_842 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r₀ q : ℕ) [NeZero q] (v : ConvexMeasureNs1294 L) (f : ArtinGaloisNs950 L) (X : towerBound → convexMeasureDef_696 E.w.D q) (n : E.S.X), 1 ≤ m →
      (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r₀ : ℝ) ≤ E.Z ^ 3 → (∀ τ j, f τ j ≤ m) → ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (E.convex_measure_ne_zero_lem_166 v) →
      (∀ τ j μ, E.convex_measure_ne_zero_lem_166 v τ j μ ≤ E.IsSubmoduleIffPred f τ j μ) → (∀ V, E.sumDef_312 f V ≤ r₀) → ConvexMeasureNs1540 E.w E.sc m q →
      E.SchemesCurvesNs40 m r₀ q → MatrixLinearNs1134 X → E.S.convex_measure_eq_lem_7024 n = 0 → dist n Chain2.o ≤ E.A * E.Z ^ 2 →
      ∑ V ∈ E.IsSumProdNeZeroPred, E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V)) q X) n - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 v) q X) n := by
  classical
  intro k
  obtain ⟨k', c₁, hG⟩ := ArtinGaloisNs1624.artin_galois_eq_zero_lem_492 (L := L) (k + 3)
  obtain ⟨c₂, hO⟩ := matrix_card_le_lem_36 hH 0 k'
  refine ⟨c₁ + c₂ + k + 8, fun E hE m r₀ q _ v f X n hm1 h_mem_hyp_2948 hmn hr hf core_arithmetic_eq_lem_15176 hvf primeSpectrumIdealPrimeDef hadm h_step_hyp_57970 hX hn hdn => ?_⟩
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : 0 < E.Z := by linarith
  have hcR : k + 8 ≤ E.matrixDef_284 := le_trans (by omega) hE.1
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega : c₁ + c₂ + k + 8 ≠ 0)) hE.2.1
  have hβ : E.sc.T ^ E.matrixDef_284 ≤ E.g.β := E.exp_eventually_lem_18.1.2.2.2.1
  have h_le_hyp_2972 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) hβ
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  set δ := E.g.β * (E.Z ^ (k + 3))⁻¹ with hδ
  have polynomial_rings_eq_lem_496 : E.S.b 0 n = 0 := by
    have h := E.S.norm_iff_lem.convex_measure_eq_lem_1024 (0 : ℝ≥0) 0 (0 : E.w.W.M.F) n
    rw [FilteredRingGrading.convex_measure_eq_lem_2798, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22] at h
    simpa using h
  have h_le_hyp_14548 : E.Z ^ 3 / 4 ≤ E.Z ^ 3 / 2 := by have := pow_pos h_diff_hyp 3; linarith
  have step : ∀ (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (V : (L ≃ₐ[ℚ] L) × ℕ), V ∉ A →
      E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (ArtinGaloisNs1624.convexMeasureDef_392 E v A)) q X) n +
          E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V)) q X) n - 2 * δ ≤
        E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (ArtinGaloisNs1624.convexMeasureDef_392 E v (insert V A))) q X) n := by
    intro A V hV
    have h_step_hyp_25806 : ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V)) := by
      rw [← ArtinGaloisNs1624.convex_measure_eq_lem_4972]; exact ArtinGaloisNs1624.convex_measure_prop_lem_848 E core_arithmetic_eq_lem_15176 _
    have h_step_hyp_27990 : ∀ τ j μ', E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V) τ j μ' ≤ E.IsSubmoduleIffPred (ArtinGaloisNs1624.convexMeasureDef_220 E f V) τ j μ' :=
      fun τ j μ' => by
        rw [← ArtinGaloisNs1624.convex_measure_eq_lem_4972]; exact ArtinGaloisNs1624.convex_measure_le_lem_408 E hvf {V} τ j μ'
    have h_step_hyp_56024 : ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (E.convex_measure_ne_zero_lem_166 (ArtinGaloisNs1624.convexMeasureDef_392 E v A) + E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V)) := by
      rw [← ArtinGaloisNs1624.convex_measure_eq_lem_5816 E v hV]; exact ArtinGaloisNs1624.convex_measure_prop_lem_848 E core_arithmetic_eq_lem_15176 _
    rw [ArtinGaloisNs1624.convex_measure_eq_lem_5816 E v hV]
    set a := E.convex_measure_ne_zero_lem_166 (ArtinGaloisNs1624.convexMeasureDef_392 E v A)
    set b := E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V)
    have h_step_hyp_34506 : ConvexMeasureNs884.ArtinGaloisNs2186 E.g m a := ArtinGaloisNs1624.convex_measure_prop_lem_848 E core_arithmetic_eq_lem_15176 A
    have h_step_hyp_45144 : ConvexMeasureNs884.ArtinGaloisNs2186 E.g m b := h_step_hyp_25806
    have hFa : E.ArtinGaloisNs1154 m a q := ⟨hm1, hmn, h_mem_hyp_2948, h_step_hyp_34506, hadm⟩
    have h_step_hyp_11026 : E.ArtinGaloisNs1154 m b q := ⟨hm1, hmn, h_mem_hyp_2948, h_step_hyp_45144, hadm⟩
    have h_le_hyp_14552 : ∀ τ j, ArtinGaloisNs1624.IsConvexMeasureLtPred22 E f A τ j ≤ m := fun τ j => (artin_galois_le_lem_1562 E f A τ j).trans (hf τ j)
    have h_supp_subset_hyp_12 : ∀ τ j, ArtinGaloisNs1624.convexMeasureDef_220 E f V τ j ≤ m := fun τ j => (artin_galois_le_lem_1562 E f {V} τ j).trans (hf τ j)
    have htA := ArtinGaloisNs1624.witt_subspace_le_lem_1034 E h_mem_hyp_2948 h_le_hyp_14552
    have htV := ArtinGaloisNs1624.witt_subspace_le_lem_1034 E h_mem_hyp_2948 h_supp_subset_hyp_12
    have h_le_hyp_7034 : ((E.matrix_linear_eq_lem_60 (ArtinGaloisNs1624.IsConvexMeasureLtPred22 E f A) + E.matrix_linear_eq_lem_60 (ArtinGaloisNs1624.convexMeasureDef_220 E f V) : ℕ) : ℝ) ≤ E.Z ^ 3 := by
      push_cast; linarith
    have h_step_hyp_40036 : ∀ W, E.sumDef_312 (ArtinGaloisNs1624.IsConvexMeasureLtPred22 E f A) W ≤ r₀ := fun W =>
      le_trans (Finset.sum_le_sum fun x _ => artin_galois_le_lem_1562 E f A x.1 x.2) (primeSpectrumIdealPrimeDef W)
    have h_step_hyp_3706 : ∀ W, E.sumDef_312 (ArtinGaloisNs1624.convexMeasureDef_220 E f V) W ≤ r₀ := fun W =>
      le_trans (Finset.sum_le_sum fun x _ => artin_galois_le_lem_1562 E f {V} x.1 x.2) (primeSpectrumIdealPrimeDef W)
    have matrix_eq_zero_lem_168 : E.IsArtinGaloisPropPred54 (fun _ : Option Empty => X) := by
      let e : convexMeasureDef_696 E.w.D q ≃ (Option Empty → convexMeasureDef_696 E.w.D q) :=
        { toFun := fun x _ => x, invFun := fun g => g none, left_inv := fun _ => rfl,
          right_inv := fun g => funext fun i => by cases i with | none => rfl | some e => exact e.elim }
      exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX e
    have hs : ∀ c : ConvexMeasureNs884 L, E.artinGaloisDef_332 (fun _ : Option Empty => c) (fun _ => q) (fun _ => X) = E.ℛ.matrix_linear_exists_lem_470 c q X := by
      intro c
      simp [artinGaloisDef_332, core_arithmetic_prop_lem_1546]
    have h_eq_hyp_5628 := hO E (hE.mono (by omega)) (μ := Empty) m r₀ (ArtinGaloisNs1624.IsConvexMeasureLtPred22 E f A) (ArtinGaloisNs1624.convexMeasureDef_220 E f V)
      (fun _ => a) (fun _ => b) 1 (fun _ => q) (fun _ => q) (fun _ => X) (fun _ => X) (Or.inl rfl) (by simp)
      hm1 h_mem_hyp_2948 hmn h_le_hyp_14552 h_supp_subset_hyp_12 (ArtinGaloisNs1624.convex_measure_prop_lem_610 E f f hV) h_le_hyp_7034 h_step_hyp_40036 h_step_hyp_3706 (fun _ => hFa) (fun _ => h_step_hyp_11026)
      (fun _ => ArtinGaloisNs1624.convex_measure_le_lem_408 E hvf A)
      (fun _ => h_step_hyp_27990)
      (fun _ => h_step_hyp_57970) (fun _ => h_step_hyp_57970) matrix_eq_zero_lem_168 matrix_eq_zero_lem_168 (fun i => by
        rw [CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 fun ω h' => h' (artin_galois_eq_lem_6960 E r₀ X i ω).symm]
        have := E.sc.core_arithmetic_lt_lem_244
        positivity)
    rw [hs, hs] at h_eq_hyp_5628
    have h_eq_hyp_1620 := hG E (hE.mono (by omega)) m q a b X n hFa h_step_hyp_11026 hX
      (ArtinGaloisNs1624.artin_galois_eq_zero_lem_102 E m v hV) h_eq_hyp_5628 hn hdn
    have h_step_hyp_22192 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a := ⟨hm1, hmn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h_step_hyp_34506⟩
    have h_step_hyp_27086 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m b := ⟨hm1, hmn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h_step_hyp_45144⟩
    have h_step_hyp_32428 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (a + b) := by
      exact ⟨hm1, hmn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h_step_hyp_56024⟩
    have hd := ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_le_lem_3156 E.ℛ (by omega) h_step_hyp_22192 h_step_hyp_27086 h_step_hyp_32428 hadm hX
    have hlip := AnalyticZeroFree.CoreArithmeticNs884.abs_le_lem_664 E.S.norm_iff_lem (E.ℛ.matrix_linear_exists_lem_470 (a + b) q X)
      (E.ℛ.matrix_linear_exists_lem_470 a q X ⊞₂ E.ℛ.matrix_linear_exists_lem_470 b q X) hn
    have h_mem_hyp_3636 : dist (E.ℛ.matrix_linear_exists_lem_470 (a + b) q X).matrix_linear_eq_lem_3254 (E.ℛ.matrix_linear_exists_lem_470 a q X ⊞₂ E.ℛ.matrix_linear_exists_lem_470 b q X).matrix_linear_eq_lem_3254 ≤ E.sc.e * E.sc.T ^ 2 :=
      le_trans (PlacedTensorLiouville.FilteredRingGrading.abs_le_lem_1176 E.S.norm_iff_lem.convex_measure_eq_lem_1214 _ _) hd
    have h_le_hyp_11326 : dist n Chain2.o ≤ E.g.β * E.Z ^ 3 := by
      rw [hA] at hdn; calc dist n Chain2.o ≤ E.g.β * E.Z * E.Z ^ 2 := hdn
        _ = E.g.β * E.Z ^ 3 := by ring
    have h_step_hyp_47216 : E.sc.e * E.sc.T ^ 2 * (E.g.β * E.Z ^ 3) ≤ δ := artin_galois_le_lem_58 E k hcR hZT
    have h_eq_hyp_7488 : |E.S.b (E.ℛ.matrix_linear_exists_lem_470 (a + b) q X) n - E.S.b (E.ℛ.matrix_linear_exists_lem_470 a q X ⊞₂ E.ℛ.matrix_linear_exists_lem_470 b q X) n| ≤
        dist (E.ℛ.matrix_linear_exists_lem_470 (a + b) q X).matrix_linear_eq_lem_3254 (E.ℛ.matrix_linear_exists_lem_470 a q X ⊞₂ E.ℛ.matrix_linear_exists_lem_470 b q X).matrix_linear_eq_lem_3254 * dist n Chain2.o := hlip
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : E.S.b (E.ℛ.matrix_linear_exists_lem_470 a q X ⊞₂ E.ℛ.matrix_linear_exists_lem_470 b q X) n - δ ≤ E.S.b (E.ℛ.matrix_linear_exists_lem_470 (a + b) q X) n := by
      have h1 := (abs_le.1 h_eq_hyp_7488).1
      have h2 : dist (E.ℛ.matrix_linear_exists_lem_470 (a + b) q X).matrix_linear_eq_lem_3254 (E.ℛ.matrix_linear_exists_lem_470 a q X ⊞₂ E.ℛ.matrix_linear_exists_lem_470 b q X).matrix_linear_eq_lem_3254 * dist n Chain2.o ≤ δ :=
        le_trans (mul_le_mul h_mem_hyp_3636 h_le_hyp_11326 dist_nonneg (mul_nonneg E.sc.polynomial_rings_lt_lem_40.le (by positivity))) h_step_hyp_47216
      linarith
    linarith
  have key : ∀ A : Finset ((L ≃ₐ[ℚ] L) × ℕ),
      ∑ V ∈ A, E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V)) q X) n - A.card * (2 * δ) ≤
        E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (ArtinGaloisNs1624.convexMeasureDef_392 E v A)) q X) n := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      have h0 : E.convex_measure_ne_zero_lem_166 (ArtinGaloisNs1624.convexMeasureDef_392 E v ∅) = 0 := by
        funext τ k μ
        simp [convex_measure_ne_zero_lem_166, ArtinGaloisNs1624.convexMeasureDef_392]
      rw [h0, E.ℛ.zero, polynomial_rings_eq_lem_496]
      simp
    | insert V A hV ih =>
      rw [Finset.sum_insert hV, Finset.card_insert_of_notMem hV]
      have := step A V hV
      push_cast
      linarith
  have hk := key E.IsSumProdNeZeroPred
  rw [ArtinGaloisNs1624.convex_measure_eq_lem_5770] at hk
  have hfin : (E.IsSumProdNeZeroPred.card : ℝ) * (2 * δ) ≤ E.g.β * (E.Z ^ k)⁻¹ := card_le_lem_332 E k h_le_hyp_2972
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564

end

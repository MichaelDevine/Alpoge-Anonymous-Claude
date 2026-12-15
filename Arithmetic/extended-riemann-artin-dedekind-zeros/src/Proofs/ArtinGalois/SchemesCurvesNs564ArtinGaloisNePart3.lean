module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ArtinGalois.ArtinGaloisNs2950ArtinGalois1966
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart14
public import Proofs.ArtinGalois.SchemesCurvesNs564ZmodEq510
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEqPart5
public import Proofs.ArtinGalois.SchemesCurvesNs564CardLe384
public import Proofs.ArtinGalois.SchemesCurvesNs564CardLe656
public import Proofs.ArtinGalois.SchemesCurvesNs564MatrixCardLePart2
public import Proofs.ArtinGalois.SchemesCurvesNs564ConvexMeasure1222
public import Proofs.ArtinGalois.SchemesCurvesNs564Transfer

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs286

private theorem artin_galois_ne_lem_152 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] (x y : X) : tensorLiouvilleDef_126 x y = tensorLiouvilleDef_126 y x := by
  simp only [tensorLiouvilleDef_126, dist_comm]
  ring

private theorem artin_galois_ne_lem_68 {α : Type*} (A B : towerBound → α) :
    card_abs_prod_le_lem (fun ω => A ω ≠ B ω) = card_abs_prod_le_lem (fun ω => B ω ≠ A ω) := by
  congr 1
  funext ω
  exact propext ne_comm

private theorem artin_galois_ne_lem_146 {α : Type*} (A B C : towerBound → α) :
    card_abs_prod_le_lem (fun ω => A ω ≠ C ω) ≤ card_abs_prod_le_lem (fun ω => A ω ≠ B ω) + card_abs_prod_le_lem (fun ω => B ω ≠ C ω) := by
  unfold card_abs_prod_le_lem
  calc CoreArithmeticInjNs2.real {ω | A ω ≠ C ω} ≤ CoreArithmeticInjNs2.real ({ω | A ω ≠ B ω} ∪ {ω | B ω ≠ C ω}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro ω hω
        by_contra h'
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h'
        exact hω (h'.1.trans h'.2)
    _ ≤ _ := measureReal_union_le _ _

private theorem sum_ne_of_matrix_lem (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {q q' : ι → ℕ} (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (X' : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q' i)) (i : ι) :
    card_abs_prod_le_lem (fun ω => E.matrixDef_884 G r X i ω ≠ E.matrixDef_884 G r X' i ω) ≤
      ∑ l, card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r (X l) ω ≠ E.tensor_liouville_le_lem_2 r (X' l) ω) := by
  unfold card_abs_prod_le_lem
  calc CoreArithmeticInjNs2.real {ω | E.matrixDef_884 G r X i ω ≠ E.matrixDef_884 G r X' i ω} ≤
        CoreArithmeticInjNs2.real (⋃ l ∈ (Finset.univ : Finset ι), {ω | E.tensor_liouville_le_lem_2 r (X l) ω ≠ E.tensor_liouville_le_lem_2 r (X' l) ω}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro ω hω
        simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_univ, exists_prop, true_and]
        by_contra h'
        push_neg at h'
        apply hω
        simp only [SchemesCurvesNs564.matrixDef_884]
        exact Finset.sum_congr rfl fun l _ => by rw [h' l]
    _ ≤ _ := measureReal_biUnion_finset_le _ _


theorem matrix_card_eq_zero_lem_4 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → ConvexMeasureNs884 L) (s : ConvexMeasureNs884 L) (G : Matrix ι ι ℤ)
      (q q' q'' : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (W : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q' i)) (W' : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q'' i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.ArtinGaloisNs1154 m (a i) (q i)) → (∀ i, E.ArtinGaloisNs1154 m s (q i)) → (∀ i, E.ArtinGaloisNs1154 m (c i) (q' i)) →
      (∀ i, E.ArtinGaloisNs1154 m (c i) (q'' i)) → (∀ i τ j μ, a i τ j μ ≤ s τ j μ) →
      (∀ i, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (a i)) → E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s → (∀ i, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.SchemesCurvesNs40 m r (q i)) → (∀ i, E.SchemesCurvesNs40 m r (q' i)) → (∀ i, E.SchemesCurvesNs40 m r (q'' i)) →
      E.IsArtinGaloisPropPred54 X → E.IsArtinGaloisPropPred54 W → E.IsArtinGaloisPropPred54 W' →
      (∀ i, card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r (W i) ω ≠ E.matrixDef_884 G r X i ω) ≤ E.sc.τ / 16) →
      (∀ i, card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r (W' i) ω ≠ E.matrixDef_884 G r X i ω) ≤ E.sc.τ / 16) →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 a q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W)) ≤
        tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q'' W')) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨cS, hS⟩ := ArtinGaloisNs2074.coreArithmeticDef_60 (L := L)
  obtain ⟨cF, hF⟩ := ArtinGaloisNs2074.artin_galois_le_lem_528 (L := L)
  obtain ⟨h_step_hyp_38840, h_step_hyp_39358⟩ := ArtinGaloisNs2074.disjoint_exists_lem_62 (L := L) κ
  obtain ⟨polynomial_rings_eq_lem_3802, coreArithmeticDef_2748, hA⟩ := ArtinGaloisNs2074.card_le_lem_384 (L := L) κ (k + 4)
  obtain ⟨h_step_hyp_562, h_eq_hyp_9522⟩ := ArtinGaloisNs2074.card_le_lem_656 (L := L) κ (k + 4 + κ + 1)
  obtain ⟨IsTensorLiouvilleLePred, hK⟩ := ArtinGaloisNs2074.matrix_card_le_lem_16 (L := L) κ (k + 4)
  obtain ⟨h_step_hyp_35286, hSt⟩ := ArtinGaloisNs2074.matrix_card_le_lem_8 (L := L) κ (k + 4)
  obtain ⟨matrix_exists_lem_38, convexMeasureDef_830, hT⟩ := ArtinGaloisNs2074.transfer (L := L) κ (k + 4)
  obtain ⟨linear_recurrence_eq_lem_486, c1, hR1⟩ := card_le_lem_912 (L := L) κ (k + 4 + κ + 1)
  obtain ⟨linear_recurrence_eq_lem_500, c2, h_le_hyp_668⟩ := card_le_lem_912 (L := L) κ (k + 5 + κ + 1)
  obtain ⟨linear_recurrence_eq_lem_320, matrix_linear_eq_lem_12938, h_le_hyp_13582⟩ := card_le_lem_912 (L := L) κ (k + 4 + κ + 1)
  obtain ⟨cN, hN⟩ := card_le_lem_878 (L := L) κ
  refine ⟨polynomial_rings_eq_lem_3802 + matrix_exists_lem_38 + linear_recurrence_eq_lem_486 + linear_recurrence_eq_lem_500 + linear_recurrence_eq_lem_320, cS + cF + h_step_hyp_38840 + coreArithmeticDef_2748 + h_step_hyp_562 + IsTensorLiouvilleLePred + h_step_hyp_35286 + convexMeasureDef_830 + c1 + c2 + matrix_linear_eq_lem_12938 + cN, ?_⟩
  intro E hE ι _ _ m r a c s G q q' q'' _ _ _ X W W' hcard hr h_step_hyp_22854 h_det_le_hyp_4 hFa hFs hFc h_step_hyp_1902 hle h_eq_hyp_5188 hRs h_le_hyp_12520
    h_ideal_hyp_96 h_step_hyp_57936 h_step_hyp_29994 hX hW hW' h_eq_hyp_8822 h_step_hyp_14222
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos val_fld_588
  have hτ : 0 < E.sc.τ := E.sc.core_arithmetic_lt_lem_244
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have e1 : E.artinGaloisDef_332 a q X = E.artinGaloisDef_332 (fun _ => s) q X := by
      unfold SchemesCurvesNs564.artinGaloisDef_332
      congr 1
      funext i
      exact isEmptyElim i
    have e2 : E.artinGaloisDef_332 c q' W = E.artinGaloisDef_332 c q'' W' := by
      unfold SchemesCurvesNs564.artinGaloisDef_332
      congr 1
      funext i
      exact isEmptyElim i
    rw [e1, e2]
    have : (0 : ℝ) < (E.Z ^ k)⁻¹ := by positivity
    linarith
  have h_log_sum_mem_hyp_16 : E.ConvexMeasureSitesNs2 cS := hE.mono (by omega)
  have hEF : E.ConvexMeasureSitesNs2 cF := hE.mono (by omega)
  have h_step_hyp_14690 : E.ConvexMeasureSitesNs2 h_step_hyp_38840 := hE.mono (by omega)
  have h_step_hyp_8266 : E.ConvexMeasureSitesNs2 coreArithmeticDef_2748 := hE.mono (by omega)
  have h_step_hyp_26118 : E.ConvexMeasureSitesNs2 h_step_hyp_562 := hE.mono (by omega)
  have h_step_hyp_9670 : E.ConvexMeasureSitesNs2 IsTensorLiouvilleLePred := hE.mono (by omega)
  have h_step_hyp_43864 : E.ConvexMeasureSitesNs2 h_step_hyp_35286 := hE.mono (by omega)
  have h_le_hyp_7238 : E.ConvexMeasureSitesNs2 convexMeasureDef_830 := hE.mono (by omega)
  have val_fld_2826 : E.ConvexMeasureSitesNs2 c1 := hE.mono (by omega)
  have val_fld_1674 : E.ConvexMeasureSitesNs2 c2 := hE.mono (by omega)
  have val_fld_2138 : E.ConvexMeasureSitesNs2 matrix_linear_eq_lem_12938 := hE.mono (by omega)
  have h_le_hyp_8370 : E.ConvexMeasureSitesNs2 cN := hE.mono (by omega)
  have matrix_linear_exists_lem_470 : ∀ {b : ConvexMeasureNs884 L} (j : ℕ), j ≤ polynomial_rings_eq_lem_3802 + matrix_exists_lem_38 + linear_recurrence_eq_lem_486 + linear_recurrence_eq_lem_500 + linear_recurrence_eq_lem_320 →
      E.ArtinGaloisNs1166 m r (E.Z ^ (polynomial_rings_eq_lem_3802 + matrix_exists_lem_38 + linear_recurrence_eq_lem_486 + linear_recurrence_eq_lem_500 + linear_recurrence_eq_lem_320))⁻¹ b → E.ArtinGaloisNs1166 m r (E.Z ^ j)⁻¹ b := fun j hj h =>
    ArtinGaloisNs1166.mono le_rfl le_rfl (inv_anti₀ (pow_pos h_diff_hyp _) (pow_le_pow_right₀ val_fld_588 hj)) h
  have deriv_coeff_nat_deg_le_lem_6 : ∀ j : ℕ, E.Z ^ (κ + 1) * (E.Z ^ (j + κ + 1))⁻¹ = (E.Z ^ j)⁻¹ := by
    intro j
    rw [show j + κ + 1 = (κ + 1) + j by ring, pow_add E.Z (κ + 1) j, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ h_diff_hyp.ne'), one_mul]
  have h_mem_hyp_2948 : (m : ℝ) ≤ E.Z := (hFa i₀).2.2.1
  obtain ⟨hS2, val_fld_3972, hST, has_deriv_eq_lem_62, h_poly_hyp_102, -, h32, h_step_hyp_50432, h_val_le_hyp_16, h_le_hyp_12092, h_eq_hyp_5682⟩ := hS E h_log_sum_mem_hyp_16 m r h_mem_hyp_2948 hr
  obtain ⟨abelianHeightsDef_156, D, H, h_step_hyp_25070, h_step_hyp_8342, hD, h_step_hyp_22646, h_le_hyp_12488, h_step_hyp_21920, h_step_hyp_26658⟩ :=
    h_step_hyp_39358 E h_step_hyp_14690 r q q' X W hcard hr (fun i => (h_ideal_hyp_96 i).2.1) hX hW
  have h_step_hyp_27378 : ∀ i, E.ArtinGaloisNs1154 m (a i) (ArtinGaloisNs2074.artinGaloisDef_1584 E 2) := fun i => hF E hEF m r (q i) _ (a i) (hFa i) hS2 h_val_le_hyp_16
  have h_step_hyp_25302 : ∀ i, E.ArtinGaloisNs1154 m s (ArtinGaloisNs2074.artinGaloisDef_1584 E 3) := fun i => hF E hEF m r (q i) _ s (hFs i) val_fld_3972 h_le_hyp_12092
  have h_step_hyp_58694 : ∀ i, E.ArtinGaloisNs1154 m (c i) E.top := fun i => hF E hEF m r (q' i) _ (c i) (hFc i) hST le_rfl
  obtain ⟨h_step_hyp_15522, h_mem_hyp_204, -, -⟩ := ArtinGaloisNs2074.artin_galois_prop_of_matrix_det_lem_10 E G r abelianHeightsDef_156 D H h_eq_hyp_5682 (fun _ => h_poly_hyp_102) h_det_le_hyp_4 h_step_hyp_21920
  have h_step_hyp_54628 : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W)) ≤ E.Z ^ (κ + 1) := by
    rw [ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 (S := E.S)]
    exact hN E h_le_hyp_8370 m c q' W hcard hFc (ArtinGaloisNs2950.artin_galois_prop_lem_1966 hW)
  have h_le_hyp_11888 : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q X)) ≤ E.Z ^ (κ + 1) := by
    rw [ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 (S := E.S)]
    exact hN E h_le_hyp_8370 m (fun _ => s) q X hcard hFs (ArtinGaloisNs2950.artin_galois_prop_lem_1966 hX)
  have hnα : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 a (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 2) (fun i => ArtinGaloisNs2074.computable_eq_lem_108 (abelianHeightsDef_156 i) (D i)) ⊞₂
      E.artinGaloisDef_332 (fun _ => s) (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 3) D)) ≤ 2 * E.Z ^ (κ + 1) := by
    rw [ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 (S := E.S)]
    refine (ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.combinatorics_graph_le_lem_520 (h := E.w.toConvexMeasureReductionNs) _ _).trans ?_
    have h1 := hN E h_le_hyp_8370 m a (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 2) (fun i => ArtinGaloisNs2074.computable_eq_lem_108 (abelianHeightsDef_156 i) (D i)) hcard h_step_hyp_27378 h_step_hyp_15522
    have h2 := hN E h_le_hyp_8370 m (fun _ => s) (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 3) D hcard h_step_hyp_25302 (ArtinGaloisNs2950.artin_galois_prop_lem_1966 hD)
    linarith
  have h_step_hyp_26356 : ∀ i, card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r (X i) ω ≠ E.tensor_liouville_le_lem_2 r (abelianHeightsDef_156 i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ) := fun i => by
    rw [artin_galois_ne_lem_68]
    exact h_step_hyp_8342 i
  have h_sqrt_le_hyp_14 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ val_fld_588
  have hsum : ∀ i, card_abs_prod_le_lem (fun ω => E.matrixDef_884 G r X i ω ≠ E.matrixDef_884 G r abelianHeightsDef_156 i ω) ≤ E.sc.τ / 32 := fun i => by
    refine (sum_ne_of_matrix_lem E G r X abelianHeightsDef_156 i).trans ?_
    calc ∑ l, card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r (X l) ω ≠ E.tensor_liouville_le_lem_2 r (abelianHeightsDef_156 l) ω) ≤ ∑ _l : ι, E.sc.τ / (32 * E.Z ^ κ) :=
          Finset.sum_le_sum fun l _ => h_step_hyp_26356 l
      _ = (Fintype.card ι : ℝ) * (E.sc.τ / (32 * E.Z ^ κ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ E.Z ^ κ * (E.sc.τ / (32 * E.Z ^ κ)) :=
          mul_le_mul_of_nonneg_right hcard (div_nonneg hτ.le (by positivity))
      _ = E.sc.τ / 32 := by field_simp
  have h_step_hyp_26948 : E.sc.τ / (32 * E.Z ^ κ) ≤ E.sc.τ / 8 :=
    div_le_div_of_nonneg_left hτ.le (by norm_num) (by nlinarith)
  have d0 := hR1 E val_fld_2826 m r a q (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 2) X abelianHeightsDef_156 hcard hFa h_step_hyp_27378 (fun i => matrix_linear_exists_lem_470 linear_recurrence_eq_lem_486 (by omega) (h_eq_hyp_5188 i))
    h_ideal_hyp_96 (fun _ => hS2) hX h_step_hyp_25070 (fun i => (h_step_hyp_26356 i).trans h_step_hyp_26948)
  have matrixLinearDef_1086 : tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 a q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W)) ≤
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 a (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 2) abelianHeightsDef_156)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W)) + (E.Z ^ (k + 4))⁻¹ := by
    have h := abs_le_lem_896 (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W)) (E.S.zmodZmodDef (E.artinGaloisDef_332 a q X))
      (E.S.zmodZmodDef (E.artinGaloisDef_332 a (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 2) abelianHeightsDef_156))
    rw [artin_galois_ne_lem_152 (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W)), artin_galois_ne_lem_152 (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W))] at h
    have hb : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W)) * dist (E.S.zmodZmodDef (E.artinGaloisDef_332 a q X))
        (E.S.zmodZmodDef (E.artinGaloisDef_332 a (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 2) abelianHeightsDef_156)) ≤ (E.Z ^ (k + 4))⁻¹ := by
      rw [← deriv_coeff_nat_deg_le_lem_6 (k + 4)]
      exact mul_le_mul h_step_hyp_54628 d0 dist_nonneg (by positivity)
    linarith [(abs_le.mp h).2]
  have IsCoreArithmeticLePred400 := hA E h_step_hyp_8266 m r a c s (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 2) q' (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 3) abelianHeightsDef_156 W D hcard hr h_step_hyp_27378
    hFc h_step_hyp_25302 (matrix_linear_exists_lem_470 polynomial_rings_eq_lem_3802 (by omega) hRs) (fun i => matrix_linear_exists_lem_470 polynomial_rings_eq_lem_3802 (by omega) (h_le_hyp_12520 i)) (fun _ => val_fld_3972) h_step_hyp_57936 h_step_hyp_25070 hW hD h_step_hyp_22646 h_step_hyp_26658
  have d2 := h_eq_hyp_9522 E h_step_hyp_26118 m a s (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 2) (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 3) abelianHeightsDef_156 D hcard h_step_hyp_27378 h_step_hyp_25302 hle
    (fun _ => h32) h_step_hyp_22646
  have polynomialRingsDef_1182 : tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 a (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 2) abelianHeightsDef_156 ⊞₂
        E.artinGaloisDef_332 (fun _ => s) (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 3) D)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W)) ≤
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 a (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 2) (fun i => ArtinGaloisNs2074.computable_eq_lem_108 (abelianHeightsDef_156 i) (D i)) ⊞₂
        E.artinGaloisDef_332 (fun _ => s) (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 3) D)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W)) + (E.Z ^ (k + 4))⁻¹ := by
    have h := abs_le_lem_896 (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W))
      (E.S.zmodZmodDef (E.artinGaloisDef_332 a (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 2) abelianHeightsDef_156 ⊞₂ E.artinGaloisDef_332 (fun _ => s) (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 3) D))
      (E.S.zmodZmodDef (E.artinGaloisDef_332 a (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 2) (fun i => ArtinGaloisNs2074.computable_eq_lem_108 (abelianHeightsDef_156 i) (D i)) ⊞₂
        E.artinGaloisDef_332 (fun _ => s) (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 3) D))
    rw [artin_galois_ne_lem_152 (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W)), artin_galois_ne_lem_152 (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W))] at h
    have hb : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W)) * dist
        (E.S.zmodZmodDef (E.artinGaloisDef_332 a (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 2) abelianHeightsDef_156 ⊞₂ E.artinGaloisDef_332 (fun _ => s) (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 3) D))
        (E.S.zmodZmodDef (E.artinGaloisDef_332 a (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 2) (fun i => ArtinGaloisNs2074.computable_eq_lem_108 (abelianHeightsDef_156 i) (D i)) ⊞₂
          E.artinGaloisDef_332 (fun _ => s) (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 3) D)) ≤ (E.Z ^ (k + 4))⁻¹ := by
      rw [← deriv_coeff_nat_deg_le_lem_6 (k + 4), dist_comm]
      exact mul_le_mul h_step_hyp_54628 d2 dist_nonneg (by positivity)
    linarith [(abs_le.mp h).2]
  have h_step_hyp_1784 : ∀ i, card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r (W i) ω ≠ E.tensor_liouville_le_lem_2 r ((ArtinGaloisNs2074.matrixDef_486 E G (ArtinGaloisNs2074.matrixDef_102 E G r D H) (fun l => ArtinGaloisNs2074.computable_eq_lem_108 (abelianHeightsDef_156 l) (D l))) i) ω) ≤ E.sc.τ / 8 := fun i => by
    rw [ArtinGaloisNs2074.artin_galois_eq_of_matrix_lem_102 E G r abelianHeightsDef_156 D H h_eq_hyp_5682 (fun _ => has_deriv_eq_lem_62) (fun _ => h_poly_hyp_102) i]
    have h := artin_galois_ne_lem_146 (E.tensor_liouville_le_lem_2 r (W i)) (E.matrixDef_884 G r X i) (E.matrixDef_884 G r abelianHeightsDef_156 i)
    linarith [h_eq_hyp_8822 i, hsum i]
  have d3 := h_le_hyp_668 E val_fld_1674 m r c q' (fun _ => E.top) W (ArtinGaloisNs2074.matrixDef_486 E G (ArtinGaloisNs2074.matrixDef_102 E G r D H) (fun l => ArtinGaloisNs2074.computable_eq_lem_108 (abelianHeightsDef_156 l) (D l))) hcard hFc h_step_hyp_58694 (fun i => matrix_linear_exists_lem_470 linear_recurrence_eq_lem_500 (by omega) (h_le_hyp_12520 i))
    h_step_hyp_57936 (fun _ => hST) hW h_mem_hyp_204 h_step_hyp_1784
  have coreArithmeticDef_2008 : tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 a (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 2) (fun i => ArtinGaloisNs2074.computable_eq_lem_108 (abelianHeightsDef_156 i) (D i)) ⊞₂ E.artinGaloisDef_332 (fun _ => s) (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 3) D)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W)) ≤ tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 a (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 2) (fun i => ArtinGaloisNs2074.computable_eq_lem_108 (abelianHeightsDef_156 i) (D i)) ⊞₂ E.artinGaloisDef_332 (fun _ => s) (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 3) D)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c (fun _ => E.top) (ArtinGaloisNs2074.matrixDef_486 E G (ArtinGaloisNs2074.matrixDef_102 E G r D H) (fun l => ArtinGaloisNs2074.computable_eq_lem_108 (abelianHeightsDef_156 l) (D l))))) + (E.Z ^ (k + 4))⁻¹ := by
    have h := abs_le_lem_896 (E.S.zmodZmodDef (E.artinGaloisDef_332 a (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 2) (fun i => ArtinGaloisNs2074.computable_eq_lem_108 (abelianHeightsDef_156 i) (D i)) ⊞₂ E.artinGaloisDef_332 (fun _ => s) (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 3) D)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c (fun _ => E.top) (ArtinGaloisNs2074.matrixDef_486 E G (ArtinGaloisNs2074.matrixDef_102 E G r D H) (fun l => ArtinGaloisNs2074.computable_eq_lem_108 (abelianHeightsDef_156 l) (D l)))))
    have hb : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 a (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 2) (fun i => ArtinGaloisNs2074.computable_eq_lem_108 (abelianHeightsDef_156 i) (D i)) ⊞₂ E.artinGaloisDef_332 (fun _ => s) (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 3) D)) * dist (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c (fun _ => E.top) (ArtinGaloisNs2074.matrixDef_486 E G (ArtinGaloisNs2074.matrixDef_102 E G r D H) (fun l => ArtinGaloisNs2074.computable_eq_lem_108 (abelianHeightsDef_156 l) (D l))))) ≤ (E.Z ^ (k + 4))⁻¹ := by
      have h5 : E.Z ^ (κ + 1) * (E.Z ^ (k + 5 + κ + 1))⁻¹ = (E.Z ^ (k + 5))⁻¹ := deriv_coeff_nat_deg_le_lem_6 (k + 5)
      have h_step_hyp_42530 : 2 * (E.Z ^ (k + 5))⁻¹ ≤ (E.Z ^ (k + 4))⁻¹ := by
        rw [pow_succ, mul_inv]
        have : 0 < (E.Z ^ (k + 4))⁻¹ := by positivity
        have : 2 * E.Z⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one h_diff_hyp]
          linarith [E.prop_fld_1142]
        nlinarith
      calc _ ≤ (2 * E.Z ^ (κ + 1)) * (E.Z ^ (k + 5 + κ + 1))⁻¹ :=
            mul_le_mul hnα d3 dist_nonneg (by positivity)
        _ = 2 * (E.Z ^ (k + 5))⁻¹ := by rw [mul_assoc, h5]
        _ ≤ _ := h_step_hyp_42530
    linarith [(abs_le.mp h).2]
  have h_step_hyp_18516 := hK E h_step_hyp_9670 m r a c s G (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 2) (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 3) abelianHeightsDef_156 D H hcard hr h_step_hyp_22854
    h_det_le_hyp_4 h_step_hyp_27378 h_step_hyp_25302 h_step_hyp_58694 (fun _ => has_deriv_eq_lem_62) (fun _ => h_poly_hyp_102) (fun _ => h32) (fun _ => h_step_hyp_50432) h_step_hyp_21920
  have h_step_hyp_2984 := hSt E h_step_hyp_43864 m r a c s G (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 2) (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 3) abelianHeightsDef_156 D H hcard hr h_step_hyp_22854
    h_det_le_hyp_4 h_step_hyp_27378 h_step_hyp_25302 h_step_hyp_58694 (fun _ => has_deriv_eq_lem_62) (fun _ => h_poly_hyp_102) (fun _ => h32) (fun _ => h_step_hyp_50432) h_step_hyp_21920
  have IsMatrixLinearEqZeroPred8 := hT E h_le_hyp_7238 m r c s G q q' (fun _ => ArtinGaloisNs2074.artinGaloisDef_1584 E 3) X W D H hcard hr h_step_hyp_22854 h_det_le_hyp_4 hFs h_step_hyp_25302 hFc h_step_hyp_58694
    (matrix_linear_exists_lem_470 matrix_exists_lem_38 (by omega) hRs) (fun i => matrix_linear_exists_lem_470 matrix_exists_lem_38 (by omega) (h_le_hyp_12520 i)) h_ideal_hyp_96 h_step_hyp_57936 (fun _ => val_fld_3972) (fun _ => h_poly_hyp_102) hX hW h_le_hyp_12488 h_eq_hyp_8822
  have h_step_hyp_34362 : ∀ i, card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r (W i) ω ≠ E.tensor_liouville_le_lem_2 r (W' i) ω) ≤ E.sc.τ / 8 := fun i => by
    have h := artin_galois_ne_lem_146 (E.tensor_liouville_le_lem_2 r (W i)) (E.matrixDef_884 G r X i) (E.tensor_liouville_le_lem_2 r (W' i))
    rw [artin_galois_ne_lem_68 (E.matrixDef_884 G r X i)] at h
    linarith [h_eq_hyp_8822 i, h_step_hyp_14222 i]
  have h_eq_hyp_9174 := h_le_hyp_13582 E val_fld_2138 m r c q' q'' W W' hcard hFc h_step_hyp_1902 (fun i => matrix_linear_exists_lem_470 linear_recurrence_eq_lem_320 (by omega) (h_le_hyp_12520 i)) h_step_hyp_57936 h_step_hyp_29994 hW hW'
    h_step_hyp_34362
  have IsMatrixLinearEqPred474 : tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W)) ≤ tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q'' W')) + (E.Z ^ (k + 4))⁻¹ := by
    have h := abs_le_lem_896 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q'' W'))
    have hb : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q X)) * dist (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q'' W')) ≤ (E.Z ^ (k + 4))⁻¹ := by
      rw [← deriv_coeff_nat_deg_le_lem_6 (k + 4)]
      exact mul_le_mul h_le_hyp_11888 h_eq_hyp_9174 dist_nonneg (by positivity)
    linarith [(abs_le.mp h).2]
  have h_dvd_hyp_98 : 8 * (E.Z ^ (k + 4))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have core_arithmetic_exists_lem_758 : 0 < (E.Z ^ k)⁻¹ := by positivity
    have h_sum_mem_hyp_106 : (8 : ℝ) ≤ E.Z ^ 4 :=
      le_trans (by norm_num) (le_trans E.prop_fld_1142 (by simpa using pow_le_pow_right₀ val_fld_588 (show 1 ≤ 4 by norm_num)))
    have h4 : (E.Z ^ 4)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h_sum_mem_hyp_106
    rw [pow_add, mul_inv]
    nlinarith
  linarith [matrixLinearDef_1086, IsCoreArithmeticLePred400, polynomialRingsDef_1182, coreArithmeticDef_2008, h_step_hyp_18516, h_step_hyp_2984, IsMatrixLinearEqZeroPred8, IsMatrixLinearEqPred474]

end ArtinGaloisNs286

end ArtinDedekindLSeries.SchemesCurvesNs564

end

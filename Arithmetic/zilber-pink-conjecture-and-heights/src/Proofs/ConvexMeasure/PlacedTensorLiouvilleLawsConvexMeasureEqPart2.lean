module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrixExistsPart2
import Proofs.ConvexMeasure.ConvexMeasureNs262TendstoEqContPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs262
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem convex_measure_eq_lem_5310 {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] (F : ConvexMeasureNs406 N → M.F) (s : WittSubspaceNs1120 N ρ κ) :
    convexMeasureDef_412 F s = diff_matrix_det_eq_lem s.v (fun i => F (s.x i)) s.β := by
  have e : Fintype.ofFinite ρ = ‹Fintype ρ› := Subsingleton.elim _ _
  unfold convexMeasureDef_412
  rw [dif_pos (Finite.of_fintype ρ), e]
  rfl

private theorem matrix_eq_lem_2682 (U : M.Sub Unit) : CoreArithmeticNs170.Sub.suppSumDef (fun _ : Unit => (1 : K)) U = U :=
  Subtype.ext <| Submodule.ext fun x => by
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_1240]
    refine ⟨fun ⟨w, hw, e⟩ => ?_, fun h => ⟨x (), h, funext fun _ => (one_smul _ _).symm⟩⟩
    rw [e]; simpa using hw

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.mass_2 = 1) (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v)
include hm core_arithmetic_eq_lem_15176
theorem integrable_eq_lem_80 (y : κ → M.F) (β : κ → ℝ) : Integrable (IsMatrixCardMatrixLtPred v y β) := by
  rw [convex_measure_lt_lem_248 hm core_arithmetic_eq_lem_15176]; exact FilteredRingGrading.integrable_integral_lt_lem _
theorem sum_le_lem_1168 (y : κ → M.F) (β : κ → ℝ) : diff_matrix_det_eq_lem v y β = diff_matrix_det_eq_lem v (fun i => (y i).convex_measure_eq_lem_126 (β i)) 0 := by
  simp only [diff_matrix_det_eq_lem, IsMatrixCardMatrixLtPred, FilteredRingGrading.convex_measure_eq_zero_lem_412, Pi.zero_apply, sub_zero]
theorem abs_sum_le_lem_64 (y y' : κ → M.F) (β : κ → ℝ) : |diff_matrix_det_eq_lem v y β - diff_matrix_det_eq_lem v y' β| ≤ ∑ i, dist (y i) (y' i) := by
  have key : ∀ z z' : κ → M.F, diff_matrix_det_eq_lem v z 0 - diff_matrix_det_eq_lem v z' 0 ≤ ∑ i, dist (z i) (z' i) := fun z z' => by
    have int := fun i (_ : i ∈ Finset.univ) => FilteredRingGrading.integrable_eq_lem_178 (z i) (z' i)
    rw [diff_matrix_det_eq_lem, diff_matrix_det_eq_lem, ← integral_sub (integrable_eq_lem_80 hm core_arithmetic_eq_lem_15176 z 0) (integrable_eq_lem_80 hm core_arithmetic_eq_lem_15176 z' 0)]
    calc _ ≤ ∫ b, ∑ i, ConvexMeasureNs2062.rel ((z i).step b) ((z' i).step b) :=
          integral_mono ((integrable_eq_lem_80 hm core_arithmetic_eq_lem_15176 z 0).sub (integrable_eq_lem_80 hm core_arithmetic_eq_lem_15176 z' 0))
            (integrable_finsetSum _ int) fun b => by
              simpa [IsMatrixCardMatrixLtPred] using
                sum_le_of_matrix_lem_36 v (fun i => (z i).step b) fun i => (z' i).step b
      _ = ∑ i, ∫ b, ConvexMeasureNs2062.rel ((z i).step b) ((z' i).step b) := integral_finsetSum _ int
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
          FilteredRingGrading.integral_le_lem_114 (ConvexMeasureNs826.sum_mem_lem_2074.trans hm) (z i) (z' i)
  have h := fun y y' : κ → M.F => key (fun i => (y i).convex_measure_eq_lem_126 (β i)) fun i => (y' i).convex_measure_eq_lem_126 (β i)
  simp only [FilteredRingGrading.convex_measure_eq_lem_4590, ← sum_le_lem_1168 hm core_arithmetic_eq_lem_15176] at h
  exact abs_sub_le_iff.2 ⟨h y y', by simpa only [dist_comm] using h y' y⟩
theorem convex_measure_eq_lem_4340 (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    diff_matrix_det_eq_lem v (fun i => ξ • y i) (fun i => ξ * β i) = ξ * diff_matrix_det_eq_lem v y β := by
  rw [convex_measure_eq_lem_732 hm core_arithmetic_eq_lem_15176, convex_measure_eq_lem_732 hm core_arithmetic_eq_lem_15176, convex_measure_eq_lem_3904, FilteredRingGrading.integral_le_lem_12]
theorem convex_eq_lem_22 (y : κ → M.F) : ConvexOn ℝ Set.univ (diff_matrix_det_eq_lem v y) := by
  refine ⟨convex_univ, fun β _ β' _ s t hs ht hst => ?_⟩
  rcases hs.eq_or_lt with rfl | hs
  · simp_all
  rcases ht.eq_or_lt with rfl | ht
  · simp_all
  lift s to ℝ≥0 using hs.le
  lift t to ℝ≥0 using ht.le
  have := FilteredRingGrading.integrable_le_lem_14
    (convex_measure_le_lem_1486 core_arithmetic_eq_lem_15176 y β β' (by exact_mod_cast hs.ne') (by exact_mod_cast ht.ne') hst)
  rwa [FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.integral_le_lem_12, FilteredRingGrading.integral_le_lem_12, ← convex_measure_eq_lem_732 hm core_arithmetic_eq_lem_15176, ← convex_measure_eq_lem_732 hm core_arithmetic_eq_lem_15176,
    ← convex_measure_eq_lem_732 hm core_arithmetic_eq_lem_15176] at this
end

theorem integral_eq_lem_304 (hm : M.mass_2 = 1) (y y' : M.F) (ϑ : ℝ) :
    diff_matrix_det_eq_lem (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ∫ p, max p.1 (p.2 + ϑ) ∂FilteredRingGrading.complex_analytic_eq_lem_698 y y' := by
  have core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 (ρ := Unit) (κ := Bool) fun _ _ => 1 := fun _ => ⟨true, fun _ => by simp⟩
  set J := convexMeasureDef_744 core_arithmetic_eq_lem_15176 (fun b => if b then y' else y) fun b => if b then ϑ else 0
  have hw : ∀ b, J.step b = y.step b ⊔ y'.step (b - ϑ) := fun b => by
    refine (convex_measure_eq_lem_560 core_arithmetic_eq_lem_15176 _ _ b).trans ?_
    simp [matrixDef_148, iSup_bool_eq, matrix_eq_lem_2682, sup_comm]
  have hmax : Measurable fun p : ℝ × ℝ => max p.1 (p.2 + ϑ) := by fun_prop
  have hl : J.schemes_curves_eq_lem_2 = (FilteredRingGrading.complex_analytic_eq_lem_698 y y').map fun p => max p.1 (p.2 + ϑ) := FilteredRingGrading.convex_measure_eq_lem_4284 J fun a => by
    have e : (fun p : ℝ × ℝ => max p.1 (p.2 + ϑ)) ⁻¹' Set.Ici a =
        Set.Ici a ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Ici (a - ϑ) := by
      ext p; simp [le_max_iff]
    have u := measureReal_union_add_inter (μ := FilteredRingGrading.complex_analytic_eq_lem_698 y y') (s := Set.Ici a ×ˢ Set.univ)
      (t := Set.univ ×ˢ Set.Ici (a - ϑ)) (MeasurableSet.univ.prod measurableSet_Ici)
    rw [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, FilteredRingGrading.tendsto_eq_lem_66, FilteredRingGrading.convex_measure_eq_lem_1912,
      FilteredRingGrading.measurable_eq_lem_130] at u
    rw [map_measureReal_apply hmax measurableSet_Ici, e, hw]
    linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (y.step a) (y'.step (a - ϑ))]
  rw [convex_measure_eq_lem_732 hm core_arithmetic_eq_lem_15176, FilteredRingGrading.integrable_integral_eq_of_tendsto_lem, hl]
  exact integral_map hmax.aemeasurable measurable_id.aestronglyMeasurable
theorem matrix_sum_eq_lem_192 [DecidableEq ρ] (hm : M.mass_2 = 1) (y : ρ → M.F) (β : ρ → ℝ) :
    diff_matrix_det_eq_lem (1 : Matrix ρ ρ ℤ) y β = ∑ j, ((y j).integrable_integral_eq_of_tendsto_lem + β j) := by
  have e : ∀ j, (y j).integrable_integral_eq_of_tendsto_lem + β j = ∫ b, (val (((y j).convex_measure_eq_lem_126 (β j)).step b) -
      if b < 0 then mass_2 (M.Sub Unit) else 0) := fun j => by
    rw [← FilteredRingGrading.integral_le_lem_112, FilteredRingGrading.convex_measure_eq_zero_lem_802, ConvexMeasureNs826.sum_mem_lem_2074, hm, mul_one]
  simp only [e, diff_matrix_det_eq_lem]
  rw [← integral_finsetSum _ fun j _ => FilteredRingGrading.integrable_integral_lt_lem _]
  congr 1; funext b
  simp only [IsMatrixCardMatrixLtPred, matrix_sum_eq_lem_162, FilteredRingGrading.convex_measure_eq_zero_lem_412, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.sum_mem_lem_2074, hm,
    Finset.sum_sub_distrib]
  split_ifs <;> simp

theorem convex_measure_prop_of_matrix_tendsto_lem_2 {I : Type*} (l : Filter I) {A : Type} (M : I → ConvexMeasureNs826.{u} K) (hM : ∀ i, (M i).mass_2 = 1)
    (y : ∀ i, A → (M i).F) (N : ConvexMeasureNs826.{u} K) (hN : N.mass_2 = 1) (z : A → N.F) (sum_le_lem_288 : ∀ a b, (z a).schemes_curves_eq_lem_2 {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → Option A) (β : κ → ℝ),
      IsMatrixMatrixExistsPred18 v → Tendsto (fun i => diff_matrix_det_eq_lem v (fun k => (a k).elim 0 (y i)) β) l
        (𝓝 (diff_matrix_det_eq_lem v (fun k => (a k).elim 0 z) β)))
    (v : Matrix ρ κ ℤ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun k => (a k).elim ⊤ (convexMeasureDef_148 (y i)))) l
      (𝓝 (ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun k => (a k).elim ⊤ (convexMeasureDef_148 z)))) := by
  classical
  let a' : κ → Option A := fun k => (a k).map Prod.fst
  let β : κ → ℝ := fun k => (a k).elim 1 fun p => -p.2
  have e0 : ∀ {L : ConvexMeasureNs826.{u} K} (w : A → L.F),
      ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun k => (a k).elim ⊤ (convexMeasureDef_148 w)) =
      matrixMatrixDef_286 v (fun k => (a' k).elim 0 w) β 0 := fun w => by
    unfold matrixMatrixDef_286
    congr 2
    funext k
    simp only [a', β]
    cases a k <;> simp [convexMeasureDef_148, FilteredRingGrading.convex_measure_ne_zero_lem_168]
  have hI : ∀ {L : ConvexMeasureNs826.{u} K} (hL : L.mass_2 = 1) (w : A → L.F) (s t : ℝ),
      ∫ r in s..t, matrixMatrixDef_286 v (fun k => (a' k).elim 0 w) β r = (t - s) * Fintype.card ρ -
        (diff_matrix_det_eq_lem (Matrix.fromCols v 1) (fun k => (Sum.elim a' (fun _ : ρ => none) k).elim 0 w)
                 (Sum.elim β fun _ => t) -
          diff_matrix_det_eq_lem (Matrix.fromCols v 1) (fun k => (Sum.elim a' (fun _ : ρ => none) k).elim 0 w)
            (Sum.elim β fun _ => s)) :=
    fun hL w s t => matrix_card_integral_eq_lem (y := fun k => (Sum.elim a' (fun _ : ρ => none) k).elim 0 w)
      hL v (fun _ => rfl) β s t
  simp only [e0]
  refine tendsto_eq_of_cont_lem (g := fun i => matrixMatrixDef_286 v (fun k => (a' k).elim 0 (y i)) β)
    (G := matrixMatrixDef_286 v (fun k => (a' k).elim 0 z) β) (fun i => cont_matrix_eq_lem_6 _ _ _) (cont_matrix_eq_lem_6 _ _ _)
    (cont_prop_of_matrix_lem_4 _ _ _ fun k => ?_) fun s t => ?_
  · simp only [a', β]
    cases a k with
    | none =>
      refine ContinuousAt.congr (f := fun _ => val (⊤ : N.Sub Unit)) continuousAt_const ?_
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) - 1 < 0 by norm_num)] with c hc
      simp [FilteredRingGrading.convex_measure_ne_zero_lem_168, (Set.mem_Iio.1 hc).le]
    | some p => simpa using FilteredRingGrading.cont_eq_lem_342 (z p.1) (sum_le_lem_288 p.1 p.2)
  · simp only [hI (hM _), hI hN]
    have hu := matrix_card_eq_zero_lem (ρ := ρ) v
    exact ((h _ _ _ hu).sub (h _ _ _ hu)).const_sub _

section Laws
variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {M : ConvexMeasureNs826.{u} ℚ} (hm : M.mass_2 = 1) (Q : ConvexMeasureNs406 N → Prop)
  (F : ConvexMeasureNs406 N → M.F)
include hm

omit hm [Fintype κ] [DecidableEq N] in
private theorem convex_measure_eq_of_matrix_lem_138 {ρ' κ' : Type} [Fintype ρ'] (t : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℤ) (s : WittSubspaceNs1120 N ρ κ)
    (s' : WittSubspaceNs1120 N ρ' κ') (b : ℝ) : IsMatrixCardMatrixLtPred t (fun i => F (Sum.elim s.x s'.x i)) (Sum.elim s.β s'.β) b =
      IsMatrixCardMatrixLtPred s.v (fun i => F (s.x i)) s.β b + IsMatrixCardMatrixLtPred s'.v (fun i => F (s'.x i)) s'.β b +
        (ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 t fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)) -
          (ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 s.v fun i => (F (s.x i)).step (b - s.β i)) +
            ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 s'.v fun i => (F (s'.x i)).step (b - s'.β i)))) := by
  simp only [IsMatrixCardMatrixLtPred, Fintype.card_sum, Nat.cast_add]
  split_ifs <;> ring

theorem convex_measure_eq_lem_780 {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : WittSubspaceNs1120 N ρ κ)
    (s' : WittSubspaceNs1120 N ρ' κ') (h : s.CoreArithmeticModelNs Q) (h' : s'.CoreArithmeticModelNs Q) :
    convexMeasureDef_412 F (s.core_arithmetic_prop_lem_8 s') = convexMeasureDef_412 F s + convexMeasureDef_412 F s' := by
  simp only [convex_measure_eq_lem_5310, WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, diff_matrix_det_eq_lem]
  rw [← integral_add (integrable_eq_lem_80 hm h.2 _ _) (integrable_eq_lem_80 hm h'.2 _ _)]
  congr 1; funext b
  rw [convex_measure_eq_of_matrix_lem_138, matrix_eq_lem_1528]
  simp
theorem convex_measure_le_of_matrix_lem_20 {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : WittSubspaceNs1120 N ρ κ)
    (s' : WittSubspaceNs1120 N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ) (q : Matrix κ κ' ℤ) (h : s.CoreArithmeticModelNs Q)
    (h' : s'.CoreArithmeticModelNs Q) (e : p * p' = 1) (e' : p' * p = 1) (core_arithmetic_eq_lem_15176 : s'.v = p * s.v * q)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : convexMeasureDef_412 F s' ≤ convexMeasureDef_412 F s := by
  have hc : Fintype.card ρ' = Fintype.card ρ := by
    simpa using (LinearEquiv.ofLinear (Matrix.toLin' p') (Matrix.toLin' p)
      (by rw [← Matrix.toLin'_mul, e', Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, e, Matrix.toLin'_one])).finrank_eq
  have hp : matrixMatrixDef_262 ℚ p' * matrixMatrixDef_262 ℚ p = 1 := (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans
    (by rw [e']; exact Matrix.map_one _ (map_zero _) (map_one _))
  rw [convex_measure_eq_lem_5310, convex_measure_eq_lem_5310]
  refine integral_mono (integrable_eq_lem_80 hm h'.2 _ _) (integrable_eq_lem_80 hm h.2 _ _) fun b => ?_
  simp only [IsMatrixCardMatrixLtPred, hc]
  refine sub_le_sub_right ?_ _
  rw [core_arithmetic_eq_lem_15176, Matrix.mul_assoc, ← matrix_linear_eq_of_matrix_lem_1252, matrix_linear_prop_of_matrix_lem_90 hp]
  refine core_arithmetic_le_lem_1328 (matrix_linear_le_of_matrix_lem_28 _ _ fun i i' coeff_ne_zero_of_val_lem => ?_)
  obtain ⟨hx, hβ⟩ := hq i i' coeff_ne_zero_of_val_lem
  rw [hx]; exact (F _).anti (by linarith)
theorem convex_measure_le_of_matrix_lem_10 {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : WittSubspaceNs1120 N ρ κ)
    (w : Matrix ρ κ' ℤ) (s' : WittSubspaceNs1120 N ρ' κ') (h : s.CoreArithmeticModelNs Q) (h' : s'.CoreArithmeticModelNs Q) (h'' : (s.core_arithmetic_prop_of_matrix_lem w s').CoreArithmeticModelNs Q) :
    convexMeasureDef_412 F (s.core_arithmetic_prop_lem_8 s') ≤ convexMeasureDef_412 F (s.core_arithmetic_prop_of_matrix_lem w s') := by
  rw [convex_measure_eq_lem_780 hm Q F s s' h h']
  simp only [convex_measure_eq_lem_5310, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, diff_matrix_det_eq_lem]
  rw [← integral_add (integrable_eq_lem_80 hm h.2 _ _) (integrable_eq_lem_80 hm h'.2 _ _)]
  refine integral_mono ((integrable_eq_lem_80 hm h.2 _ _).add (integrable_eq_lem_80 hm h'.2 _ _))
    (integrable_eq_lem_80 hm h''.2 _ _) fun b => ?_
  have := matrix_le_lem_174 s.v w s'.v fun i =>
    (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)
  simp only [Sum.elim_inl, Sum.elim_inr] at this
  simp only [convex_measure_eq_of_matrix_lem_138]
  linarith
theorem card_eq_lem_354 [DecidableEq ρ] (s : WittSubspaceNs1120 N ρ κ) (c : ℝ) (h : s.CoreArithmeticModelNs Q) :
    convexMeasureDef_412 F (s.convexMeasureDef_232 fun i => s.β i + c) = convexMeasureDef_412 F s + Fintype.card ρ * c := by
  have core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 s.v := h.2
  rw [convex_measure_eq_lem_5310, convex_measure_eq_lem_5310]
  simp only [WittSubspaceNs1120.convexMeasureDef_232]
  rw [convex_measure_eq_lem_732 hm core_arithmetic_eq_lem_15176, convex_measure_eq_lem_732 hm core_arithmetic_eq_lem_15176, convex_measure_eq_lem_3356, FilteredRingGrading.convex_measure_eq_zero_lem_802, ConvexMeasureNs826.card_lt_lem_30, hm]
  ring
theorem convex_measure_eq_lem_1776 [DecidableEq κ] (s : WittSubspaceNs1120 N ρ κ) (i : κ) (q : ℤ) (hq : q ≠ 0) :
    convexMeasureDef_412 F (s.combinatorics_graph_eq_lem_4342 i q 0) = convexMeasureDef_412 F s := by
  have e : ∀ U : κ → M.Sub Unit, matrixDef_148 (s.combinatorics_graph_eq_lem_4342 i q 0).v U = matrixDef_148 s.v U := fun U => by
    unfold matrixDef_148
    refine iSup_congr fun k => ?_
    by_cases hk : k = i
    · subst hk
      simpa [WittSubspaceNs1120.combinatorics_graph_eq_lem_4342] using matrix_eq_lem_2590 (Int.cast_ne_zero.2 hq) (fun j => (s.v j k : ℚ)) (U k)
    · simp [WittSubspaceNs1120.combinatorics_graph_eq_lem_4342, hk]
  simp only [convex_measure_eq_lem_5310, diff_matrix_det_eq_lem, IsMatrixCardMatrixLtPred, e]
  simp [WittSubspaceNs1120.combinatorics_graph_eq_lem_4342]
end Laws

end PlacedTensorLiouville

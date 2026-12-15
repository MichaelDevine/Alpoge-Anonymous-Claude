module
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureNs804
public import Proofs.ConvexMeasure.ConvexMeasureNs2076ConvexMeasure442
public import Proofs.ConvexMeasure.ConvexMeasureNs2076ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs2076MeasurableExists14

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs2076
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n r : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

theorem convex_measure_eq_lem_1162 (x y : W.M.F) :
    ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) (x ⊞₂ y) = ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) x ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) y := by
  refine ConvexMeasureNs1422.convex_measure_eq_lem_374 _ _ fun s => ?_
  rw [ConvexMeasureNs1422.convex_measure_eq_lem_5472, ConvexMeasureNs1422.convex_measure_eq_lem_4980]
  · rw [ConvexMeasureNs1422.convex_measure_eq_lem_5472, ConvexMeasureNs1422.convex_measure_eq_lem_5472]
  · rw [ConvexMeasureNs1422.convex_measure_eq_lem_5472, ConvexMeasureNs1422.convex_measure_eq_lem_5472, ConvexMeasureNs1422.convex_measure_eq_lem_4082]

theorem convex_measure_eq_lem_5588 (x y : W.M.F) :
    dist (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) x) (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) y) = dist x y := by
  have hn : ∀ z : W.M.F, norm_integral_eq_of_measurable_lem (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) z) = norm_integral_eq_of_measurable_lem z := fun z => by
    rw [← ConvexMeasureNs1422.convex_measure_eq_lem_4080 (ξ := ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) z) (s := OnePoint.infty), ConvexMeasureNs1422.convex_measure_eq_lem_5472]
  have h := abs_le_lem_16 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) x) (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) y)
  rw [hn, hn, ConvexMeasureNs1422.convex_measure_eq_lem_4082, ← abs_le_lem_16 x y] at h
  calc dist (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) x) (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) y)
      = √(dist (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) x) (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) y) ^ 2) :=
        (Real.sqrt_sq dist_nonneg).symm
    _ = √(dist x y ^ 2) := by rw [h]
    _ = dist x y := Real.sqrt_sq dist_nonneg

theorem convex_measure_eq_zero_lem_628 : ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) (0 : W.M.F) = 0 := by
  have h := ConvexMeasureNs1422.convex_measure_eq_zero_lem_714 (Λ := ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) (z := (0 : W.M.F)) 0
  simpa using h

theorem convex_measure_le_lem_96 (X X' Y Y' : W.M.F) :
    tensorLiouvilleDef_126 X Y - tensorLiouvilleDef_126 X' Y' ≤ dist X X' * norm_integral_eq_of_measurable_lem Y + norm_integral_eq_of_measurable_lem X' * dist Y Y' := by
  have h1 := abs_le_lem_896 Y X X'
  have h2 := abs_le_lem_896 X' Y Y'
  rw [convex_measure_eq_lem_500 Y X, convex_measure_eq_lem_500 Y X'] at h1
  have h3 := (abs_le.1 h1).2
  have h4 := (abs_le.1 h2).2
  linarith

theorem convex_measure_le_lem_2744 {α : Type} (m : List α) (x : α → W.M.F) (ξ : CurveReduction p W.M) :
    (m.map fun k => tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) (x k)) ξ).sum ≤
      tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) ((m.map x).foldr (· ⊞₂ ·) 0)) ξ := by
  induction m with
  | nil => simp [convex_measure_eq_zero_lem_628]
  | cons a m ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    rw [convex_measure_eq_lem_1162]
    have h := convex_measure_le_lem_3684 ξ (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) (x a))
      (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) ((m.map x).foldr (· ⊞₂ ·) 0))
    rw [convex_measure_eq_lem_500 ξ, convex_measure_eq_lem_500 ξ, convex_measure_eq_lem_500 ξ] at h
    linarith

theorem convex_measure_nonempty_lem_2 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {σ : AbsAbsStruct r}
    (hσ : IsConvexMeasureEqPred56 n σ) (h_step_hyp_6148 : IsConvexMeasureLePred148 p σ) {J : Type} [Fintype J] (y : J → AbsAbsStruct r) (hy : ∀ j, IsConvexMeasureEqPred56 n (y j))
    {δ : ℝ} (hδ : 0 < δ) : Nonempty (ConvexMeasureNs804 S n σ Z y δ) := by
  classical
  have hloc : Loc Z := IsConvexMeasureExistsPred82.1
  have h_step_hyp_16176 : ∀ {b : AbsAbsStruct r}, IsConvexMeasureEqPred56 n b → ∀ v w : Node2, norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n b Z v) = norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n b Z w) := by
    intro b hb v w
    have h1 := convex_measure_eq_lem_1360 S hb hb IsConvexMeasureExistsPred82 v
    have h2 := convex_measure_eq_lem_1360 S hb hb IsConvexMeasureExistsPred82 w
    rw [convex_measure_eq_zero_lem_266] at h1 h2
    have h3 := h1.trans h2.symm
    calc norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n b Z v) = √(norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n b Z v) ^ 2) := (Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)).symm
      _ = √(norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n b Z w) ^ 2) := by rw [h3]
      _ = norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n b Z w) := Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)
  have h_step_hyp_59072 : IsConvexMeasureEqPred56 n (σ ∘ Fin.rev) := fun i => hσ (Fin.rev i)
  set h_step_hyp_25420 : ℝ := norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n σ Z none) with h_eq_hyp_1136
  set h_step_hyp_54634 : ℝ := norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n (σ ∘ Fin.rev) Z none) with h_le_hyp_9232
  set convex_measure_eq_zero_lem_750 : ℝ := ∑ j, norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n (y j) Z none) with h_step_hyp_49166
  have h_le_hyp_7542 : 0 ≤ h_step_hyp_25420 := convex_measure_eq_zero_lem_728 _
  have h_le_hyp_6176 : 0 ≤ h_step_hyp_54634 := convex_measure_eq_zero_lem_728 _
  have h_deriv_ne_zero_hyp_16 : 0 ≤ convex_measure_eq_zero_lem_750 := Finset.sum_nonneg fun j _ => convex_measure_eq_zero_lem_728 _
  have hny : ∀ j (v : Node2), norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n (y j) Z v) ≤ convex_measure_eq_zero_lem_750 := fun j v => by
    rw [h_step_hyp_16176 (hy j) v none]
    exact Finset.single_le_sum (f := fun j => norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n (y j) Z none)) (fun j _ => convex_measure_eq_zero_lem_728 _)
      (Finset.mem_univ j)
  obtain ⟨convexMeasureDef_726, h_step_hyp_43482, h_le_hyp_10896⟩ := sum_le_of_prime_lem_20 p n r
  obtain ⟨combinatoricsGraphDef_198, h_step_hyp_718, h_step_hyp_15468⟩ := sum_le_of_prime_lem_44 p n r
  set M : ℝ := convexMeasureDef_726 + combinatoricsGraphDef_198 + 2 * h_step_hyp_25420 + h_step_hyp_54634 + 2 * convex_measure_eq_zero_lem_750 + 4 with hM
  have prop_fld_1538 : 0 < M := by rw [hM]; linarith
  set δ₀ : ℝ := min 1 ((δ / M) ^ 2) with hδ₀
  have h_lt_hyp_1742 : 0 < δ₀ := lt_min one_pos (pow_pos (div_pos hδ prop_fld_1538) 2)
  set ε : ℝ := √δ₀ with hε
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have prop_fld_734 : ε ≤ 1 := by
    rw [hε, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (min_le_left _ _)
  have h_le_hyp_3812 : ε * M ≤ δ := by
    have h : ε ≤ δ / M := by
      rw [hε]
      calc √δ₀ ≤ √((δ / M) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = δ / M := Real.sqrt_sq (div_pos hδ prop_fld_1538).le
    calc ε * M ≤ δ / M * M := mul_le_mul_of_nonneg_right h prop_fld_1538.le
      _ = δ := div_mul_cancel₀ _ prop_fld_1538.ne'
  have mvpoly_poly_supp_mem_lem_114 : ∀ x, x ≤ M → ε * x ≤ δ := fun x hx => (mul_le_mul_of_nonneg_left hx hε0).trans h_le_hyp_3812
  have h_step_hyp_15482 : ε * ε ≤ ε := mul_le_of_le_one_right hε0 prop_fld_734
  let a : Option J → AbsAbsStruct r := fun o => o.elim σ y
  have ha : ∀ o, IsConvexMeasureEqPred56 n (a o) := by
    rintro (_ | j)
    · exact hσ
    · exact hy j
  obtain ⟨ι, hι, U, μ, hUp, prop_fld_1338, -, hμU, happ⟩ := witt_subspace_le_of_matrix_zmod_lem (p := p) hW a ha h_lt_hyp_1742
  have h_step_hyp_16730 : ∀ k, MeasurableSet (U k) := fun k => (hUp k).1.measurableSet
  have hUI : ∀ k, U k ⊆ matrix_linear_eq_lem_80 p := fun k => (hUp k).2.1
  have h_step_hyp_37714 : ∀ k, μ k ∈ matrix_linear_eq_lem_80 p := fun k => hUI k (hμU k)
  set cf : Option J → ι → Fin (r + 1) → ℕ → ℝ≥0 := fun o k => polynomialRingsDef_182 (a o) (μ k) with hcf
  have h_card_hyp_30 : ∀ o k, IsConvexMeasureEqZeroPred4 n (cf o k) := fun o k => convex_measure_eq_lem_4522 (ha o) (μ k)
  set l : List ι := (Finset.univ : Finset ι).toList with hl
  have h_step_hyp_22586 : l.Nodup := Finset.nodup_toList _
  have h_disjoint_ne_hyp_4 : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k') := fun k _ k' _ h => prop_fld_1338 h
  have h_sum_hyp_338 : ∀ e : ι → Fin (r + 1) → ℕ → ℝ≥0, (∀ k, IsConvexMeasureEqZeroPred4 n (e k)) → IsConvexMeasureEqPred56 n (convexMeasureDef_836 l e U) := fun e he =>
    convex_measure_prop_of_measurable_lem_42 l (fun k _ => he k) (fun k _ => h_step_hyp_16730 k) (fun k _ => hUI k)
  have h_step_hyp_44822 : ∀ e : Fin (r + 1) → ℕ → ℝ≥0, IsConvexMeasureEqZeroPred4 n e → ∀ k, IsConvexMeasureEqPred56 n (convexMeasureDef_830 e (U k)) := fun e he k =>
    convex_measure_prop_of_measurable_lem_98 he (h_step_hyp_16730 k) (hUI k)
  have h_sum_eq_hyp_24 : ∀ {β : Type} [AddCommMonoid β] (s : Finset ι) (f : ι → β),
      (s.toList.map f).sum = ∑ k ∈ s, f k := fun s f => by
    rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList s, Multiset.map_coe, Multiset.sum_coe]
  have h_eq_hyp_1612 : ∀ (s : Finset ι) (f : ι → ℝ), (s.toList.map f).sum = ∑ k ∈ s, f k := fun s f => h_sum_eq_hyp_24 s f
  have h_le_hyp_7908 : ∀ o, ∑ i, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n (a o i) (convexMeasureDef_836 l (cf o) U i) ≤ δ₀ := fun o => by
    have h := happ o
    have e : ∀ i, convexMeasureDef_836 l (cf o) U i = ∑ k, convexMeasureDef_830 (cf o k) (U k) i := fun i => by
      show ((l.map fun k => convexMeasureDef_830 (cf o k) (U k)).sum) i = _
      rw [hl, h_sum_eq_hyp_24, Finset.sum_apply]
    simp only [e]
    exact h
  have hdist : ∀ o (v : Node2), dist (IsAbsZmodPropPred8 S n (a o) Z v) (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l (cf o) U) Z v) ≤ ε := fun o v => by
    have h := sum_eq_lem_2230 S IsConvexMeasureExistsPred82 (ha o) (h_sum_hyp_338 _ (h_card_hyp_30 o)) v
    calc dist (IsAbsZmodPropPred8 S n (a o) Z v) (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l (cf o) U) Z v)
        = √(dist (IsAbsZmodPropPred8 S n (a o) Z v) (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l (cf o) U) Z v) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ = √(∑ i, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n (a o i) (convexMeasureDef_836 l (cf o) U i)) := by rw [h]
      _ ≤ ε := Real.sqrt_le_sqrt (h_le_hyp_7908 o)
  have hdiag : ∀ e e' : ι → Fin (r + 1) → ℕ → ℝ≥0, (∀ k, IsConvexMeasureEqZeroPred4 n (e k)) → (∀ k, IsConvexMeasureEqZeroPred4 n (e' k)) →
      primeSumPrimeDef p n (convexMeasureDef_836 l e U) (convexMeasureDef_836 l e' U) = ∑ k, primeSumPrimeDef p n (convexMeasureDef_830 (e k) (U k)) (convexMeasureDef_830 (e' k) (U k)) := by
    intro e e' he matrix_linear_eq_zero_lem_1192
    rw [convex_measure_eq_of_measurable_lem_80 l (fun k _ => he k) (fun k _ => h_step_hyp_16730 k) (fun k _ => hUI k) (h_sum_hyp_338 e' matrix_linear_eq_zero_lem_1192), hl, h_eq_hyp_1612]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [convex_measure_eq_of_measurable_lem_170 l (fun k _ => matrix_linear_eq_zero_lem_1192 k) (fun k _ => h_step_hyp_16730 k) (fun k _ => hUI k) (h_step_hyp_44822 _ (he k) k), hl,
      h_eq_hyp_1612]
    refine Finset.sum_eq_single k (fun k' _ hk' => convex_measure_eq_zero_of_disjoint_lem_8 (prop_fld_1338 (Ne.symm hk')) _ _) (by simp)
  have h_eq_hyp_7156 : ∀ k, ∃ F : ℤ → (Fin (r + 1) → ℕ → ℝ≥0) → CurveReduction p W.M,
      (∀ v₀ c, IsConvexMeasureEqZeroPred4 n c → ZmodStruct46 S n (U k) Z v₀ c (F v₀ c)) ∧
      ∀ v₀ c h_step_hyp_40932 c', IsConvexMeasureEqZeroPred4 n c → IsConvexMeasureEqZeroPred4 n c' → IsConvexMeasureLePred148 p (convexMeasureDef_830 c' (U k)) →
        tensorLiouvilleDef_126 (F v₀ c) (F h_step_hyp_40932 c') = primeSumPrimeDef p n (convexMeasureDef_830 c (U k)) (convexMeasureDef_830 c' (U k)) := fun k => by
    obtain ⟨lam, ok⟩ := (hUp k).2.2
    exact log_lt_lem_50 S hW (hUp k).1 (hUI k) ok IsConvexMeasureExistsPred82 hn
  choose F h_has_deriv_hyp_4 hFi using h_eq_hyp_7156
  set c : ι → Fin (r + 1) → ℕ → ℝ≥0 := cf none with hc
  have h_mem_hyp_3966 : ∀ k, IsConvexMeasureLePred148 p (convexMeasureDef_830 (c k) (U k)) := fun k => convex_measure_prop_lem_1192 h_step_hyp_6148 (h_step_hyp_37714 k) (U k)
  set T : ι → CurveReduction p W.M := fun k => F k 0 (c k) with hT
  have h_tendsto_hyp_58 : ∀ k, ZmodStruct46 S n (U k) Z 0 (c k) (T k) := fun k => h_has_deriv_hyp_4 k 0 (c k) (h_card_hyp_30 none k)
  obtain ⟨hfin, matrix_linear_eq_lem_5466, hfix, h_sum_hyp_364, h_step_hyp_17746⟩ := convex_measure_le_of_disjoint_lem_6 S IsConvexMeasureExistsPred82 l h_step_hyp_22586 (fun k _ => (hUp k).1) (fun k _ => hUI k)
    h_disjoint_ne_hyp_4 (fun k _ => h_card_hyp_30 none k) (fun k _ => h_mem_hyp_3966 k) (fun k _ => h_tendsto_hyp_58 k)
  set η := convexMeasureDef_442 l T with hη
  have h_step_hyp_9950 : ∀ ξ : CurveReduction p W.M, ∑ k, tensorLiouvilleDef_126 ξ (T k) ≤ tensorLiouvilleDef_126 ξ η := fun ξ => by
    have h := h_step_hyp_17746 ξ
    rwa [hl, h_eq_hyp_1612] at h
  have h_lt_hyp_1728 : ∀ k (u : W.M.F), ConvexMeasureNs956 u → 0 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) (T k) := fun k => (h_tendsto_hyp_58 k).pos
  have h_lt_hyp_260 : ∀ u : W.M.F, ConvexMeasureNs956 u → 0 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) η := fun u hu =>
    (Finset.sum_nonneg fun k _ => h_lt_hyp_1728 k u hu).trans (h_step_hyp_9950 _)
  have h_le_hyp_8626 : norm_integral_eq_of_measurable_lem η ≤ h_step_hyp_25420 + ε := by
    have h1 : dist (IsAbsZmodPropPred8 S n σ Z none) (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l c U) Z none) ≤ ε := hdist none none
    rw [← ConvexMeasureNs1422.convex_measure_eq_lem_4080 (ξ := η) (s := Node2.IsConvexMeasureExistsPred2 p none), h_sum_hyp_364 none]
    have h2 := dist_triangle (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l c U) Z none) (IsAbsZmodPropPred8 S n σ Z none) 0
    have e1 : norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l c U) Z none) = dist (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l c U) Z none) 0 := rfl
    have e2 : h_step_hyp_25420 = dist (IsAbsZmodPropPred8 S n σ Z none) 0 := rfl
    rw [dist_comm] at h1
    linarith
  have matrix_linear_exists_lem_288 : ∀ (e : Fin (r + 1) → ℕ → ℝ≥0), IsConvexMeasureEqZeroPred4 n e → ∀ k (v : Node2), ConvexMeasureNs956 (IsAbsZmodPropPred8 S n (convexMeasureDef_830 e (U k)) Z v) :=
    fun e he k v => (abs_eq_lem_228 S (h_step_hyp_44822 e he k) IsConvexMeasureExistsPred82 v).convex_measure_eq_lem_7594 hloc
  have h_step_hyp_1224 : ∀ (b b' : AbsAbsStruct r), IsConvexMeasureEqPred56 n b → IsConvexMeasureEqPred56 n b' → ∀ j,
      primeSumPrimeDef p n (y j) b - primeSumPrimeDef p n (convexMeasureDef_836 l (cf (some j)) U) b' ≤
        ε * norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n b Z none) + (convex_measure_eq_zero_lem_750 + ε) * dist (IsAbsZmodPropPred8 S n b Z none) (IsAbsZmodPropPred8 S n b' Z none) := by
    intro b b' hb hb' j
    rw [← convex_measure_eq_lem_1360 S (hy j) hb IsConvexMeasureExistsPred82 none, ← convex_measure_eq_lem_1360 S (h_sum_hyp_338 _ (h_card_hyp_30 (some j))) hb' IsConvexMeasureExistsPred82 none]
    have h1 := convex_measure_le_lem_96 (IsAbsZmodPropPred8 S n (y j) Z none) (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l (cf (some j)) U) Z none)
      (IsAbsZmodPropPred8 S n b Z none) (IsAbsZmodPropPred8 S n b' Z none)
    have h2 : dist (IsAbsZmodPropPred8 S n (y j) Z none) (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l (cf (some j)) U) Z none) ≤ ε := hdist (some j) none
    have h3 : norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l (cf (some j)) U) Z none) ≤ convex_measure_eq_zero_lem_750 + ε := by
      have h4 := dist_triangle (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l (cf (some j)) U) Z none) (IsAbsZmodPropPred8 S n (y j) Z none) 0
      have e1 : norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l (cf (some j)) U) Z none) =
          dist (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l (cf (some j)) U) Z none) 0 := rfl
      have e2 : norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n (y j) Z none) = dist (IsAbsZmodPropPred8 S n (y j) Z none) 0 := rfl
      rw [dist_comm] at h2
      linarith [hny j none]
    have h5 := mul_le_mul_of_nonneg_right h2 (convex_measure_eq_zero_lem_728 (IsAbsZmodPropPred8 S n b Z none))
    have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_right h3 (dist_nonneg (x := IsAbsZmodPropPred8 S n b Z none) (y := IsAbsZmodPropPred8 S n b' Z none))
    linarith
  refine ⟨⟨η, hfin, hfix, ?_, h_lt_hyp_260, ?_, ?_, ?_, ?_⟩⟩
  ·
    intro v
    have h1 : dist (IsAbsZmodPropPred8 S n σ Z v) (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l c U) Z v) ≤ ε := hdist none v
    have h2 : η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (v.IsSubmoduleIffPred p)) = IsAbsZmodPropPred8 S n (convexMeasureDef_836 l c U) Z v := h_sum_hyp_364 v
    rw [h2, dist_comm]
    exact h1.trans ((le_mul_of_one_le_right hε0 (by rw [hM]; linarith)).trans h_le_hyp_3812)
  ·
    intro B
    have h1 := h_step_hyp_9950 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.mvpoly_poly_eq_lem_14 W))
    have h2 : ∑ k, -sumPrimeDef_8 p n (convexMeasureDef_830 (c k) (U k)) ≤ ∑ k, tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.mvpoly_poly_eq_lem_14 W)) (T k) :=
      Finset.sum_le_sum fun k _ => (h_tendsto_hyp_58 k).neg B
    have h3 : sumPrimeDef_8 p n (convexMeasureDef_836 l c U) = ∑ k, sumPrimeDef_8 p n (convexMeasureDef_830 (c k) (U k)) := by
      rw [convex_measure_eq_of_measurable_lem_132 l (fun k _ => h_card_hyp_30 none k) (fun k _ => h_step_hyp_16730 k) (fun k _ => hUI k), hl, h_eq_hyp_1612]
    have h4 := h_le_hyp_10896 (convexMeasureDef_836 l c U) σ (h_sum_hyp_338 _ (h_card_hyp_30 none)) hσ
    have h5 : √(∑ i, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n (σ i) (convexMeasureDef_836 l c U i)) ≤ ε := Real.sqrt_le_sqrt (h_le_hyp_7908 none)
    have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left h5 h_step_hyp_43482
    have h7 := mvpoly_poly_supp_mem_lem_114 convexMeasureDef_726 (by rw [hM]; linarith)
    rw [Finset.sum_neg_distrib] at h2
    linarith
  ·
    have h1 : ∑ k, (T k).matrix_linear_le_lem_12 ≤ ∑ k, sumPrimeDef_10 p n (convexMeasureDef_830 (c k) (U k)) :=
      Finset.sum_le_sum fun k _ => (h_tendsto_hyp_58 k).dg (h_mem_hyp_3966 k).1
    have h0 : (l.map fun k => (T k).matrix_linear_le_lem_12).sum = ∑ k, (T k).matrix_linear_le_lem_12 := by rw [hl, h_eq_hyp_1612]
    have h3 : sumPrimeDef_10 p n (convexMeasureDef_836 l c U) = ∑ k, sumPrimeDef_10 p n (convexMeasureDef_830 (c k) (U k)) := by
      rw [convex_measure_eq_of_measurable_lem_78 l (fun k _ => h_card_hyp_30 none k) (fun k _ => h_step_hyp_16730 k) (fun k _ => hUI k), hl, h_eq_hyp_1612]
    have h4 := h_step_hyp_15468 (convexMeasureDef_836 l c U) σ (h_sum_hyp_338 _ (h_card_hyp_30 none)) hσ
    have h5 : √(∑ i, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n (σ i) (convexMeasureDef_836 l c U i)) ≤ ε := Real.sqrt_le_sqrt (h_le_hyp_7908 none)
    have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left h5 h_step_hyp_718
    have h7 := mvpoly_poly_supp_mem_lem_114 combinatoricsGraphDef_198 (by rw [hM]; linarith)
    rw [h0] at matrix_linear_eq_lem_5466
    linarith
  ·
    intro j h_eq_hyp_7536 v
    have h_eq_hyp_4166 : ∀ k, ConvexMeasureNs1216 p (convexMeasureDef_830 (cf (some j) k) (U k)) := fun k => convex_measure_prop_lem_324 h_eq_hyp_7536 (h_step_hyp_37714 k) (U k)
    have h_step_hyp_18690 : dist (IsAbsZmodPropPred8 S n (y j) Z v) (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l (cf (some j)) U) Z v) ≤ ε := hdist (some j) v
    have h1 : tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l (cf (some j)) U) Z v)) η -
        tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (IsAbsZmodPropPred8 S n (y j) Z v)) η ≤ norm_integral_eq_of_measurable_lem η * ε := by
      have h := abs_le_lem_896 η (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l (cf (some j)) U) Z v))
        (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) (IsAbsZmodPropPred8 S n (y j) Z v))
      rw [convex_measure_eq_lem_5588, convex_measure_eq_lem_500 η, convex_measure_eq_lem_500 η, dist_comm] at h
      have h' := (abs_le.1 h).2
      have h'' := mul_le_mul_of_nonneg_left h_step_hyp_18690 (convex_measure_eq_zero_lem_728 η)
      linarith
    have h_eq_hyp_1834 := convex_measure_eq_of_measurable_lem_168 S IsConvexMeasureExistsPred82 l (fun k _ => h_card_hyp_30 (some j) k) (fun k _ => h_step_hyp_16730 k) (fun k _ => hUI k) v
    have h2 : ∀ k, primePrimeDef_12 p n (convexMeasureDef_830 (cf (some j) k) (U k)) (convexMeasureDef_830 (c k) (U k)) ≤
        tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l (cf (some j)) U) Z v)) (T k) := fun k => by
      rw [h_eq_hyp_1834]
      refine le_trans ?_ (convex_measure_le_lem_2744 l (fun k' => IsAbsZmodPropPred8 S n (convexMeasureDef_830 (cf (some j) k') (U k')) Z v) (T k))
      rw [hl, h_eq_hyp_1612]
      have hg := (h_tendsto_hyp_58 k).gen (h_mem_hyp_3966 k).1 (cf (some j) k) (h_card_hyp_30 (some j) k) (h_eq_hyp_4166 k) v
      rw [← hg]
      exact Finset.single_le_sum
        (f := fun k' => tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) (IsAbsZmodPropPred8 S n (convexMeasureDef_830 (cf (some j) k') (U k')) Z v)) (T k))
        (fun k' _ => h_lt_hyp_1728 k _ (matrix_linear_exists_lem_288 _ (h_card_hyp_30 (some j) k') k' v)) (Finset.mem_univ k)
    have h3 := h_step_hyp_9950 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l (cf (some j)) U) Z v))
    have h4 : primePrimeDef_12 p n (convexMeasureDef_836 l (cf (some j)) U) (convexMeasureDef_836 l c U) =
        ∑ k, primePrimeDef_12 p n (convexMeasureDef_830 (cf (some j) k) (U k)) (convexMeasureDef_830 (c k) (U k)) := by
      have h_step_hyp_41694 : ∀ k, IsConvexMeasureEqZeroPred4 n (c k ∘ Fin.rev) := fun k =>
        ⟨fun i => (h_card_hyp_30 none k).1 (Fin.rev i), fun i m hm => (h_card_hyp_30 none k).2 (Fin.rev i) m hm⟩
      show primeSumPrimeDef p n (convexMeasureDef_836 l (cf (some j)) U) (convexMeasureDef_836 l c U ∘ Fin.rev) = _
      rw [convex_measure_eq_lem_5972, hdiag _ _ (h_card_hyp_30 (some j)) h_step_hyp_41694]
      rfl
    have h5 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h2 k
    have h_step_hyp_32032 : IsConvexMeasureEqPred56 n (convexMeasureDef_836 l c U ∘ Fin.rev) := fun i => h_sum_hyp_338 _ (h_card_hyp_30 none) (Fin.rev i)
    have core_arithmetic_eq_lem_23628 := h_step_hyp_1224 (σ ∘ Fin.rev) (convexMeasureDef_836 l c U ∘ Fin.rev) h_step_hyp_59072 h_step_hyp_32032 j
    rw [← h_le_hyp_9232] at core_arithmetic_eq_lem_23628
    have h7 : dist (IsAbsZmodPropPred8 S n (σ ∘ Fin.rev) Z none) (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l c U ∘ Fin.rev) Z none) ≤ ε := by
      have h := sum_eq_lem_2230 S IsConvexMeasureExistsPred82 h_step_hyp_59072 h_step_hyp_32032 none
      have e : ∑ i, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n ((σ ∘ Fin.rev) i) ((convexMeasureDef_836 l c U ∘ Fin.rev) i) =
          ∑ i, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n (σ i) (convexMeasureDef_836 l c U i) :=
        Equiv.sum_comp Fin.revPerm (fun i => AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n (σ i) (convexMeasureDef_836 l c U i))
      calc dist (IsAbsZmodPropPred8 S n (σ ∘ Fin.rev) Z none) (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l c U ∘ Fin.rev) Z none)
          = √(dist (IsAbsZmodPropPred8 S n (σ ∘ Fin.rev) Z none) (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l c U ∘ Fin.rev) Z none) ^ 2) :=
            (Real.sqrt_sq dist_nonneg).symm
        _ = √(∑ i, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n (σ i) (convexMeasureDef_836 l c U i)) := by rw [h, e]
        _ ≤ ε := Real.sqrt_le_sqrt (h_le_hyp_7908 none)
    have h_dvd_hyp_98 := mul_le_mul_of_nonneg_left h7 (by linarith : (0 : ℝ) ≤ convex_measure_eq_zero_lem_750 + ε)
    have h_eq_hyp_32 := mul_le_mul_of_nonneg_right h_le_hyp_8626 hε0
    have h_step_hyp_48100 := mvpoly_poly_supp_mem_lem_114 (h_step_hyp_54634 + convex_measure_eq_zero_lem_750 + h_step_hyp_25420 + 2) (by rw [hM]; linarith)
    show primePrimeDef_12 p n (y j) σ - δ ≤ _
    have e1 : primePrimeDef_12 p n (y j) σ = primeSumPrimeDef p n (y j) (σ ∘ Fin.rev) := rfl
    have e2 : primePrimeDef_12 p n (convexMeasureDef_836 l (cf (some j)) U) (convexMeasureDef_836 l c U) =
        primeSumPrimeDef p n (convexMeasureDef_836 l (cf (some j)) U) (convexMeasureDef_836 l c U ∘ Fin.rev) := rfl
    rw [e1]
    rw [e2] at h4
    linarith
  ·
    intro j val_fld_2332 v core_arithmetic_eq_lem_15176
    show primeSumPrimeDef p n (y j) σ - δ ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 (Node2.IsConvexMeasureExistsPred2 p v) (IsAbsZmodPropPred8 S n (y j) Z v) η
    have h_ne_zero_hyp_1196 : ∀ k, c k ≠ 0 → IsPrimeLePred16 p (artinGaloisDef_1432 (U k)) (convexMeasureDef_830 (cf (some j) k) (U k)) := fun k hk => by
      apply convex_measure_prop_lem_1144 (h_step_hyp_37714 k)
      intro i m
      apply val_fld_2332 i m (μ k) (h_step_hyp_37714 k)
      by_contra coeff_ne_zero_of_val_lem
      simp only [not_exists, ne_eq, not_not] at coeff_ne_zero_of_val_lem
      apply hk
      funext i' m'
      show σ i' m' (μ k) / (μ k).toNNReal = 0
      rw [coeff_ne_zero_of_val_lem i' m', zero_div]
    have hτ : ∀ (v' : ℤ) k, primeSumPrimeDef p n (convexMeasureDef_830 (cf (some j) k) (U k)) (convexMeasureDef_830 (c k) (U k)) ≤ tensorLiouvilleDef_126 (F k v' (cf (some j) k)) η :=
      fun v' k => by
        have h1 := h_step_hyp_9950 (F k v' (cf (some j) k))
        have h2 : ∀ k', 0 ≤ tensorLiouvilleDef_126 (F k v' (cf (some j) k)) (T k') := fun k' =>
          convex_measure_le_lem_2406 hloc (h_has_deriv_hyp_4 k v' (cf (some j) k) (h_card_hyp_30 (some j) k)).fix (h_lt_hyp_1728 k')
        have h3 := Finset.single_le_sum (f := fun k' => tensorLiouvilleDef_126 (F k v' (cf (some j) k)) (T k'))
          (fun k' _ => h2 k') (Finset.mem_univ k)
        have h4 := hFi k v' (cf (some j) k) 0 (c k) (h_card_hyp_30 (some j) k) (h_card_hyp_30 none k) (h_mem_hyp_3966 k)
        have h5 : tensorLiouvilleDef_126 (F k v' (cf (some j) k)) (T k) = primeSumPrimeDef p n (convexMeasureDef_830 (cf (some j) k) (U k)) (convexMeasureDef_830 (c k) (U k)) := h4
        linarith
    set P : Finset ι := Finset.univ.filter fun k => c k ≠ 0 with hP
    set Q : Finset ι := Finset.univ.filter fun k => ¬ c k ≠ 0 with hQ
    have hPc : ∀ k ∈ P.toList, c k ≠ 0 := fun k hk => (Finset.mem_filter.1 (Finset.mem_toList.1 hk)).2
    have h_sum_mem_hyp_80 : ∑ k ∈ P, primeSumPrimeDef p n (convexMeasureDef_830 (cf (some j) k) (U k)) (convexMeasureDef_830 (c k) (U k)) ≤
        ConvexMeasureNs1422.convex_measure_le_lem_46 (Node2.IsConvexMeasureExistsPred2 p v) (IsAbsZmodPropPred8 S n (convexMeasureDef_836 P.toList (cf (some j)) U) Z v) η := by
      rcases v with _ | v'
      · have hfy := core_arithmetic_eq_lem_15176 rfl
        have h_eq_hyp_4166 : ∀ k, ConvexMeasureNs1216 p (convexMeasureDef_830 (cf (some j) k) (U k)) := fun k => convex_measure_prop_lem_324 hfy (h_step_hyp_37714 k) (U k)
        have h := convex_measure_prop_of_disjoint_lem_24 S hW IsConvexMeasureExistsPred82 P.toList (Finset.nodup_toList _) (fun k _ => (hUp k).1)
          (fun k _ => hUI k) (fun k _ k' _ h => prop_fld_1338 h) (fun k _ => h_card_hyp_30 (some j) k) (fun k _ => h_eq_hyp_4166 k)
          (fun k hk => h_ne_zero_hyp_1196 k (hPc k hk)) (v := 0) (τ := fun k => F k 0 (cf (some j) k))
          (fun k _ => h_has_deriv_hyp_4 k 0 (cf (some j) k) (h_card_hyp_30 (some j) k)) hfin
        rw [h_eq_hyp_1612] at h
        exact le_trans (Finset.sum_le_sum fun k _ => hτ 0 k) h
      · have h := convex_measure_eq_of_disjoint_lem_60 S hW IsConvexMeasureExistsPred82 P.toList (Finset.nodup_toList _) (fun k _ => (hUp k).1)
          (fun k _ => hUI k) (fun k _ k' _ h => prop_fld_1338 h) (fun k _ => h_card_hyp_30 (some j) k)
          (fun k hk => h_ne_zero_hyp_1196 k (hPc k hk)) (v := v') (τ := fun k => F k v' (cf (some j) k))
          (fun k _ => h_has_deriv_hyp_4 k v' (cf (some j) k) (h_card_hyp_30 (some j) k)) hfin
        rw [h_eq_hyp_1612] at h
        exact le_trans (Finset.sum_le_sum fun k _ => hτ v' k) h
    have hsplit : convexMeasureDef_836 l (cf (some j)) U = convexMeasureDef_836 P.toList (cf (some j)) U + convexMeasureDef_836 Q.toList (cf (some j)) U := by
      simp only [convexMeasureDef_836]
      rw [hl, h_sum_eq_hyp_24, h_sum_eq_hyp_24, h_sum_eq_hyp_24]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h_eq_hyp_2854 : ∀ s : Finset ι, IsConvexMeasureEqPred56 n (convexMeasureDef_836 s.toList (cf (some j)) U) := fun s =>
      convex_measure_prop_of_measurable_lem_42 _ (fun k _ => h_card_hyp_30 (some j) k) (fun k _ => h_step_hyp_16730 k) (fun k _ => hUI k)
    have h_step_hyp_50318 := h_eq_hyp_2854 P
    have h_step_hyp_55370 := h_eq_hyp_2854 Q
    have matrix_linear_le_lem_250 := convex_measure_eq_lem_5826 S h_step_hyp_50318 h_step_hyp_55370 IsConvexMeasureExistsPred82 v
    have prod_prop_lem := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 (ξ := η) (s := Node2.IsConvexMeasureExistsPred2 p v) (z := IsAbsZmodPropPred8 S n (convexMeasureDef_836 P.toList (cf (some j)) U) Z v)
      (z' := IsAbsZmodPropPred8 S n (convexMeasureDef_836 Q.toList (cf (some j)) U) Z v)
    have h_lt_hyp_742 := h_lt_hyp_260 _ ((abs_eq_lem_228 S h_step_hyp_55370 IsConvexMeasureExistsPred82 v).convex_measure_eq_lem_7594 hloc)
    rw [← matrix_linear_le_lem_250, ← hsplit] at prod_prop_lem
    have h_step_hyp_31388 : ∑ k ∈ P, primeSumPrimeDef p n (convexMeasureDef_830 (cf (some j) k) (U k)) (convexMeasureDef_830 (c k) (U k)) =
        primeSumPrimeDef p n (convexMeasureDef_836 l (cf (some j)) U) (convexMeasureDef_836 l c U) := by
      rw [hdiag _ _ (h_card_hyp_30 (some j)) (h_card_hyp_30 none), hP]
      refine Finset.sum_filter_of_ne fun k _ coeff_ne_zero_of_val_lem => ?_
      intro h_eq_hyp_9468
      apply coeff_ne_zero_of_val_lem
      rw [h_eq_hyp_9468]
      simp [primeSumPrimeDef, AnalyticZeroFree.Cone.matrixMatrixDef_4, convexMeasureDef_830, primeIntegralPrimeDef, AnalyticZeroFree.core_arithmetic_prop_lem_2]
    have hlip := ConvexMeasureNs1422.matrix_linear_le_lem_2242 (ξ := η) (s := Node2.IsConvexMeasureExistsPred2 p v) (z := IsAbsZmodPropPred8 S n (convexMeasureDef_836 l (cf (some j)) U) Z v)
      (z' := IsAbsZmodPropPred8 S n (y j) Z v)
    have h_step_hyp_18690 : dist (IsAbsZmodPropPred8 S n (y j) Z v) (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l (cf (some j)) U) Z v) ≤ ε := hdist (some j) v
    rw [dist_comm] at hlip
    have hm1 := mul_le_mul_of_nonneg_right h_step_hyp_18690 (convex_measure_eq_zero_lem_728 η)
    have matrix_linear_eq_zero_lem_508 := mul_le_mul_of_nonneg_left h_le_hyp_8626 hε0
    have core_arithmetic_eq_lem_23628 := h_step_hyp_1224 σ (convexMeasureDef_836 l c U) hσ (h_sum_hyp_338 _ (h_card_hyp_30 none)) j
    rw [← h_eq_hyp_1136] at core_arithmetic_eq_lem_23628
    have h7 : dist (IsAbsZmodPropPred8 S n σ Z none) (IsAbsZmodPropPred8 S n (convexMeasureDef_836 l c U) Z none) ≤ ε := hdist none none
    have h_dvd_hyp_98 := mul_le_mul_of_nonneg_left h7 (by linarith : (0 : ℝ) ≤ convex_measure_eq_zero_lem_750 + ε)
    have h_step_hyp_48100 := mvpoly_poly_supp_mem_lem_114 (2 * h_step_hyp_25420 + convex_measure_eq_zero_lem_750 + 2) (by rw [hM]; linarith)
    linarith

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs2076

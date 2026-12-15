module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ConvexMeasureNs362ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.AnalyticZeroFreeMvpolyPolySum
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
public import Proofs.ConvexMeasure.ConvexMeasureNs2096ConvexMeasureLePart2
public import Proofs.MatrixLinear.ConvexMeasureNs1308MatrixLinearLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs210Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs362.ConvexMeasureNs1118

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_eq_lem_7008 (g : convexMeasureDef_312) (R : ℕ) (y : w.A.M.F) : g • ConvexMeasureNs2026.convex_measure_eq_lem_3002 R y = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (g • y) := by
  have e : ∀ u : w.A.M.F, g • u = w.A.matrix_linear_eq_lem_120 g u := fun _ => rfl
  apply FilteredRingGrading.ext
  funext a
  rw [e, e, ConvexMeasureNs210.convex_measure_eq_lem_2926]
  simp only [ConvexMeasureNs2026.convex_measure_eq_lem_3002, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_le_lem_2954]
  split_ifs
  · exact (w.A.act.hom g).matrix_linear_eq_lem_13016
  · rw [ConvexMeasureNs210.convex_measure_eq_lem_2926]
  · exact (w.A.act.hom g).matrix_linear_eq_lem_9968

theorem convex_measure_eq_lem_5608 {Γ : Type} {Z : towerBound → Γ} {y : w.A.M.F} (h : ConvexMeasureConeNs2 Z y) (R : ℕ) : ConvexMeasureConeNs2 Z (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R y) :=
  fun g hg => by rw [convex_measure_eq_lem_7008, h g hg]

theorem convex_measure_eq_lem_1416 {Γ : Type} {Z : towerBound → Γ} {y : w.A.M.F} (h : ConvexMeasureConeNs2 Z y) (c : ℝ≥0) : ConvexMeasureConeNs2 Z (c • y) :=
  (closed_abs_eq_lem_2 Z).1.smul c y h

theorem core_arithmetic_le_lem_1752 (x y : w.A.M.F) : (x ⊞₂ y).matrix_linear_eq_lem_3254 = x.matrix_linear_eq_lem_3254 ⊞₂ y.matrix_linear_eq_lem_3254 := by
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  simp only [FilteredRingGrading.matrix_linear_eq_lem_3254]
  rw [FilteredRingGrading.convex_measure_eq_lem_1062, neg_add, ← FilteredRingGrading.convex_measure_eq_lem_364, ← FilteredRingGrading.convex_measure_eq_lem_6664, convex_measure_eq_lem_5090, ← FilteredRingGrading.convex_measure_eq_lem_6664,
    convex_measure_eq_lem_5090]

theorem convex_measure_eq_lem_4890 {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) : (core_arithmetic_prop_lem_1546 s u).matrix_linear_eq_lem_3254 = core_arithmetic_prop_lem_1546 s fun i => (u i).matrix_linear_eq_lem_3254 := by
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  unfold core_arithmetic_prop_lem_1546
  induction s.toList with
  | nil => simpa using FilteredRingGrading.convex_measure_eq_zero_lem_720
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, core_arithmetic_le_lem_1752, ih]

theorem convex_measure_eq_zero_of_matrix_det_lem {k : ℕ} {submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v w => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 w 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 w 0 0 ≠ 0) (R : ℕ)
    (h : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 ((fun _ => (0 : w.A.M.F)) v) R) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun _ => (0 : w.A.M.F)) R h).matrixLinearDef_38.convex_measure_eq_lem_120 p = 0 := by
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  set CoreArithmeticNs646 := matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun _ => (0 : w.A.M.F)) 0 (fun _ => ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20) with hD0
  have h1 := ConvexMeasureNs2026.sum_le_lem_754 (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun _ => (0 : w.A.M.F)) R h) CoreArithmeticNs646 rfl p hp
  have h_eq_hyp_8490 : dist ((matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun _ => (0 : w.A.M.F)) R h).matrixLinearDef_38.convex_measure_eq_lem_120 p) (CoreArithmeticNs646.matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ 0 := by
    refine h1.trans (le_of_eq ?_)
    simp [hD0, matrixDetDef_40]
  have h2 := ConvexMeasureNs2026.Data2.convex_measure_eq_lem_882 CoreArithmeticNs646 hp
  have h_eq_hyp_1778 : CoreArithmeticNs646.PolynomialRingsNs1248 = 0 := by simp [hD0, matrixDetDef_40, ConvexMeasureNs2026.Data2.PolynomialRingsNs1248]
  rw [h_eq_hyp_1778] at h2
  have h2' := AnalyticZeroFree.matrix_linear_le_lem_470 h2
  rw [Nat.cast_zero] at h2'
  have h3 := ConvexMeasureNs2096.convex_measure_le_lem_708 hm le_rfl h2'
  have h4 : CoreArithmeticNs646.matrixLinearDef_38.convex_measure_eq_lem_120 p = 0 := by
    rw [← convex_measure_iff_lem_82]
    exact le_antisymm (by exact_mod_cast h3) (dist_nonneg)
  have h5 := dist_le_zero.1 h_eq_hyp_8490
  rw [h5, h4]

theorem convex_measure_prop_lem_336 {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (hu : ConvexMeasureExactNs u (R / t)) :
    ConvexMeasureExactNs (t • u) R := by
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  refine ⟨?_, fun a ha => ?_⟩
  · rw [FilteredRingGrading.convex_measure_eq_lem_7182 (ne_of_gt ht)]
    convert h1 using 2
    field_simp
  · rw [FilteredRingGrading.convex_measure_eq_lem_7182 (ne_of_gt ht)]
    apply h2
    exact (lt_div_iff₀ matrix_linear_exists_lem_1318).2 (by rw [div_mul_cancel₀ _ matrix_linear_exists_lem_1318.ne']; exact ha)

theorem convex_measure_le_lem_3130 {a u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ} (hu : ConvexMeasureExactNs u (R / t))
    (hd : dist u a ≤ o) : dist (t • a) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • a)) ≤ 2 * (t * o) + 1 := by
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have hc : (t • u).convex_measure_le_lem_8 (R : ℝ≥0) = t • u := ConvexMeasureExactNs.convex_measure_le_lem_2782 (by exact_mod_cast convex_measure_prop_lem_336 ht hu)
  have h1 : dist (t • a) (t • u) ≤ t * o := by
    rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left hd t.2
  have h2 : dist (t • u) ((t • a).convex_measure_le_lem_8 (R : ℝ≥0)) ≤ t * o := by
    have h := (FilteredRingGrading.abs_integral_eq_lem_10 (R : ℝ≥0)).dist_le_mul (t • u) (t • a)
    rw [hc] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans (by rw [dist_comm]; exact h1)
  have h3 : dist ((t • a).convex_measure_le_lem_8 (R : ℝ≥0)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • a)) ≤ 1 := by
    have h := FilteredRingGrading.convex_measure_le_lem_3330 (δ := 1) (θ := 0) one_pos ((t • a).convex_measure_le_lem_8 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h
    exact h
  have := dist_triangle4 (t • a) (t • u) ((t • a).convex_measure_le_lem_8 (R : ℝ≥0)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • a))
  linarith

theorem card_prop_lem_86 {σ : Type} (s : Finset σ) {u : σ → w.A.M.F} {R : ℕ} (hu : ∀ α, ConvexMeasureNs2026.ConvexMeasureNs836 (u α) R) :
    ConvexMeasureNs2026.ConvexMeasureNs836 (core_arithmetic_prop_lem_1546 s u) (s.card * R) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.length_toList]
  induction s.toList with
  | nil => simpa using ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    have := (hu a).box ih
    convert this using 1
    ring


theorem card_le_lem_896 {σ : Type} (s : Finset σ) {a u : σ → w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ}
    (h_eq_hyp_1778 : s.card * R' ≤ R) {o : ℝ} (hu : ∀ α, ConvexMeasureExactNs (u α) (R' / t))
    (hd : ∀ α, dist (u α) (a α) ≤ o) :
    dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • core_arithmetic_prop_lem_1546 s a)) (core_arithmetic_prop_lem_1546 s fun α => ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • a α)) ≤
      s.card * (2 * (t * o) + 3) := by
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have h0 : ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (0 : w.A.M.F) = 0 := (ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20.mono (Nat.zero_le R)).convex_measure_eq_lem_3002
    simp [convex_measure_eq_zero_lem_830, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, h0]
  · set S := core_arithmetic_prop_lem_1546 s fun α => ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • a α) with h_step_hyp_43226
    set X := t • core_arithmetic_prop_lem_1546 s a with hX
    have hS : ConvexMeasureNs2026.ConvexMeasureNs836 S R := (card_prop_lem_86 s fun α => ConvexMeasureNs2026.convex_measure_eq_lem_1544 R' _).mono h_eq_hyp_1778
    have h_card_hyp_122 : ConvexMeasureNs2026.convex_measure_eq_lem_3002 R S = S := hS.convex_measure_eq_lem_3002
    have e1 : dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R X) (X.convex_measure_le_lem_8 (R : ℝ≥0)) ≤ 1 := by
      have h := FilteredRingGrading.convex_measure_le_lem_3330 (δ := 1) (θ := 0) one_pos (X.convex_measure_le_lem_8 (R : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h
      rw [dist_comm]
      exact h
    have e2 : dist (X.convex_measure_le_lem_8 (R : ℝ≥0)) (S.convex_measure_le_lem_8 (R : ℝ≥0)) ≤ dist X S := by
      have h := (FilteredRingGrading.abs_integral_eq_lem_10 (R : ℝ≥0)).dist_le_mul X S
      simpa only [NNReal.coe_one, one_mul] using h
    have matrix_linear_eq_lem_9940 : dist (S.convex_measure_le_lem_8 (R : ℝ≥0)) S ≤ 1 := by
      have h := FilteredRingGrading.convex_measure_le_lem_3330 (δ := 1) (θ := 0) one_pos (S.convex_measure_le_lem_8 (R : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h
      have h' : (S.convex_measure_le_lem_8 (R : ℝ≥0)).convex_measure_prop_lem 1 0 one_pos = S := h_card_hyp_122
      rw [h'] at h
      exact h
    have matrix_linear_eq_lem_662 : dist X S ≤ ∑ α ∈ s, dist (t • a α) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • a α)) := by
      rw [hX, convex_measure_eq_lem_336]
      exact sum_le_lem_206 s _ _
    have matrix_linear_eq_lem_8308 : ∑ α ∈ s, dist (t • a α) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • a α)) ≤ s.card * (2 * (t * o) + 1) := by
      calc _ ≤ ∑ _α ∈ s, (2 * ((t : ℝ) * o) + 1) :=
            Finset.sum_le_sum fun α _ => convex_measure_le_lem_3130 ht (hu α) (hd α)
        _ = s.card * (2 * (t * o) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
    have := dist_triangle4 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R X) (X.convex_measure_le_lem_8 (R : ℝ≥0)) (S.convex_measure_le_lem_8 (R : ℝ≥0)) S
    nlinarith

theorem convex_measure_prop_lem_266 {σ : Type} (l : List σ) {u : σ → w.A.M.F} {R : ℕ} (hu : ∀ α, ConvexMeasureNs2026.ConvexMeasureNs836 (u α) R) :
    ConvexMeasureNs2026.ConvexMeasureNs836 ((l.map u).foldr (· ⊞₂ ·) 0) (l.length * R) := by
  induction l with
  | nil => simpa using ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    have := (hu a).box ih
    convert this using 1
    ring

theorem convex_measure_prop_lem_1536 {σ Γ : Type} (Z : towerBound → Γ) (l : List σ) {u : σ → w.A.M.F} (hu : ∀ α ∈ l, ConvexMeasureConeNs2 Z (u α)) :
    ConvexMeasureConeNs2 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (closed_abs_eq_lem_2 Z).1.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (closed_abs_eq_lem_2 Z).1.box _ (hu a List.mem_cons_self) _ (ih fun α hα => hu α (List.mem_cons_of_mem a hα))

theorem convex_measure_prop_of_inj_lem_34 {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (matrix_linear_exists_lem_288 : IsInjNeZeroPred ν pt)
    {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)] {X : towerBound → ∀ α, Γ' α}
    (hX : MatrixLinearNs1134 X) {convexMeasureDef_462 : Fin k → σ → w.A.M.F} {R' : ℕ} (val_fld_5684 : ∀ v α, ConvexMeasureNs2026.ConvexMeasureNs836 (convexMeasureDef_462 v α) R')
    (hfix : ∀ v α, ConvexMeasureConeNs2 (fun o => X o α) (convexMeasureDef_462 v α)) (l : List σ) (hl : l.Nodup) (PolynomialRingsNs756 : ℕ)
    (hR : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 ((l.map (convexMeasureDef_462 v)).foldr (· ⊞₂ ·) 0) PolynomialRingsNs756) :
    dist ((matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν)
          (fun v => (l.map (convexMeasureDef_462 v)).foldr (· ⊞₂ ·) 0) PolynomialRingsNs756 hR).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((l.map fun α => (matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν)
          (fun v => convexMeasureDef_462 v α) R' (fun v => val_fld_5684 v α)).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))).foldr (· ⊞₂ ·) 0) ≤
      10 * k * l.length := by
  have polynomial_rings_eq_lem_1442 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have hg := matrix_linear_exists_lem_288.1
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  induction l generalizing PolynomialRingsNs756 with
  | nil =>
    have h0 := convex_measure_eq_zero_of_matrix_det_lem (w := w) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν) PolynomialRingsNs756 hR polynomial_rings_eq_lem_1442
    simp only [List.map_nil, List.foldr_nil, List.length_nil, Nat.cast_zero, mul_zero]
    rw [h0, dist_self]
  | cons a l ih =>
    obtain ⟨matrix_linear_ne_zero_lem_686, hl'⟩ := List.nodup_cons.1 hl
    have hy' : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 ((l.map (convexMeasureDef_462 v)).foldr (· ⊞₂ ·) 0) (l.length * R') :=
      fun v => convex_measure_prop_lem_266 l (val_fld_5684 v)
    have hs : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (convexMeasureDef_462 v a ⊞₂ (l.map (convexMeasureDef_462 v)).foldr (· ⊞₂ ·) 0) (R' + l.length * R') :=
      fun v => (val_fld_5684 v a).box (hy' v)
    have h_log_hyp_334 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => X o a) fun o => fun j : {j // j ≠ a} => X o j) := by
      have := convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.piSplitAt a Γ')) X hX
      exact this
    have hX' : ∀ v, ConvexMeasureConeNs2 (fun o => fun j : {j // j ≠ a} => X o j) ((l.map (convexMeasureDef_462 v)).foldr (· ⊞₂ ·) 0) := by
      intro v
      refine convex_measure_prop_lem_1536 _ l fun β hβ => (hfix v β).mono ?_
      have h_mem_hyp_2266 : β ≠ a := fun h => matrix_linear_ne_zero_lem_686 (h ▸ hβ)
      intro o o' h
      exact congrFun h ⟨β, h_mem_hyp_2266⟩
    have matrix_linear_le_lem_250 := convex_measure_eq_of_inj_lem_6 hν matrix_linear_exists_lem_288 h_log_hyp_334 (fun v => val_fld_5684 v a) hy' hs (fun v => hfix v a) hX'
    set q : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with hq
    set F : σ → w.A.M.F := fun α => (matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v))
      (convex_measure_ne_of_inj_lem hν) (fun v => convexMeasureDef_462 v α) R' (fun v => val_fld_5684 v α)).matrixLinearDef_38.convex_measure_eq_lem_120 q with hF
    set D1 := matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν)
      (fun v => ((a :: l).map (convexMeasureDef_462 v)).foldr (· ⊞₂ ·) 0) PolynomialRingsNs756 hR with hD1
    set D2 := matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν)
      (fun v => convexMeasureDef_462 v a ⊞₂ (l.map (convexMeasureDef_462 v)).foldr (· ⊞₂ ·) 0) (R' + l.length * R') hs with val_fld_5152
    set MatrixLinearNs238 := matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν)
      (fun v => (l.map (convexMeasureDef_462 v)).foldr (· ⊞₂ ·) 0) (l.length * R') hy' with val_fld_3162
    have h_step_hyp_10768 : D1.g = D2.g := by rw [hD1, val_fld_5152]; rfl
    have h_step_hyp_57256 : ∀ v, D1.z v = D2.z v := fun v => by rw [hD1, val_fld_5152]; rfl
    have e0 : dist (D1.matrixLinearDef_38.convex_measure_eq_lem_120 q) (D2.matrixLinearDef_38.convex_measure_eq_lem_120 q) ≤ 0 := by
      refine (ConvexMeasureNs2026.sum_le_lem_754 D1 D2 h_step_hyp_10768 q polynomial_rings_eq_lem_1442).trans (le_of_eq ?_)
      simp only [h_step_hyp_57256, dist_self, Finset.sum_const_zero]
    have e1 : dist (MatrixLinearNs238.matrixLinearDef_38.convex_measure_eq_lem_120 q) ((l.map F).foldr (· ⊞₂ ·) 0) ≤ 10 * k * l.length := ih hl' (l.length * R') hy'
    have e2 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (F a) (MatrixLinearNs238.matrixLinearDef_38.convex_measure_eq_lem_120 q) (F a) ((l.map F).foldr (· ⊞₂ ·) 0)
    rw [dist_self, zero_add] at e2
    have h_step_hyp_11686 : dist (D2.matrixLinearDef_38.convex_measure_eq_lem_120 q) (F a ⊞₂ MatrixLinearNs238.matrixLinearDef_38.convex_measure_eq_lem_120 q) ≤ 10 * k := matrix_linear_le_lem_250
    show dist (D1.matrixLinearDef_38.convex_measure_eq_lem_120 q) (((a :: l).map F).foldr (· ⊞₂ ·) 0) ≤ 10 * k * ((a :: l).length : ℕ)
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    have := (dist_triangle4 (D1.matrixLinearDef_38.convex_measure_eq_lem_120 q) (D2.matrixLinearDef_38.convex_measure_eq_lem_120 q) (F a ⊞₂ MatrixLinearNs238.matrixLinearDef_38.convex_measure_eq_lem_120 q)
      (F a ⊞₂ (l.map F).foldr (· ⊞₂ ·) 0)).trans (add_le_add (add_le_add e0 h_step_hyp_11686) (e2.trans e1))
    refine this.trans (le_of_eq ?_)
    push_cast
    ring

end ArtinDedekindLSeries.ConvexMeasureNs362.ConvexMeasureNs1118

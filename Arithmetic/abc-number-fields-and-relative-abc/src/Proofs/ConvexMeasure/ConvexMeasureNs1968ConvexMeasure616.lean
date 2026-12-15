module

public import Proofs.ConvexMeasure.HeightsMatrixLinearNs1734
import Proofs.ConvexMeasure.PlacedTensorLiouvilleCompConvexMeasureLe
import Proofs.ConvexMeasure.CombinatoricsGraphNs794SumExistsPred70

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs1968
open CoreArithmeticNs3666 FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L] {a : ℝ} {k : ℝ≥0} {y u v : FilteredRingGrading L}

def convexMeasureDef_616 (a : ℝ) (k : ℝ≥0) (t : ℝ) : ℝ := min (max (t - a) 0) k

def IsConvexMeasureLePred110 (a : ℝ) (k : ℝ≥0) (t : ℝ) : ℝ := max (min t a) (t + -k)

theorem convex_measure_le_lem_616 (t : ℝ) : 0 ≤ convexMeasureDef_616 a k t ∧ convexMeasureDef_616 a k t ≤ k :=
  ⟨le_min (le_max_right _ _) k.coe_nonneg, min_le_right _ _⟩

theorem convex_measure_eq_lem_1340 : IsConvexMeasureLePred110 a k + convexMeasureDef_616 a k = id := by
  funext t
  have := k.coe_nonneg
  simp only [Pi.add_apply, IsConvexMeasureLePred110, convexMeasureDef_616, id, min_def, max_def]
  split_ifs <;> linarith

theorem convex_measure_eq_lem_3378 : ConvexMeasureNs412 id := ⟨monotone_id, 1, fun t => by simp⟩

theorem convex_measure_eq_lem_1632 (a : ℝ) (k : ℝ≥0) : ConvexMeasureNs412 (convexMeasureDef_616 a k) := by
  refine ⟨fun s t h => by unfold convexMeasureDef_616; gcongr, k, fun t => ?_⟩
  rw [abs_of_nonneg (convex_measure_le_lem_616 t).1]
  exact (convex_measure_le_lem_616 t).2.trans (le_mul_of_one_le_right k.coe_nonneg (by simp))

theorem convex_measure_eq_lem_3780 (a : ℝ) (k : ℝ≥0) : ConvexMeasureNs412 (IsConvexMeasureLePred110 a k) := by
  refine ⟨fun s t h => by unfold IsConvexMeasureLePred110; gcongr, 1 + k, fun t => ?_⟩
  have sum : IsConvexMeasureLePred110 a k t + convexMeasureDef_616 a k t = t := congrFun convex_measure_eq_lem_1340 t
  obtain ⟨h₀, h₁⟩ := convex_measure_le_lem_616 (a := a) (k := k) t
  have := mul_nonneg k.coe_nonneg (abs_nonneg t)
  rw [abs_le]
  constructor <;> nlinarith [le_abs_self t, neg_abs_le t]

theorem convex_measure_eq_lem_7178 (a : ℝ) (k : ℝ≥0) : LipschitzWith 1 (IsConvexMeasureLePred110 a k) := by
  have IsSumZmodLePred8 := (LipschitzWith.id.min_const a).max (isometry_add_right (-(k : ℝ))).lipschitzWith
  rwa [max_self] at IsSumZmodLePred8

def mid (a : ℝ) (k : ℝ≥0) (y : FilteredRingGrading L) : FilteredRingGrading L := comp (convexMeasureDef_616 a k) (convex_measure_eq_lem_1632 a k) y

def IsCombinatoricsGraphLtPred14 (a : ℝ) (k : ℝ≥0) (y : FilteredRingGrading L) : FilteredRingGrading L := comp (IsConvexMeasureLePred110 a k) (convex_measure_eq_lem_3780 a k) y

theorem convex_measure_le_lem_3928 (a : ℝ) (k : ℝ≥0) (y : FilteredRingGrading L) : IsCombinatoricsGraphLtPred14 a k y ⊞₂ mid a k y = y := by
  rw [IsCombinatoricsGraphLtPred14, mid, convex_measure_eq_lem_4556 _ _ _ _ (convex_measure_eq_lem_1340 ▸ convex_measure_eq_lem_3378)]
  simpa only [convex_measure_eq_lem_1340] using convex_measure_eq_lem_92 convex_measure_eq_lem_3378 y

theorem convex_measure_le_lem_3384 (c : ℝ) : (mid a k y).step c = if c ≤ 0 then ⊤ else if c ≤ k then y.step (a + c) else ⊥ := by
  split_ifs with h₀ h₁
  · exact ConvexMeasureNs2082.convex_measure_lt_lem_150 _ _ fun b => h₀.trans (convex_measure_le_lem_616 b).1
  · refine ConvexMeasureNs2082.convex_measure_le_lem_566 _ _ fun b => ?_
    simp only [convexMeasureDef_616, le_min_iff, le_max_iff, h₀, h₁, or_false, and_true, le_sub_iff_add_le']
  · exact ConvexMeasureNs2082.convex_measure_le_lem_762 _ _ fun b => (convex_measure_le_lem_616 b).2.trans_lt (not_le.1 h₁)

theorem convex_measure_le_lem_720 (c : ℝ) : (IsCombinatoricsGraphLtPred14 a k y).step c = if c ≤ a then y.step c else y.step (c + k) := by
  have := k.coe_nonneg
  split_ifs with h
  · refine ConvexMeasureNs2082.convex_measure_le_lem_566 _ _ fun b => ?_
    simp only [IsConvexMeasureLePred110, le_min_iff, le_max_iff, h, and_true, or_iff_left_iff_imp]
    exact fun _ => by linarith
  · refine ConvexMeasureNs2082.convex_measure_le_lem_566 _ _ fun b => ?_
    simp only [IsConvexMeasureLePred110, le_min_iff, le_max_iff, h, and_false, false_or, le_add_neg_iff_add_le]

theorem abs_le_lem_1780 (T : L) (c : ℝ) : (k • propIndicator T).step c = if c ≤ 0 then ⊤ else if c ≤ k then T else ⊥ := by
  obtain rfl | hk := eq_or_ne k 0
  · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_ne_zero_lem_168]
    split_ifs with h₀ h₁
    exacts [rfl, absurd h₁ h₀, rfl]
  · have pos : (0 : ℝ) < k := NNReal.coe_pos.2 hk.bot_lt
    simp only [convex_measure_eq_lem_7182 hk, convex_measure_le_lem_1502, div_le_iff₀ pos, zero_mul, one_mul]

theorem convex_measure_prop_lem_402 : (mid a k y).ConvexMeasureNs78 k where
  low c hc := by rw [convex_measure_le_lem_3384, ite_eq_left (by linarith [k.coe_nonneg])]
  high c hc := by rw [convex_measure_le_lem_3384, ite_eq_right (by linarith [k.coe_nonneg]), ite_eq_right hc.not_ge]

theorem convex_measure_prop_lem_332 {r : ℝ} (h : y.ConvexMeasureNs78 r) : (IsCombinatoricsGraphLtPred14 a k y).ConvexMeasureNs78 (r + k) where
  low c hc := by
    rw [convex_measure_le_lem_720]
    split_ifs <;> exact h.low _ (by linarith [k.coe_nonneg])
  high c hc := by
    rw [convex_measure_le_lem_720]
    split_ifs <;> exact h.high _ (by linarith [k.coe_nonneg])

theorem convex_measure_le_of_abs_lem_2 {r c s : ℝ} (h : y.ConvexMeasureNs78 r) (hc : |c| ≤ s) : (y.convex_measure_eq_lem_126 c).ConvexMeasureNs78 (r + s) :=
  ⟨fun b hb => h.low _ (by linarith [(abs_le.1 hc).1]), fun b hb => h.high _ (by linarith [(abs_le.1 hc).2])⟩

theorem convex_measure_le_lem_2660 (u v : FilteredRingGrading L) : dist (IsCombinatoricsGraphLtPred14 a k u) (IsCombinatoricsGraphLtPred14 a k v) ≤ dist u v := by
  simpa only [IsCombinatoricsGraphLtPred14, NNReal.coe_one, one_mul] using
    (convex_measure_prop_lem_1816 (convex_measure_eq_lem_3780 a k) (convex_measure_eq_lem_7178 a k)).dist_le_mul u v

theorem convex_measure_le_lem_902 {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) :
    dist (mid a k y) (k • propIndicator (y.step j)) ^ 2 ≤ k ^ 2 * (val (y.step a) - val (y.step (a + k))) := by
  have hk := k.coe_nonneg
  have core_arithmetic_eq_of_matrix_lem_476 : ConvexMeasureNs412 fun t => if j ≤ t then (k : ℝ) else 0 := by
    refine ⟨fun s t h => ?_, k, fun t => ?_⟩
    · split_ifs with hs ht ht
      exacts [le_rfl, absurd (hs.trans h) ht, hk, le_rfl]
    · refine le_trans ?_ (le_mul_of_one_le_right hk (by simp))
      split_ifs <;> simp
  have jump : k • propIndicator (y.step j) = comp _ core_arithmetic_eq_of_matrix_lem_476 y := by
    ext c
    rw [abs_le_lem_1780]
    split_ifs with c₀ c₁
    · exact (ConvexMeasureNs2082.convex_measure_lt_lem_150 _ _ fun b => by split_ifs <;> linarith).symm
    · exact (ConvexMeasureNs2082.convex_measure_le_lem_566 _ _ fun b => by split_ifs with hb <;> simp [hb, c₀, c₁]).symm
    · exact (ConvexMeasureNs2082.convex_measure_le_lem_762 _ _ fun b => by split_ifs <;> linarith).symm
  rw [jump, mid, integral_eq_lem_262, ← MatrixLinearNs370.CombinatoricsGraphNs794.convex_measure_eq_lem_734 y (by linarith), mul_comm, ← smul_eq_mul,
    ← integral_indicator_const _ measurableSet_Ico]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_const _).indicator measurableSet_Ico) (.of_forall fun t => ?_)
  obtain ⟨m₀, m₁⟩ := convex_measure_le_lem_616 (a := a) (k := k) t
  by_cases ht : t ∈ Set.Ico a (a + k)
  · rw [Set.indicator_of_mem ht]
    refine sq_le_sq' ?_ ?_ <;> split_ifs <;> linarith
  · rw [Set.indicator_of_notMem ht]
    rcases not_and_or.1 ht with h | h
    · simp [convexMeasureDef_616, max_eq_right (show t - a ≤ 0 by linarith), show ¬j ≤ t by linarith]
    · simp [convexMeasureDef_616, show (k : ℝ) ≤ t - a by linarith, show j ≤ t by linarith]

def ConvexMeasureNs1142 (y u : FilteredRingGrading L) : Prop := ∀ c, u.step c = ⊤ ∨ u.step c = ⊥ ∨ ∃ b, y.step b = u.step c

theorem convex_measure_lt_lem_204 : ConvexMeasureNs1142 y (mid a k y) := fun c => by
  rw [convex_measure_le_lem_3384]
  split_ifs <;> simp

theorem convex_measure_lt_lem_106 : ConvexMeasureNs1142 y (IsCombinatoricsGraphLtPred14 a k y) := fun c => by
  rw [convex_measure_le_lem_720]
  split_ifs <;> simp

theorem ConvexMeasureNs1142.convex_measure_eq_lem_126 (h : ConvexMeasureNs1142 y u) (c : ℝ) : ConvexMeasureNs1142 y (u.convex_measure_eq_lem_126 c) := fun _ => h _

theorem ConvexMeasureNs1142.abs_eq_lem_1500 (h : ConvexMeasureNs1142 y u) (h' : ConvexMeasureNs1142 y v) : IsConvexMeasureLePred70 u v := fun b c => by
  rcases h b with e | e | ⟨s, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' c with e' | e' | ⟨t, e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · rw [← e, ← e']
    exact (le_total t s).imp (fun l => y.anti l) fun l => y.anti l

theorem witt_subspace_le_lem_1156 {r : ℝ≥0} (h : v.ConvexMeasureNs78 r) (u : FilteredRingGrading L) : dist u (u.convex_measure_le_lem_8 r) ≤ 2 * dist u v := by
  have short := (abs_integral_eq_lem_10 r).dist_le_mul u v
  rw [h.convex_measure_le_lem_2782, NNReal.coe_one, one_mul] at short
  linarith [dist_triangle_right u (u.convex_measure_le_lem_8 r) v]

end PlacedTensorLiouville.Heights.ConvexMeasureNs1968

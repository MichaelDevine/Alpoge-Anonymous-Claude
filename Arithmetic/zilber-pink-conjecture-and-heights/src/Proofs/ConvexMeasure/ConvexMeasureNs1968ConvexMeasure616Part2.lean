module
public import Proofs.ConvexMeasure.HeightsMatrixLinearNs1734Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleCompConvexMeasureLePart2
import Proofs.ConvexMeasure.CombinatoricsGraphNs794SumExistsPred70Part2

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
  simp only [Pi.add_apply, id, IsConvexMeasureLePred110, convexMeasureDef_616, max_def, min_def]
  split_ifs <;> linarith [k.coe_nonneg]

theorem convex_measure_eq_lem_3378 : ConvexMeasureNs412 id := ⟨monotone_id, 1, fun t => by simp⟩

theorem convex_measure_eq_lem_1632 (a : ℝ) (k : ℝ≥0) : ConvexMeasureNs412 (convexMeasureDef_616 a k) := by
  refine ⟨fun s t h => by unfold convexMeasureDef_616; gcongr, k, fun t => ?_⟩
  have m := convex_measure_le_lem_616 (a := a) (k := k) t
  rw [abs_of_nonneg m.1]
  nlinarith [mul_nonneg k.coe_nonneg (abs_nonneg t)]

theorem convex_measure_eq_lem_3780 (a : ℝ) (k : ℝ≥0) : ConvexMeasureNs412 (IsConvexMeasureLePred110 a k) := by
  refine ⟨fun s t h => by unfold IsConvexMeasureLePred110; gcongr, 1 + k, fun t => ?_⟩
  have e := congrFun (convex_measure_eq_lem_1340 (a := a) (k := k)) t
  have m := convex_measure_le_lem_616 (a := a) (k := k) t
  simp only [Pi.add_apply, id] at e
  rw [abs_le]
  constructor <;> nlinarith [le_abs_self t, neg_abs_le t, mul_nonneg k.coe_nonneg (abs_nonneg t)]

theorem convex_measure_eq_lem_7178 (a : ℝ) (k : ℝ≥0) : LipschitzWith 1 (IsConvexMeasureLePred110 a k) := by
  rw [show IsConvexMeasureLePred110 a k = fun t => max (min t a) (t + -k) from rfl]
  simpa using (LipschitzWith.id.min_const a).max
    (IsometryEquiv.addRight (-(k : ℝ))).isometry.lipschitzWith

def mid (a : ℝ) (k : ℝ≥0) (y : FilteredRingGrading L) : FilteredRingGrading L := comp (convexMeasureDef_616 a k) (convex_measure_eq_lem_1632 a k) y

def IsCombinatoricsGraphLtPred14 (a : ℝ) (k : ℝ≥0) (y : FilteredRingGrading L) : FilteredRingGrading L := comp (IsConvexMeasureLePred110 a k) (convex_measure_eq_lem_3780 a k) y

theorem convex_measure_le_lem_3928 (a : ℝ) (k : ℝ≥0) (y : FilteredRingGrading L) : IsCombinatoricsGraphLtPred14 a k y ⊞₂ mid a k y = y := by
  rw [convex_measure_le_lem_2362, IsCombinatoricsGraphLtPred14, mid,
    ConvexMeasureNs2082.convex_measure_eq_lem_412 _ _ _ _ (convex_measure_eq_lem_1340 ▸ convex_measure_eq_lem_3378)]
  simp only [convex_measure_eq_lem_1340, FilteredRingGrading.convex_measure_eq_lem_92]

theorem convex_measure_le_lem_3384 (c : ℝ) :
    (mid a k y).step c = if c ≤ 0 then ⊤ else if c ≤ k then y.step (a + c) else ⊥ := by
  unfold mid
  split_ifs with h₀ h₁
  · exact ConvexMeasureNs2082.convex_measure_lt_lem_150 _ _ fun b => h₀.trans (convex_measure_le_lem_616 b).1
  · refine ConvexMeasureNs2082.convex_measure_le_lem_566 _ _ fun b => ?_
    simp only [convexMeasureDef_616, max_def, min_def]
    split_ifs <;> constructor <;> intro <;> linarith
  · exact ConvexMeasureNs2082.convex_measure_le_lem_762 _ _ fun b => (convex_measure_le_lem_616 b).2.trans_lt (not_le.1 h₁)

theorem convex_measure_le_lem_720 (c : ℝ) : (IsCombinatoricsGraphLtPred14 a k y).step c = if c ≤ a then y.step c else y.step (c + k) := by
  unfold IsCombinatoricsGraphLtPred14
  have := k.coe_nonneg
  split_ifs <;> refine ConvexMeasureNs2082.convex_measure_le_lem_566 _ _ fun b => ?_ <;>
    simp only [IsConvexMeasureLePred110, max_def, min_def] <;> split_ifs <;> constructor <;> intro <;> linarith

theorem abs_le_lem_1780 (T : L) (c : ℝ) :
    (k • propIndicator T).step c = if c ≤ 0 then ⊤ else if c ≤ k then T else ⊥ := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [convex_measure_eq_lem_14, convex_measure_eq_zero_lem_1130, ite_eq_left rfl, convex_measure_le_lem_3048, NNReal.coe_zero]
    split_ifs <;> rfl
  · have hk' : (0 : ℝ) < k := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
    rw [convex_measure_eq_lem_7182 hk, convex_measure_le_lem_1502]
    simp only [div_le_iff₀ hk', zero_mul, one_mul]

theorem convex_measure_prop_lem_402 : (mid a k y).ConvexMeasureNs78 k where
  low c hc := by rw [convex_measure_le_lem_3384, ite_eq_left (by linarith [k.coe_nonneg])]
  high c hc := by
    rw [convex_measure_le_lem_3384, ite_eq_right (by linarith [k.coe_nonneg]), ite_eq_right (not_le.2 hc)]

theorem convex_measure_prop_lem_332 {r : ℝ} (h : y.ConvexMeasureNs78 r) : (IsCombinatoricsGraphLtPred14 a k y).ConvexMeasureNs78 (r + k) where
  low c hc := by rw [convex_measure_le_lem_720]; split_ifs <;> exact h.low _ (by linarith [k.coe_nonneg])
  high c hc := by rw [convex_measure_le_lem_720]; split_ifs <;> exact h.high _ (by linarith [k.coe_nonneg])

theorem convex_measure_le_of_abs_lem_2 {r c s : ℝ} (h : y.ConvexMeasureNs78 r) (hc : |c| ≤ s) :
    (y.convex_measure_eq_lem_126 c).ConvexMeasureNs78 (r + s) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hc
  exact ⟨fun b hb => by rw [convex_measure_eq_zero_lem_412]; exact h.low _ (by linarith),
    fun b hb => by rw [convex_measure_eq_zero_lem_412]; exact h.high _ (by linarith)⟩

theorem convex_measure_le_lem_2660 (u v : FilteredRingGrading L) : dist (IsCombinatoricsGraphLtPred14 a k u) (IsCombinatoricsGraphLtPred14 a k v) ≤ dist u v := by
  simpa [IsCombinatoricsGraphLtPred14] using (FilteredRingGrading.convex_measure_prop_lem_1816 (convex_measure_eq_lem_3780 a k) (convex_measure_eq_lem_7178 a k)).dist_le_mul u v

theorem convex_measure_le_lem_902 {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) :
    dist (mid a k y) (k • propIndicator (y.step j)) ^ 2 ≤
      k ^ 2 * (val (y.step a) - val (y.step (a + k))) := by
  have hk := k.coe_nonneg
  let ψ : ℝ → ℝ := fun t => if j ≤ t then k else 0
  have hψ : ∀ t, 0 ≤ ψ t ∧ ψ t ≤ k := fun t => by simp only [ψ]; split_ifs <;> simp [hk]
  have core_arithmetic_eq_of_matrix_lem_476 : ConvexMeasureNs412 ψ := by
    refine ⟨fun s t h => by simp only [ψ]; split_ifs <;> linarith, k, fun t => ?_⟩
    rw [abs_of_nonneg (hψ t).1]
    nlinarith [hψ t, mul_nonneg hk (abs_nonneg t)]
  have e : k • propIndicator (y.step j) = comp ψ core_arithmetic_eq_of_matrix_lem_476 y := by
    ext c
    rw [abs_le_lem_1780]
    split_ifs with hc hc'
    · exact (ConvexMeasureNs2082.convex_measure_lt_lem_150 _ _ fun b => hc.trans (hψ b).1).symm
    · refine (ConvexMeasureNs2082.convex_measure_le_lem_566 _ _ fun b => ?_).symm
      simp only [ψ]
      split_ifs <;> constructor <;> intro <;> linarith
    · exact (ConvexMeasureNs2082.convex_measure_le_lem_762 _ _ fun b => (hψ b).2.trans_lt (not_le.1 hc')).symm
  rw [e, mid, FilteredRingGrading.integral_eq_lem_262, ← MatrixLinearNs370.CombinatoricsGraphNs794.convex_measure_eq_lem_734 y (by linarith)]
  calc ∫ t, (convexMeasureDef_616 a k t - ψ t) ^ 2 ∂y.schemes_curves_eq_lem_2
      ≤ ∫ t, (Set.Ico a (a + k)).indicator (fun _ => (k : ℝ) ^ 2) t ∂y.schemes_curves_eq_lem_2 := by
        refine integral_mono_of_nonneg (ae_of_all _ fun t => sq_nonneg _)
          ((integrable_const _).indicator measurableSet_Ico) (ae_of_all _ fun t => ?_)
        simp only [convexMeasureDef_616, ψ, Set.indicator_apply, Set.mem_Ico, max_def, min_def]
        by_cases hI : a ≤ t ∧ t < a + k
        · rw [ite_eq_left hI]; split_ifs <;> nlinarith
        · rw [ite_eq_right hI]; rcases not_and_or.1 hI with hI | hI <;> split_ifs <;> nlinarith
    _ = _ := by rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul, mul_comm]

def ConvexMeasureNs1142 (y u : FilteredRingGrading L) : Prop := ∀ c, u.step c = ⊤ ∨ u.step c = ⊥ ∨ ∃ b, y.step b = u.step c

theorem convex_measure_lt_lem_204 : ConvexMeasureNs1142 y (mid a k y) := fun c => by
  rw [convex_measure_le_lem_3384]
  split_ifs <;> simp

theorem convex_measure_lt_lem_106 : ConvexMeasureNs1142 y (IsCombinatoricsGraphLtPred14 a k y) := fun c => by
  rw [convex_measure_le_lem_720]
  split_ifs <;> exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem ConvexMeasureNs1142.convex_measure_eq_lem_126 (h : ConvexMeasureNs1142 y u) (c : ℝ) : ConvexMeasureNs1142 y (u.convex_measure_eq_lem_126 c) := fun d => by
  rw [convex_measure_eq_zero_lem_412]
  exact h _

theorem ConvexMeasureNs1142.abs_eq_lem_1500 (h : ConvexMeasureNs1142 y u) (h' : ConvexMeasureNs1142 y v) : IsConvexMeasureLePred70 u v := fun s t => by
  rcases h s with hs | hs | ⟨b, hb⟩
  · exact Or.inr (hs ▸ le_top)
  · exact Or.inl (hs ▸ bot_le)
  rcases h' t with ht | ht | ⟨b', hb'⟩
  · exact Or.inl (ht ▸ le_top)
  · exact Or.inr (ht ▸ bot_le)
  rw [← hb, ← hb']
  exact (le_total b' b).imp (fun hh => y.anti hh) (fun hh => y.anti hh)

theorem witt_subspace_le_lem_1156 {r : ℝ≥0} (h : v.ConvexMeasureNs78 r) (u : FilteredRingGrading L) : dist u (u.convex_measure_le_lem_8 r) ≤ 2 * dist u v :=
  convex_measure_le_lem_3614 h

end PlacedTensorLiouville.Heights.ConvexMeasureNs1968

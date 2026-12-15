module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MvpolyPolyNe
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureNs466

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree

def IsConvexMeasureLePred6 (η : ℝ) : ℝ → ℝ≥0 := fun x => (coreArithmeticDef_1768 η x).toNNReal

namespace ConvexMeasureNs396

theorem convex_measure_le_lem_2634 {η : ℝ} (hη : 0 < η) (x : ℝ) : 0 ≤ coreArithmeticDef_1768 η x := by
  unfold coreArithmeticDef_1768
  exact div_nonneg (le_max_left _ _) hη.le

theorem convex_measure_le_lem_1190 {η : ℝ} (hη : 0 < η) (x : ℝ) : coreArithmeticDef_1768 η x ≤ 1 / 2 := by
  unfold coreArithmeticDef_1768
  rw [div_le_iff₀ hη]
  have h1 : min (1 + η / 2 - x) (2 * x - 2 + η / 2) ≤ η / 2 := by
    rcases le_total x 1 with h | h
    · exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (by linarith)
  have h2 : max 0 (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) ≤ η / 2 := max_le (by linarith) h1
  linarith

theorem convex_measure_mem_lem_298 {η x : ℝ} (hη : 0 < η) (h : 0 < coreArithmeticDef_1768 η x) :
    x ∈ Set.Ioo (1 - η / 4) (1 + η / 2) := by
  unfold coreArithmeticDef_1768 at h
  have hm : 0 < min (1 + η / 2 - x) (2 * x - 2 + η / 2) := by
    by_contra hc
    push_neg at hc
    rw [max_eq_left hc, zero_div] at h
    exact lt_irrefl _ h
  have ha := lt_of_lt_of_le hm (min_le_left _ _)
  have hb := lt_of_lt_of_le hm (min_le_right _ _)
  constructor <;> linarith

theorem convex_measure_le_lem_1616 {η x : ℝ} (hη : 0 < η) (hx : x ∈ Set.Icc (1 - η / 8) (1 + η / 8)) :
    1 / 4 ≤ coreArithmeticDef_1768 η x := by
  obtain ⟨h1, h2⟩ := hx
  unfold coreArithmeticDef_1768
  rw [le_div_iff₀ hη]
  have h3 : η / 4 ≤ min (1 + η / 2 - x) (2 * x - 2 + η / 2) := le_min (by linarith) (by linarith)
  have h4 := h3.trans (le_max_right 0 _)
  linarith

theorem abs_le_lem_2262 {η : ℝ} (hη : 0 < η) (x y : ℝ) : |coreArithmeticDef_1768 η x - coreArithmeticDef_1768 η y| ≤ 2 / η * |x - y| := by
  unfold coreArithmeticDef_1768
  rw [← sub_div, abs_div, abs_of_pos hη, div_le_iff₀ hη]
  have h1 := abs_max_sub_max_le_max (0 : ℝ) (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) 0
    (min (1 + η / 2 - y) (2 * y - 2 + η / 2))
  have h2 := abs_min_sub_min_le_max (1 + η / 2 - x) (2 * x - 2 + η / 2) (1 + η / 2 - y) (2 * y - 2 + η / 2)
  have e1 : |1 + η / 2 - x - (1 + η / 2 - y)| = |x - y| := by
    rw [show 1 + η / 2 - x - (1 + η / 2 - y) = -(x - y) by ring, abs_neg]
  have e2 : |2 * x - 2 + η / 2 - (2 * y - 2 + η / 2)| = 2 * |x - y| := by
    rw [show 2 * x - 2 + η / 2 - (2 * y - 2 + η / 2) = 2 * (x - y) by ring, abs_mul, abs_two]
  rw [sub_self, abs_zero] at h1
  rw [e1, e2] at h2
  have h3 : max |x - y| (2 * |x - y|) = 2 * |x - y| := max_eq_right (by linarith [abs_nonneg (x - y)])
  rw [h3] at h2
  have h4 : max 0 |min (1 + η / 2 - x) (2 * x - 2 + η / 2) - min (1 + η / 2 - y) (2 * y - 2 + η / 2)| ≤
      2 * |x - y| := max_le (by positivity) h2
  have h5 : 2 / η * |x - y| * η = 2 * |x - y| := by field_simp
  linarith [h1.trans h4]

theorem convex_measure_eq_lem_5376 (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    (convex_measure_eq_lem_5644 k f μ : ℝ) = max ((f μ : ℝ) - max μ 0 / k) ((f μ : ℝ) / 2) := by
  unfold convex_measure_eq_lem_5644
  simp only [NNReal.coe_max, NNReal.coe_sub_def, NNReal.coe_div, Real.coe_toNNReal', NNReal.coe_natCast,
    NNReal.coe_ofNat]
  have h0 : (0 : ℝ) ≤ (f μ : ℝ) / 2 := by positivity
  rcases le_total ((f μ : ℝ) - max μ 0 / k) 0 with h | h
  · rw [max_eq_right h, max_eq_right h0, max_eq_right (h.trans h0)]
  · rw [max_eq_left h]

theorem convex_measure_le_lem_3080 (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : (convex_measure_eq_lem_5644 k f μ : ℝ) ≤ f μ := by
  rw [convex_measure_eq_lem_5376]
  have h1 : 0 ≤ max μ 0 / k := div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
  have h2 : (0 : ℝ) ≤ f μ := NNReal.coe_nonneg _
  exact max_le (by linarith) (by linarith)

theorem abs_le_lem_2440 (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : (f μ : ℝ) - max μ 0 / k ≤ convex_measure_eq_lem_5644 k f μ := by
  rw [convex_measure_eq_lem_5376]
  exact le_max_left _ _

theorem abs_le_lem_376 (k : ℕ) {f : ℝ → ℝ≥0} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y, |(f x : ℝ) - f y| ≤ C * |x - y|) (x y : ℝ) :
    |(convex_measure_eq_lem_5644 k f x : ℝ) - convex_measure_eq_lem_5644 k f y| ≤ (C + 1 / k) * |x - y| := by
  rw [convex_measure_eq_lem_5376, convex_measure_eq_lem_5376]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · have hk : |max x 0 / k - max y 0 / k| ≤ 1 / k * |x - y| := by
      rw [← sub_div, abs_div, Nat.abs_cast, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (abs_max_sub_max_le_abs x y 0) (Nat.cast_nonneg k)
    calc |(f x : ℝ) - max x 0 / k - ((f y : ℝ) - max y 0 / k)|
        = |((f x : ℝ) - f y) - (max x 0 / k - max y 0 / k)| := by congr 1; ring
      _ ≤ |(f x : ℝ) - f y| + |max x 0 / k - max y 0 / k| := abs_sub _ _
      _ ≤ C * |x - y| + 1 / k * |x - y| := add_le_add (hf x y) hk
      _ = (C + 1 / k) * |x - y| := by ring
  · rw [← sub_div, abs_div, abs_two]
    have h1 := hf x y
    have h2 : (0 : ℝ) ≤ 1 / k := div_nonneg zero_le_one (Nat.cast_nonneg k)
    have h3 := abs_nonneg (x - y)
    nlinarith

theorem measurable_le_lem_32 (k : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) : Measurable (convex_measure_eq_lem_5644 k f) := by
  unfold convex_measure_eq_lem_5644
  fun_prop

theorem measurable_prop_lem_30 (k n : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) :
    Measurable ((convex_measure_eq_lem_5644 k)^[n] f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact measurable_le_lem_32 k ih

theorem abs_le_lem_856 (k n : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : ((convex_measure_eq_lem_5644 k)^[n] f μ : ℝ) ≤ f μ := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply']; exact (convex_measure_le_lem_3080 k _ μ).trans ih

theorem convex_measure_le_lem_986 (k n : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    (f μ : ℝ) - n * (max μ 0 / k) ≤ (convex_measure_eq_lem_5644 k)^[n] f μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 := abs_le_lem_2440 k ((convex_measure_eq_lem_5644 k)^[n] f) μ
    have h2 : (((n + 1 : ℕ) : ℝ)) * (max μ 0 / k) = n * (max μ 0 / k) + max μ 0 / k := by push_cast; ring
    rw [h2]
    linarith

theorem abs_le_lem_2348 (k n : ℕ) {f : ℝ → ℝ≥0} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y, |(f x : ℝ) - f y| ≤ C * |x - y|) :
    ∀ x y : ℝ, |((convex_measure_eq_lem_5644 k)^[n] f x : ℝ) - (convex_measure_eq_lem_5644 k)^[n] f y| ≤ (C + n * (1 / k)) * |x - y| := by
  induction n with
  | zero => intro x y; simpa using hf x y
  | succ n ih =>
    intro x y
    rw [Function.iterate_succ_apply']
    have hC' : 0 ≤ C + n * (1 / k) := by positivity
    have h1 := abs_le_lem_376 k hC' ih x y
    have h2 : C + ((n + 1 : ℕ) : ℝ) * (1 / k) = C + n * (1 / k) + 1 / k := by push_cast; ring
    rw [h2]
    exact h1

theorem measurable_eq_lem_62 {η : ℝ} (hη : 0 < η) (x : ℝ) : (IsConvexMeasureLePred6 η x : ℝ) = coreArithmeticDef_1768 η x :=
  Real.coe_toNNReal _ (convex_measure_le_lem_2634 hη x)

end ConvexMeasureNs396

open ConvexMeasureNs396

theorem cont_measurable_eq_lem_2 (η : ℝ) : Measurable (IsConvexMeasureLePred6 η) := by
  have h : Continuous fun x : ℝ => coreArithmeticDef_1768 η x := by
    unfold coreArithmeticDef_1768
    fun_prop
  exact h.measurable.real_toNNReal


theorem convex_measure_le_lem_3294 {η : ℝ} (hη : 0 < η) (x : ℝ) : IsConvexMeasureLePred6 η x ≤ 1 := by
  have h : (IsConvexMeasureLePred6 η x : ℝ) ≤ 1 := by rw [measurable_eq_lem_62 hη]; linarith [convex_measure_le_lem_1190 hη x]
  exact_mod_cast h

theorem convex_measure_le_lem_2608 {η : ℝ} (hη : 0 < η) (val_fld_128 : η ≤ 1 / 5) (x : ℝ) (hx : 0 ≤ x) :
    (IsConvexMeasureLePred6 η x : ℝ) ≤ x := by
  rw [measurable_eq_lem_62 hη]
  rcases le_or_gt (1 / 2) x with h | h
  · exact (convex_measure_le_lem_1190 hη x).trans h
  · have h0 : coreArithmeticDef_1768 η x = 0 := by
      unfold coreArithmeticDef_1768
      have h1 : min (1 + η / 2 - x) (2 * x - 2 + η / 2) ≤ 0 := (min_le_right _ _).trans (by linarith)
      rw [max_eq_left h1, zero_div]
    rw [h0]
    exact hx

theorem convex_measure_mem_lem_176 {η l : ℝ} (hη : 0 < η) (val_fld_128 : η ≤ 1 / 5) (hl : 2 ≤ l) (x : ℝ)
    (hx : IsConvexMeasureLePred6 η x ≠ 0) : x ∈ Set.Icc (1 / l) 2 := by
  have hpos : 0 < coreArithmeticDef_1768 η x := by
    by_contra hle
    push_neg at hle
    exact hx (Real.toNNReal_eq_zero.mpr hle)
  obtain ⟨h1, h2⟩ := convex_measure_mem_lem_298 hη hpos
  have hx1 : 1 / 2 ≤ x := by linarith
  constructor
  · rw [div_le_iff₀ (by linarith)]
    calc (1 : ℝ) = 1 / 2 * 2 := by norm_num
      _ ≤ x * l := mul_le_mul hx1 hl (by norm_num) (by linarith)
  · linarith

theorem measurable_le_lem_52 (η L : ℝ) : Measurable (IsConvexMeasureLePred140 L (IsConvexMeasureLePred6 η)) :=
  measurable_prop_lem_30 _ _ (cont_measurable_eq_lem_2 η)

theorem convex_measure_eq_lem_1098 {η L : ℝ} (hη : 0 < η) (val_fld_128 : η ≤ 1 / 5) (hL : 1 ≤ L) :
    ConvexMeasureNs466 η fun x => (IsConvexMeasureLePred140 L (IsConvexMeasureLePred6 η) x : ℝ) := by
  have hlen : 0 < IsMvpolyPolyNeZeroPred L := by
    unfold IsMvpolyPolyNeZeroPred
    exact Nat.ceil_pos.mpr (by linarith)
  have h_eq_hyp_4880 : (IsMvpolyPolyNeZeroPred L : ℝ) * (1 / (convexMeasureDef_558 L : ℝ)) = 1 / 20 := by
    unfold convexMeasureDef_558
    have h : (IsMvpolyPolyNeZeroPred L : ℝ) ≠ 0 := by exact_mod_cast hlen.ne'
    push_cast
    field_simp
  have hle : ∀ x, (IsConvexMeasureLePred140 L (IsConvexMeasureLePred6 η) x : ℝ) ≤ coreArithmeticDef_1768 η x := fun x => by
    have h := abs_le_lem_856 (convexMeasureDef_558 L) (IsMvpolyPolyNeZeroPred L) (IsConvexMeasureLePred6 η) x
    rw [measurable_eq_lem_62 hη] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply convex_measure_mem_lem_298 hη
    rcases (convex_measure_le_lem_2634 hη x).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hx
      exact le_antisymm ((hle x).trans h.symm.le) (NNReal.coe_nonneg _)
  · intro x
    exact NNReal.coe_nonneg _
  · intro x
    exact (hle x).trans (convex_measure_le_lem_1190 hη x)
  · intro x y
    have h := abs_le_lem_2348 (convexMeasureDef_558 L) (IsMvpolyPolyNeZeroPred L) (f := IsConvexMeasureLePred6 η) (C := 2 / η)
      (by positivity) (fun x y => by rw [measurable_eq_lem_62 hη, measurable_eq_lem_62 hη]; exact abs_le_lem_2262 hη x y) x y
    rw [h_eq_hyp_4880] at h
    show |(IsConvexMeasureLePred140 L (IsConvexMeasureLePred6 η) x : ℝ) - IsConvexMeasureLePred140 L (IsConvexMeasureLePred6 η) y| ≤ (2 / η + 1) * |x - y|
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  · intro x hx
    have h := convex_measure_le_lem_986 (convexMeasureDef_558 L) (IsMvpolyPolyNeZeroPred L) (IsConvexMeasureLePred6 η) x
    rw [measurable_eq_lem_62 hη] at h
    have hq := convex_measure_le_lem_1616 hη hx
    obtain ⟨hx1, hx2⟩ := hx
    have hm : max x 0 = x := max_eq_left (by linarith)
    have he : (IsMvpolyPolyNeZeroPred L : ℝ) * (max x 0 / convexMeasureDef_558 L) = x / 20 := by
      rw [hm, show (IsMvpolyPolyNeZeroPred L : ℝ) * (x / convexMeasureDef_558 L) = x * ((IsMvpolyPolyNeZeroPred L : ℝ) * (1 / convexMeasureDef_558 L)) by ring,
        h_eq_hyp_4880]
      ring
    rw [he] at h
    show 1 / 8 ≤ (IsConvexMeasureLePred140 L (IsConvexMeasureLePred6 η) x : ℝ)
    have h' : coreArithmeticDef_1768 η x - x / 20 ≤ (IsConvexMeasureLePred140 L (IsConvexMeasureLePred6 η) x : ℝ) := h
    linarith

end AnalyticZeroFree

module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1130
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMapConvexMeasure1792

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
open CoreArithmeticNs3666 ConvexMeasureNs2062
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_le_lem_3110 (x y : FilteredRingGrading L) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    val (x.step a) ≤ val (y.step (a - r)) + dist x y ^ 2 / r ^ 2 := by
  have h : rel (x.step a) (y.step (a - r)) ≤ dist x y ^ 2 / r ^ 2 :=
    (le_div_iff₀' (by positivity)).2 (convex_measure_le_lem_842 x y a hr)
  have := convex_measure_le_lem_2072 (inf_le_right : x.step a ⊓ y.step (a - r) ≤ _)
  rw [rel] at h
  linarith

theorem convex_measure_le_of_tendsto_lem_20 {L' : Type*} [CoreArithmeticExtendNs4 L'] {α : Type*} {l : Filter α} [l.NeBot] {x : α → FilteredRingGrading L}
    {y : α → FilteredRingGrading L'} {x₀ : FilteredRingGrading L} {y₀ : FilteredRingGrading L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) ≤ val ((y n).step a)) (a : ℝ) : val (x₀.step a) ≤ val (y₀.step a) := by
  refine ge_of_tendsto (tendsto_lt_lem_12 y₀ a) (eventually_nhdsWithin_of_forall fun b (hb : b < a) => ?_)
  have hr : 0 < (a - b) / 2 := by linarith
  set r := (a - b) / 2 with hrd
  have lim : Tendsto (fun n => val (y₀.step b) + dist (y n) y₀ ^ 2 / r ^ 2 + dist x₀ (x n) ^ 2 / r ^ 2) l
      (𝓝 (val (y₀.step b) + dist y₀ y₀ ^ 2 / r ^ 2 + dist x₀ x₀ ^ 2 / r ^ 2)) :=
    ((((hy.dist tendsto_const_nhds).pow 2).div_const _).const_add _).add
      (((tendsto_const_nhds.dist hx).pow 2).div_const _)
  simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero] at lim
  refine ge_of_tendsto' lim fun n => ?_
  have h₁ := convex_measure_le_lem_3110 x₀ (x n) a hr
  have h₂ := convex_measure_le_lem_3110 (y n) y₀ (a - r) hr
  rw [show a - r - r = b by rw [hrd]; ring] at h₂
  linarith [h n (a - r)]

theorem convex_measure_eq_of_tendsto_lem_10 {L' : Type*} [CoreArithmeticExtendNs4 L'] {α : Type*} {l : Filter α} [l.NeBot] {x : α → FilteredRingGrading L}
    {y : α → FilteredRingGrading L'} {x₀ : FilteredRingGrading L} {y₀ : FilteredRingGrading L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) = val ((y n).step a)) : x₀.schemes_curves_eq_lem_2 = y₀.schemes_curves_eq_lem_2 :=
  convex_measure_eq_lem_4284 _ fun a => by
    rw [convex_measure_eq_lem_1800]
    exact le_antisymm (convex_measure_le_of_tendsto_lem_20 hy hx (fun n b => (h n b).ge) a)
      (convex_measure_le_of_tendsto_lem_20 hx hy (fun n b => (h n b).le) a)

theorem convex_measure_le_lem_3526 (t : ℝ≥0) {x y : FilteredRingGrading L} (h : x ≤ y) : t • x ≤ t • y := fun a => by
  rw [convex_measure_eq_lem_14, convex_measure_eq_lem_14, convex_measure_eq_zero_lem_1130, convex_measure_eq_zero_lem_1130]
  split_ifs
  exacts [le_rfl, h _]

theorem convex_measure_ne_zero_lem_200 (A : ℝ≥0) {x y : FilteredRingGrading L} (h : x ≤ y) : x.convex_measure_le_lem_8 A ≤ y.convex_measure_le_lem_8 A := fun a => by
  rw [convex_measure_le_lem_2954, convex_measure_le_lem_2954]
  split_ifs
  exacts [le_rfl, h _, le_rfl]

theorem convex_measure_eq_lem_1230 {t : ℝ≥0} (ht : t ≠ 0) (x : FilteredRingGrading L) (c : ℝ) :
    t • x.convex_measure_eq_lem_126 c = (t • x).convex_measure_eq_lem_126 (t * c) := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [convex_measure_eq_lem_7182 ht, convex_measure_eq_zero_lem_412, convex_measure_eq_zero_lem_412, convex_measure_eq_lem_7182 ht, sub_div,
    mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)]

theorem tendsto_eq_lem_450 {α : Type*} {l : Filter α} {x : α → FilteredRingGrading L} {c : α → ℝ} {x₀ : FilteredRingGrading L} {c₀ : ℝ}
    (hx : Tendsto x l (𝓝 x₀)) (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun n => (x n).convex_measure_eq_lem_126 (c n)) l (𝓝 (x₀.convex_measure_eq_lem_126 c₀)) := by
  have bound : ∀ n, dist ((x n).convex_measure_eq_lem_126 (c n)) (x₀.convex_measure_eq_lem_126 c₀) ≤ dist (x n) x₀ + |c n - c₀| * √(mass_2 L) :=
    fun n => (dist_triangle _ (x₀.convex_measure_eq_lem_126 (c n)) _).trans (add_le_add (convex_measure_eq_lem_4590 _ _ _).le
      (convex_measure_le_lem_1622 (abs_nonneg _) (fun a => x₀.anti (by linarith [le_abs_self (c n - c₀)]))
        fun a => x₀.anti (by linarith [neg_abs_le (c n - c₀)])))
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) bound ?_)
  simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add ((hc.sub_const c₀).abs.mul_const √(mass_2 L))

end FilteredRingGrading
end PlacedTensorLiouville

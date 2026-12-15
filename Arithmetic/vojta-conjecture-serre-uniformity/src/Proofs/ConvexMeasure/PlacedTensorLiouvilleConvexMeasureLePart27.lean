module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1130
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmetic2Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
open CoreArithmeticNs3666 ConvexMeasureNs2062
variable {L L' : Type*} [CoreArithmeticExtendNs4 L] [CoreArithmeticExtendNs4 L']

theorem convex_measure_le_of_mono_lem_8 {f : L → L'} (hf : Monotone f)
    (IsSumZmodLePred8 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  have h₁ := IsSumZmodLePred8 a (a ⊓ b) inf_le_left
  have h₂ := convex_measure_le_lem_2072 (hf.map_inf_le a b)
  rw [rel, rel]
  linarith

theorem convex_measure_le_of_tendsto_mono_lem {f : L → L'} (hf : Monotone f)
    (IsSumZmodLePred8 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → FilteredRingGrading L} {y : α → FilteredRingGrading L'} {x₀ : FilteredRingGrading L} {y₀ : FilteredRingGrading L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, f ((x n).step a) ≤ (y n).step a) (a : ℝ) : f (x₀.step a) ≤ y₀.step a := by
  rw [y₀.left a]
  refine le_iInf₂ fun b hb => convex_measure_le_lem_1886 ?_
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, b = a - r - r := ⟨(a - b) / 2, by linarith [mem_Iio.1 hb], by ring⟩
  have bound : ∀ n, r ^ 2 * rel (f (x₀.step a)) (y₀.step (a - r - r)) ≤ dist x₀ (x n) ^ 2 + dist (y n) y₀ ^ 2 := by
    intro n
    have h₁ := convex_measure_le_lem_2974 (f (x₀.step a)) (f ((x n).step (a - r))) (y₀.step (a - r - r))
    have h₂ := convex_measure_le_of_mono_lem_8 hf IsSumZmodLePred8 (x₀.step a) ((x n).step (a - r))
    have h₃ := convex_measure_le_lem_2076 (h n (a - r)) (y₀.step (a - r - r))
    have h₄ := mul_le_mul_of_nonneg_left (h₁.trans (add_le_add h₂ h₃)) (sq_nonneg r)
    linarith [convex_measure_le_lem_842 x₀ (x n) a hr, convex_measure_le_lem_842 (y n) y₀ (a - r) hr]
  have lim : Tendsto (fun n => dist x₀ (x n) ^ 2 + dist (y n) y₀ ^ 2) l (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := x₀)).dist hx).pow 2).add ((hy.dist (tendsto_const_nhds (x := y₀))).pow 2)
  have := ge_of_tendsto' lim bound
  exact nonpos_of_mul_nonpos_right this (by positivity)

theorem convex_measure_le_lem_2412 {x y : FilteredRingGrading L} {R : ℝ} (hx : ConvexMeasureNs78 x R) (hy : ConvexMeasureNs78 y R)
    (h : ∀ a, x.step a ≤ y.step a) : dist x y ^ 2 ≤ 2 * R * (y.integrable_integral_eq_of_tendsto_lem - x.integrable_integral_eq_of_tendsto_lem) := by
  have e : ∫ p, |p.1 - p.2| ∂complex_analytic_eq_lem_698 x y = y.integrable_integral_eq_of_tendsto_lem - x.integrable_integral_eq_of_tendsto_lem := by
    rw [integral_eq_lem_418 x y, integrable_integral_eq_lem_28 x y, ← integral_sub (integrable_eq_lem_126 x y) (integrable_eq_lem_210 x y)]
    refine integral_congr_ae ((convex_measure_le_lem_1350 h).mono fun p hp => ?_)
    simp only [abs_sub_comm p.1, abs_of_nonneg (sub_nonneg.2 hp)]
  exact e ▸ (abs_integral_le_lem_4 hx hy).1

theorem convex_measure_le_lem_3614 {x y : FilteredRingGrading L} {R : ℝ≥0} (hy : ConvexMeasureNs78 y R) : dist x (x.convex_measure_le_lem_8 R) ≤ 2 * dist x y := by
  have h₁ := (abs_integral_eq_lem_10 (L := L) R).dist_le_mul y x
  rw [hy.convex_measure_le_lem_2782, NNReal.coe_one, one_mul, dist_comm y x] at h₁
  linarith [dist_triangle x y (x.convex_measure_le_lem_8 R)]

theorem convex_measure_iff_lem_112 (x : FilteredRingGrading L) {A B : ℝ≥0} (h : A ≤ B) : dist x (x.convex_measure_le_lem_8 B) ≤ 2 * dist x (x.convex_measure_le_lem_8 A) :=
  convex_measure_le_lem_3614 ((convex_measure_prop_lem_1338 x A).mono h)

theorem convex_measure_iff_lem_36 {x : FilteredRingGrading L} {R : ℝ} : ConvexMeasureNs78 x R ↔
    (∀ a, (const (-R) : FilteredRingGrading L).step a ≤ x.step a) ∧ ∀ a, x.step a ≤ (const R : FilteredRingGrading L).step a := by
  constructor
  · refine fun h => ⟨fun a => ?_, fun a => ?_⟩ <;> rw [convex_measure_le_lem_3048] <;> split_ifs with ha
    exacts [(h.low a ha).ge, bot_le, le_top, (h.high a (not_le.1 ha)).le]
  · exact fun h => ⟨fun a ha => top_unique ((convex_measure_lt_lem_302 ha).ge.trans (h.1 a)),
      fun a ha => bot_unique ((h.2 a).trans (convex_measure_le_lem_886 ha).le)⟩

theorem ConvexMeasureNs78.sum_le_lem_922 {x : FilteredRingGrading L} {R : ℝ} (h : ConvexMeasureNs78 x R) (hR : 0 ≤ R) : norm_integral_eq_of_measurable_lem x ≤ R * √(mass_2 L) := by
  refine (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 x) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt CoreArithmeticExtendNs4.fin_place_log_le_lem]
  exact convex_measure_le_lem_3332 (h.low _ le_rfl) h.high

theorem sum_le_lem_886 {J : Type*} (s : Finset J) {V y : FilteredRingGrading L} {z : J → FilteredRingGrading L}
    (pos : ∀ a, ∑ j ∈ s, tensorLiouvilleDef_126 (propIndicator (V.step a)) (z j) ≤ tensorLiouvilleDef_126 (propIndicator (V.step a)) y) (hm : y.integrable_integral_eq_of_tendsto_lem = ∑ j ∈ s, (z j).integrable_integral_eq_of_tendsto_lem)
    (h : tensorLiouvilleDef_126 V y ≤ ∑ j ∈ s, tensorLiouvilleDef_126 V (z j)) (a : ℝ) : tensorLiouvilleDef_126 (propIndicator (V.step a)) y ≤ ∑ j ∈ s, tensorLiouvilleDef_126 (propIndicator (V.step a)) (z j) := by
  obtain ⟨tensorLiouvilleDef_52, h_card_eq_hyp_52⟩ : ∃ tensorLiouvilleDef_52 : FilteredRingGrading L → ℝ → ℝ,
      ∀ w b, tensorLiouvilleDef_52 w b = tensorLiouvilleDef_126 (propIndicator (V.step b)) w - if b ≤ 0 then w.integrable_integral_eq_of_tendsto_lem else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ → ℝ, ∀ b, ε b = tensorLiouvilleDef_126 (propIndicator (V.step b)) y - ∑ j ∈ s, tensorLiouvilleDef_126 (propIndicator (V.step b)) (z j) :=
    ⟨_, fun _ => rfl⟩
  have int : ∀ w, Integrable (tensorLiouvilleDef_52 w) := fun w => funext (h_card_eq_hyp_52 w) ▸ integrable_le_lem_10 V w
  have eq : ∀ w, ∫ b, tensorLiouvilleDef_52 w b = tensorLiouvilleDef_126 V w := fun w => by simp only [h_card_eq_hyp_52, ← integrable_integral_le_lem_6]
  have split : ε = fun b => tensorLiouvilleDef_52 y b - ∑ j ∈ s, tensorLiouvilleDef_52 (z j) b := funext fun b => by
    simp only [hε, h_card_eq_hyp_52, hm, Finset.sum_sub_distrib]
    split_ifs <;> simp
  have val_fld_1504 : Integrable fun b => ∑ j ∈ s, tensorLiouvilleDef_52 (z j) b := integrable_finsetSum s fun j _ => int _
  have h_eq_hyp_8130 : Integrable ε := split ▸ (int y).sub val_fld_1504
  have nonneg : 0 ≤ ε := fun b => hε b ▸ sub_nonneg.2 (pos b)
  have zero : ∫ b, ε b = 0 := by
    refine le_antisymm ?_ (integral_nonneg nonneg)
    rw [split, integral_sub (int _) val_fld_1504, integral_finsetSum s fun j _ => int _]
    simpa only [eq, sub_nonpos] using h
  have ae := (integral_eq_zero_iff_of_nonneg nonneg h_eq_hyp_8130).1 zero
  have cont : ∀ w : FilteredRingGrading L, Tendsto (fun b => tensorLiouvilleDef_126 (propIndicator (V.step b)) w) (𝓝[<] a) (𝓝 (tensorLiouvilleDef_126 (propIndicator (V.step a)) w)) :=
    fun w => ((cont_eq_lem_206.comp (Continuous.prodMk_left w)).tendsto _).comp (tendsto_lt_lem_8 V a)
  have h_tendsto_hyp_98 : Tendsto ε (𝓝[<] a) (𝓝 (ε a)) := by
    rw [funext hε]
    exact (cont y).sub (tendsto_finsetSum s fun j _ => cont _)
  have : ε a = 0 := by
    refine tendsto_nhds_unique_of_frequently_eq h_tendsto_hyp_98 tendsto_const_nhds
      ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
    by_contra! coeff_ne_zero_of_val_lem
    have := measure_mono_null (s := Ioo l a) (fun b hb => coeff_ne_zero_of_val_lem b hb) ae
    simp [hl.not_ge] at this
  exact (sub_eq_zero.1 (hε a ▸ this)).le

end FilteredRingGrading
end PlacedTensorLiouville

module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1130Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmetic2Part4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart39
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
open CoreArithmeticNs3666 ConvexMeasureNs2062
variable {L L' : Type*} [CoreArithmeticExtendNs4 L] [CoreArithmeticExtendNs4 L']

theorem convex_measure_le_of_mono_lem_8 {f : L → L'} (hf : Monotone f)
    (IsSumZmodLePred8 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) :
    rel (f a) (f b) ≤ rel a b := by
  have := convex_measure_le_lem_2072 (le_inf (hf (inf_le_left : a ⊓ b ≤ a)) (hf inf_le_right))
  unfold ConvexMeasureNs2062.rel
  linarith [IsSumZmodLePred8 a (a ⊓ b) inf_le_left]

theorem convex_measure_le_of_tendsto_mono_lem {f : L → L'} (hf : Monotone f)
    (IsSumZmodLePred8 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) {α : Type*} {l : Filter α}
    [l.NeBot] {x : α → FilteredRingGrading L} {y : α → FilteredRingGrading L'} {x₀ : FilteredRingGrading L} {y₀ : FilteredRingGrading L'}
    (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, f ((x n).step a) ≤ (y n).step a) (a : ℝ) : f (x₀.step a) ≤ y₀.step a := by
  rw [y₀.left a]
  refine le_iInf₂ fun b hb => convex_measure_le_lem_1886 ?_
  have hr : 0 < (a - b) / 2 := by linarith [mem_Iio.1 hb]
  rw [show b = a - (a - b) / 2 - (a - b) / 2 by ring]
  generalize (a - b) / 2 = r at hr ⊢
  have key : ∀ n, r ^ 2 * rel (f (x₀.step a)) (y₀.step (a - r - r)) ≤
      dist (x n) x₀ ^ 2 + dist (y n) y₀ ^ 2 := fun n => by
    have e₁ := convex_measure_le_lem_842 x₀ (x n) a hr
    rw [dist_comm] at e₁
    have := (convex_measure_le_lem_2974 (f (x₀.step a)) _ (y₀.step (a - r - r))).trans <| add_le_add
      ((convex_measure_le_lem_3936 _ (h n (a - r))).trans (convex_measure_le_of_mono_lem_8 hf IsSumZmodLePred8 _ _)) le_rfl
    linarith [mul_le_mul_of_nonneg_left this (sq_nonneg r), convex_measure_le_lem_842 (y n) y₀ (a - r) hr]
  have lim := ((tendsto_iff_dist_tendsto_zero.1 hx).pow 2).add
    ((tendsto_iff_dist_tendsto_zero.1 hy).pow 2)
  nlinarith [ge_of_tendsto' (by simpa using lim) key, pow_pos hr 2]

theorem convex_measure_le_lem_2412 {x y : FilteredRingGrading L} {R : ℝ} (hx : ConvexMeasureNs78 x R) (hy : ConvexMeasureNs78 y R)
    (h : ∀ a, x.step a ≤ y.step a) : dist x y ^ 2 ≤ 2 * R * (y.integrable_integral_eq_of_tendsto_lem - x.integrable_integral_eq_of_tendsto_lem) := by
  refine (abs_integral_le_lem_4 hx hy).1.trans_eq ?_
  rw [integrable_integral_eq_lem_28 x y, integral_eq_lem_418 x y, ← integral_sub (integrable_eq_lem_126 x y) (integrable_eq_lem_210 x y)]
  exact congrArg _ (integral_congr_ae ((convex_measure_le_lem_1350 h).mono fun p hp =>
    (abs_of_nonpos (sub_nonpos.2 hp)).trans (neg_sub _ _)))

theorem convex_measure_le_lem_3614 {x y : FilteredRingGrading L} {R : ℝ≥0} (hy : ConvexMeasureNs78 y R) :
    dist x (x.convex_measure_le_lem_8 R) ≤ 2 * dist x y := by
  have hl : dist (y.convex_measure_le_lem_8 R) (x.convex_measure_le_lem_8 R) ≤ dist y x := by simpa using (abs_integral_eq_lem_10 R).dist_le_mul y x
  rw [hy.convex_measure_le_lem_2782] at hl
  linarith [dist_triangle x y (x.convex_measure_le_lem_8 R), dist_comm x y]

theorem convex_measure_iff_lem_112 (x : FilteredRingGrading L) {A B : ℝ≥0} (h : A ≤ B) :
    dist x (x.convex_measure_le_lem_8 B) ≤ 2 * dist x (x.convex_measure_le_lem_8 A) :=
  convex_measure_le_lem_3614 ((convex_measure_prop_lem_1338 x A).mono (by exact_mod_cast h))

theorem convex_measure_iff_lem_36 {x : FilteredRingGrading L} {R : ℝ} : ConvexMeasureNs78 x R ↔
    (∀ a, (const (-R) : FilteredRingGrading L).step a ≤ x.step a) ∧ ∀ a, x.step a ≤ (const R : FilteredRingGrading L).step a := by
  constructor
  · intro hx
    refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [convex_measure_le_lem_3048] <;> split_ifs with ha <;>
      simp_all [hx.low a, hx.high a]
  · exact fun ⟨h₁, h₂⟩ => ⟨fun a ha => by simpa [convex_measure_lt_lem_302 ha] using h₁ a,
      fun a ha => by simpa [convex_measure_le_lem_886 ha] using h₂ a⟩

theorem ConvexMeasureNs78.sum_le_lem_922 {x : FilteredRingGrading L} {R : ℝ} (h : ConvexMeasureNs78 x R) (hR : 0 ≤ R) :
    norm_integral_eq_of_measurable_lem x ≤ R * √(mass_2 L) := by
  rw [← Real.sqrt_sq hR, ← Real.sqrt_mul (sq_nonneg R)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (convex_measure_le_lem_3332 (h.low (-R) le_rfl) h.high))

theorem sum_le_lem_886 {J : Type*} (s : Finset J) {V y : FilteredRingGrading L} {z : J → FilteredRingGrading L}
    (pos : ∀ a, ∑ j ∈ s, tensorLiouvilleDef_126 (propIndicator (V.step a)) (z j) ≤ tensorLiouvilleDef_126 (propIndicator (V.step a)) y)
    (hm : y.integrable_integral_eq_of_tendsto_lem = ∑ j ∈ s, (z j).integrable_integral_eq_of_tendsto_lem) (h : tensorLiouvilleDef_126 V y ≤ ∑ j ∈ s, tensorLiouvilleDef_126 V (z j)) (a : ℝ) :
    tensorLiouvilleDef_126 (propIndicator (V.step a)) y ≤ ∑ j ∈ s, tensorLiouvilleDef_126 (propIndicator (V.step a)) (z j) := by
  have hint := fun w : FilteredRingGrading L => integrable_le_lem_10 V w
  have hsum := integrable_finsetSum s fun j _ => hint (z j)
  let g : ℝ → ℝ := fun c => tensorLiouvilleDef_126 (propIndicator (V.step c)) y - ∑ j ∈ s, tensorLiouvilleDef_126 (propIndicator (V.step c)) (z j)
  have hg : g = fun c => (tensorLiouvilleDef_126 (propIndicator (V.step c)) y - if c ≤ 0 then y.integrable_integral_eq_of_tendsto_lem else 0) -
      ∑ j ∈ s, (tensorLiouvilleDef_126 (propIndicator (V.step c)) (z j) - if c ≤ 0 then (z j).integrable_integral_eq_of_tendsto_lem else 0) := by
    funext c
    by_cases hc : c ≤ 0 <;> simp [g, hc, hm, Finset.sum_sub_distrib]
  have g_nonneg : 0 ≤ g := fun c => sub_nonneg.2 (pos c)
  have convex_measure_eq_zero_lem_972 : g =ᵐ[volume] 0 := by
    refine (integral_eq_zero_iff_of_nonneg g_nonneg (by rw [hg]; exact (hint y).sub hsum)).1
      (le_antisymm ?_ (integral_nonneg g_nonneg))
    rw [hg, integral_sub (hint y) hsum, integral_finsetSum s fun j _ => hint (z j)]
    simp only [← integrable_integral_le_lem_6]
    linarith
  have hcont : Continuous fun u : FilteredRingGrading L => tensorLiouvilleDef_126 u y - ∑ j ∈ s, tensorLiouvilleDef_126 u (z j) := by
    unfold tensorLiouvilleDef_126 norm_integral_eq_of_measurable_lem
    fun_prop
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨c, hc, hcU⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 <|
    ((hcont.tendsto _).comp (tendsto_lt_lem_8 V a)).eventually_ne
      (sub_pos.2 (not_le.1 coeff_ne_zero_of_val_lem)).ne'
  have := measure_mono_null hcU (ae_iff.1 convex_measure_eq_zero_lem_972)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
  linarith [mem_Iio.1 hc]

end FilteredRingGrading
end PlacedTensorLiouville

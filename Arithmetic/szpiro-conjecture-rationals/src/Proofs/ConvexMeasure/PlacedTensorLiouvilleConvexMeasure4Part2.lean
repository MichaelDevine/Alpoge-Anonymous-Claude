module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
open CoreArithmeticNs3666
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem ConvexMeasureNs412.convex_measure_prop_lem_4 {φ : ℝ → ℝ} (mono : Monotone φ) {C : ℝ} (h : ∀ a, |φ a| ≤ C) : ConvexMeasureNs412 φ :=
  ⟨mono, C, fun a => (h a).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (h a)) (by simp))⟩

theorem convex_measure_eq_lem_4368 (t : ℝ≥0) : ConvexMeasureNs412 fun a => (t : ℝ) * a :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h t.2, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by simp) t.2⟩

theorem convex_measure_eq_lem_5132 (x V : FilteredRingGrading L) (s t : ℝ≥0) : x ⊞₂ s • V ⊞₂ t • V = x ⊞₂ (s + t) • V := by
  have e : ((fun a => (t : ℝ) * a) + fun a => (s : ℝ) * a) = fun a => ((s + t : ℝ≥0) : ℝ) * a := by
    funext a; simp only [Pi.add_apply, NNReal.coe_add]; ring
  rw [convex_measure_eq_lem_5090, convex_measure_eq_lem_5090 x, convex_measure_eq_lem_5090 x, convex_measure_eq_lem_1244 t (convex_measure_eq_lem_4368 t), convex_measure_eq_lem_1244 s (convex_measure_eq_lem_4368 s),
    convex_measure_eq_lem_4350 _ _ _ _ (e ▸ convex_measure_eq_lem_4368 (s + t)), convex_measure_eq_lem_1244 (s + t) (convex_measure_eq_lem_4368 _)]
  simp only [e]

theorem convex_measure_le_of_mono_lem_10 {φ : ℝ → ℝ} (hφ : ConvexMeasureNs412 φ) {K : ℝ≥0} (h : Monotone fun a => K * a - φ a) (V x y : FilteredRingGrading L) :
    dist (x ⊞₂ K • V) (y ⊞₂ K • V) ≤ dist (x ⊞₂ comp φ hφ V) (y ⊞₂ comp φ hφ V) := by
  have hρ : ConvexMeasureNs412 fun a => K * a - φ a := by
    obtain ⟨C, hC⟩ := hφ.abelian_heights_le_lem_190
    obtain ⟨C', hC'⟩ := (convex_measure_eq_lem_4368 K).abelian_heights_le_lem_190
    exact ⟨h, C' + C, fun a => (abs_sub _ _).trans (by linarith [hC a, hC' a])⟩
  have e : (fun a => K * a - φ a) + φ = fun a => (K : ℝ) * a := by funext a; simp
  have split : ∀ z : FilteredRingGrading L, z ⊞₂ K • V = comp _ hρ V ⊞₂ (z ⊞₂ comp φ hφ V) := fun z => by
    rw [convex_measure_eq_lem_5090 z (comp φ hφ V), convex_measure_eq_lem_4350 _ _ _ _ (e ▸ convex_measure_eq_lem_4368 K), convex_measure_eq_lem_5090 z,
      convex_measure_eq_lem_1244 K (convex_measure_eq_lem_4368 K)]
    simp only [e]
  rw [split x, split y]
  simpa only [dist_self, zero_add] using convex_measure_eq_lem_7224 (comp _ hρ V) _ (comp _ hρ V) _

def convex_measure_eq_lem_2594 (s : Finset ℝ) (ρ : ℝ≥0) (a : ℝ) : ℝ := ∑ g ∈ s, if g ≤ a then (ρ : ℝ) else 0
def monoSumDef_2 (s : Finset ℝ) (ρ : ℝ≥0) (n : ℕ) (a : ℝ) : ℝ := ∑ g ∈ s, ρ * max 0 (min 1 (n * (a - g) + 1))

variable (s : Finset ℝ) (ρ : ℝ≥0)

theorem mono_card_abs_le_lem : Monotone (convex_measure_eq_lem_2594 s ρ) := fun a b h => Finset.sum_le_sum fun g _ => by
  split_ifs with h₁ h₂ <;> first | rfl | exact absurd (h₁.trans h) h₂ | exact ρ.2

theorem card_abs_le_lem_76 (a : ℝ) : |convex_measure_eq_lem_2594 s ρ a| ≤ s.card * ρ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ρ : ℝ) fun g _ => ?_).trans_eq (by simp))
  split_ifs <;> simp

theorem convex_measure_le_lem_1352 : ConvexMeasureNs412 (convex_measure_eq_lem_2594 s ρ) := .convex_measure_prop_lem_4 (mono_card_abs_le_lem s ρ) (card_abs_le_lem_76 s ρ)

theorem convex_measure_le_lem_366 {g a : ℝ} (hg : g ∈ s) (h : a < g) : convex_measure_eq_lem_2594 s ρ a + ρ ≤ convex_measure_eq_lem_2594 s ρ g := by
  classical
  rw [convex_measure_eq_lem_2594, convex_measure_eq_lem_2594, ← Finset.add_sum_erase s _ hg, ← Finset.add_sum_erase s _ hg, ite_eq_right h.not_ge,
    ite_eq_left le_rfl]
  have := mono_card_abs_le_lem (s.erase g) ρ h.le
  simp only [convex_measure_eq_lem_2594] at this
  linarith

theorem card_abs_le_lem_126 (n : ℕ) (a : ℝ) : |monoSumDef_2 s ρ n a| ≤ s.card * ρ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ρ : ℝ) fun g _ => ?_).trans_eq (by simp))
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right ρ.2 (max_le zero_le_one (min_le_left _ _))

theorem mono_card_eq_lem (n : ℕ) : ConvexMeasureNs412 (monoSumDef_2 s ρ n) :=
  .convex_measure_prop_lem_4 (fun a b h => Finset.sum_le_sum fun g _ => by gcongr) (card_abs_le_lem_126 s ρ n)

theorem mono_card_le_lem_2 (n : ℕ) : Monotone fun a => ((s.card * (ρ * n) : ℝ≥0) : ℝ) * a - monoSumDef_2 s ρ n a := by
  intro a b h
  have coreArithmeticDef_2714 : ∀ u v : ℝ, u ≤ v → max 0 (min 1 v) - max 0 (min 1 u) ≤ v - u := fun u v huv => by
    simp only [max_def, min_def]; split_ifs <;> linarith
  have : monoSumDef_2 s ρ n b - monoSumDef_2 s ρ n a ≤ ∑ _g ∈ s, (ρ : ℝ) * (n * (b - a)) := by
    rw [monoSumDef_2, monoSumDef_2, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left ((coreArithmeticDef_2714 _ _ (by gcongr)).trans_eq (by ring)) ρ.2
  simp only [Finset.sum_const, nsmul_eq_mul] at this
  push_cast
  linarith

theorem tendsto_le_lem_30 (a : ℝ) : Tendsto (fun n => monoSumDef_2 s ρ n a) atTop (𝓝 (convex_measure_eq_lem_2594 s ρ a)) := by
  refine tendsto_finsetSum s fun g _ => tendsto_const_nhds.congr' ?_
  split_ifs with h
  · refine .of_forall fun n => ?_
    have : (0 : ℝ) ≤ n * (a - g) := by have := sub_nonneg.2 h; positivity
    simp only
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
  · have neg : a - g < 0 := by linarith
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg neg).eventually_le_atBot (-1)] with n hn
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]

theorem tendsto_eq_lem_476 (V : FilteredRingGrading L) :
    Tendsto (fun n => comp _ (mono_card_eq_lem s ρ n) V) atTop (𝓝 (comp _ (convex_measure_le_lem_1352 s ρ) V)) := by
  have lim : Tendsto (fun n => ∫ a, (monoSumDef_2 s ρ n a - convex_measure_eq_lem_2594 s ρ a) ^ 2 ∂V.schemes_curves_eq_lem_2) atTop (𝓝 (∫ _, (0 : ℝ) ∂V.schemes_curves_eq_lem_2)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * (s.card * ρ)) ^ 2) (fun n => ?_)
      (integrable_const _) (fun n => .of_forall fun a => ?_) (.of_forall fun a => ?_)
    · exact (((mono_card_eq_lem s ρ n).mono.measurable.sub (mono_card_abs_le_lem s ρ).measurable).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (by linarith [card_abs_le_lem_126 s ρ n a, card_abs_le_lem_76 s ρ a])) 2
    · simpa using ((tendsto_le_lem_30 s ρ a).sub_const (convex_measure_eq_lem_2594 s ρ a)).pow 2
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  simp only [← integral_eq_lem_262 _ _ (mono_card_eq_lem s ρ _) (convex_measure_le_lem_1352 s ρ), integral_zero] at lim
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using lim.sqrt

private theorem _root_.Filter.Tendsto.tendsto_eq_lem_36 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {W : ℕ → X}
    {W₀ : X} (h : Tendsto W atTop (𝓝 W₀)) (z : X) : Tendsto (fun n => z ⊞₂ W n) atTop (𝓝 (z ⊞₂ W₀)) :=
  ((convex_measure_le_of_cont_lem_2.comp (Continuous.prodMk_right z)).tendsto W₀).comp h

theorem convex_measure_le_lem_3726 (V x y : FilteredRingGrading L) : ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤
    dist (x ⊞₂ comp _ (convex_measure_le_lem_1352 s ρ) V) (y ⊞₂ comp _ (convex_measure_le_lem_1352 s ρ) V) := by
  refine ge_of_tendsto' (((tendsto_eq_lem_476 s ρ V).tendsto_eq_lem_36 x).dist ((tendsto_eq_lem_476 s ρ V).tendsto_eq_lem_36 y))
    fun n => ?_
  exact ciInf_le_of_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ _
    (convex_measure_le_of_mono_lem_10 _ (mono_card_le_lem_2 s ρ n) V x y)

theorem convex_measure_le_lem_3800 {φ : ℝ → ℝ} (hφ : ConvexMeasureNs412 φ) (V : FilteredRingGrading L) (g : ℝ) : V.step g ≤ (comp φ hφ V).step (φ g) :=
  le_iSup₂_of_le (f := fun b (_ : b ∈ {b | φ g ≤ φ b}) => V.step b) g (le_refl (φ g)) le_rfl

theorem convex_measure_le_lem_1678 {φ : ℝ → ℝ} (hφ : ConvexMeasureNs412 φ) (V : FilteredRingGrading L) {g a : ℝ} (h : ∀ b < g, φ b < a) :
    (comp φ hφ V).step a ≤ V.step g :=
  iSup₂_le fun b hb => V.anti (not_lt.1 fun l => (h b l).not_ge hb)

theorem convex_measure_le_lem_4368 {φ : ℝ → ℝ} (hφ : ConvexMeasureNs412 φ) (V : FilteredRingGrading L) (g a : ℝ) :
    V.step g ≤ (comp φ hφ V).step a ∨ (comp φ hφ V).step a ≤ V.step g :=
  (le_or_gt a (φ g)).imp (fun h => (convex_measure_le_lem_3800 hφ V g).trans ((comp φ hφ V).anti h))
    fun h => convex_measure_le_lem_1678 hφ V fun _ hb => (hφ.mono hb.le).trans_lt h

theorem convex_measure_le_lem_4292 {x Z : FilteredRingGrading L} {A α β : ℝ} (hx : ConvexMeasureNs78 x A) {c : L} (hβ : c ≤ Z.step β)
    (hα : ∀ a > α, Z.step a ≤ c) (abelian_heights_eq_lem_3072 : α + 2 * A ≤ β) (t : ℝ) : c ≤ (x ⊞₂ Z).step t ∨ (x ⊞₂ Z).step t ≤ c := by
  refine (le_or_gt t (-A + β)).imp (fun h => ?_) fun h => ?_
  · refine le_trans ?_ ((convex_measure_le_lem_2472 x Z (-A) β).trans ((x ⊞₂ Z).anti h))
    rwa [hx.low _ le_rfl, top_inf_eq]
  · obtain ⟨t', h₁, h₂⟩ := exists_between h
    rw [convex_measure_prop_lem_1492]
    refine iInf₂_le_of_le t' h₂ (iSup_le fun a => ?_)
    rcases le_or_gt a A with ha | ha
    · exact inf_le_right.trans (hα _ (by linarith))
    · rw [hx.high a ha, bot_inf_eq]; exact bot_le

theorem convex_measure_le_lem_3462 {x : FilteredRingGrading L} {A : ℝ≥0} (hx : ConvexMeasureNs78 x A) (V : FilteredRingGrading L) {g : ℝ} (hg : g ∈ s) (t : ℝ) :
    V.step g ≤ (x ⊞₂ comp _ (convex_measure_le_lem_1352 s (2 * A)) V).step t ∨
      (x ⊞₂ comp _ (convex_measure_le_lem_1352 s (2 * A)) V).step t ≤ V.step g := by
  refine convex_measure_le_lem_4292 hx (α := convex_measure_eq_lem_2594 s (2 * A) g - 2 * A) (convex_measure_le_lem_3800 _ V g)
    (fun a ha => convex_measure_le_lem_1678 _ V fun b hb => ?_) (by simp) t
  have := convex_measure_le_lem_366 s (2 * A) hg hb
  push_cast at this
  linarith
end FilteredRingGrading

end PlacedTensorLiouville

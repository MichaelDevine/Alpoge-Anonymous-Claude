module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
open CoreArithmeticNs3666
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem ConvexMeasureNs412.convex_measure_prop_lem_4 {φ : ℝ → ℝ} (mono : Monotone φ) {C : ℝ} (h : ∀ a, |φ a| ≤ C) : ConvexMeasureNs412 φ :=
  ⟨mono, C, fun a => by nlinarith [h a, h 0, abs_nonneg (φ 0), abs_nonneg a]⟩

theorem convex_measure_eq_lem_4368 (t : ℝ≥0) : ConvexMeasureNs412 fun a => (t : ℝ) * a :=
  ⟨fun _ _ h => by gcongr, t, fun a => by
    simp only [abs_mul, NNReal.abs_eq]
    nlinarith [t.coe_nonneg, abs_nonneg a]⟩

private theorem convex_measure_eq_lem_6244 {φ ψ : ℝ → ℝ} (hφ : ConvexMeasureNs412 φ) (hψ : ConvexMeasureNs412 ψ) {K : ℝ≥0}
    (e : ψ + φ = fun a => (K : ℝ) * a) (z V : FilteredRingGrading L) :
    z ⊞₂ comp φ hφ V ⊞₂ comp ψ hψ V = z ⊞₂ K • V := by
  have h : ConvexMeasureNs412 (ψ + φ) := by rw [e]; exact convex_measure_eq_lem_4368 K
  rw [convex_measure_eq_lem_5090 (z ⊞₂ _), convex_measure_eq_lem_5090 z, convex_measure_eq_lem_4350 _ _ hψ hφ h, convex_measure_eq_lem_1244 K (convex_measure_eq_lem_4368 K),
    convex_measure_eq_lem_5090]
  congr

theorem convex_measure_eq_lem_5132 (x V : FilteredRingGrading L) (s t : ℝ≥0) : x ⊞₂ s • V ⊞₂ t • V = x ⊞₂ (s + t) • V := by
  rw [convex_measure_eq_lem_1244 s (convex_measure_eq_lem_4368 s), convex_measure_eq_lem_1244 t (convex_measure_eq_lem_4368 t)]
  exact convex_measure_eq_lem_6244 _ _ (by ext; simp; ring) x V

theorem convex_measure_le_of_mono_lem_10 {φ : ℝ → ℝ} (hφ : ConvexMeasureNs412 φ) {K : ℝ≥0} (h : Monotone fun a => K * a - φ a)
    (V x y : FilteredRingGrading L) :
    dist (x ⊞₂ K • V) (y ⊞₂ K • V) ≤ dist (x ⊞₂ comp φ hφ V) (y ⊞₂ comp φ hφ V) := by
  obtain ⟨C, hC⟩ := hφ.abelian_heights_le_lem_190
  have hψ : ConvexMeasureNs412 fun a => (K : ℝ) * a - φ a := ⟨h, K + C, fun a => by
    have := abs_sub ((K : ℝ) * a) (φ a)
    rw [abs_mul, NNReal.abs_eq] at this
    nlinarith [hC a, abs_nonneg a, K.coe_nonneg]⟩
  have e := convex_measure_eq_lem_6244 (L := L) hφ hψ (K := K) (by funext a; simp)
  rw [← e x, ← e y]
  simpa using convex_measure_eq_lem_4816 (comp _ hψ V) (x ⊞₂ comp φ hφ V) (y ⊞₂ comp φ hφ V) zero_le_one

def convex_measure_eq_lem_2594 (s : Finset ℝ) (ρ : ℝ≥0) (a : ℝ) : ℝ := ∑ g ∈ s, if g ≤ a then (ρ : ℝ) else 0
def monoSumDef_2 (s : Finset ℝ) (ρ : ℝ≥0) (n : ℕ) (a : ℝ) : ℝ :=
  ∑ g ∈ s, ρ * max 0 (min 1 (n * (a - g) + 1))

variable (s : Finset ℝ) (ρ : ℝ≥0)

private theorem convex_measure_le_lem_1458 {a b g : ℝ} (h : a ≤ b) :
    (if g ≤ a then (ρ : ℝ) else 0) ≤ if g ≤ b then (ρ : ℝ) else 0 := by
  split_ifs with h1 h2 <;> first | exact le_rfl | exact ρ.coe_nonneg | exact absurd (h1.trans h) h2

private theorem card_abs_sum_le_lem_22 {f : ℝ → ℝ} (h : ∀ g, 0 ≤ f g ∧ f g ≤ ρ) :
    |∑ g ∈ s, f g| ≤ s.card * ρ := by
  rw [abs_of_nonneg (Finset.sum_nonneg fun g _ => (h g).1)]
  simpa using Finset.sum_le_sum fun g (_ : g ∈ s) => (h g).2

theorem mono_card_abs_le_lem : Monotone (convex_measure_eq_lem_2594 s ρ) := fun _ _ hab =>
  Finset.sum_le_sum fun _ _ => convex_measure_le_lem_1458 ρ hab

theorem card_abs_le_lem_76 (a : ℝ) : |convex_measure_eq_lem_2594 s ρ a| ≤ s.card * ρ :=
  card_abs_sum_le_lem_22 s ρ fun g => by split_ifs <;> simp

theorem convex_measure_le_lem_1352 : ConvexMeasureNs412 (convex_measure_eq_lem_2594 s ρ) := ConvexMeasureNs412.convex_measure_prop_lem_4 (mono_card_abs_le_lem s ρ) (card_abs_le_lem_76 s ρ)

theorem convex_measure_le_lem_366 {g a : ℝ} (hg : g ∈ s) (h : a < g) : convex_measure_eq_lem_2594 s ρ a + ρ ≤ convex_measure_eq_lem_2594 s ρ g := by
  unfold convex_measure_eq_lem_2594
  rw [← Finset.add_sum_erase s _ hg, ← Finset.add_sum_erase s _ hg]
  simp only [not_le.2 h, le_refl, ite_true, ite_false, zero_add]
  linarith [Finset.sum_le_sum fun g' (_ : g' ∈ s.erase g) => convex_measure_le_lem_1458 ρ (g := g') h.le]

private theorem convex_measure_le_lem_3166 {a b g : ℝ} (n : ℕ) (h : a ≤ b) :
    ρ * max 0 (min 1 (n * (b - g) + 1)) - ρ * max 0 (min 1 (n * (a - g) + 1)) ≤
      ρ * (n * (b - a)) := by
  rw [← mul_sub]
  gcongr
  simp only [max_def, min_def]
  split_ifs <;> linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

theorem card_abs_le_lem_126 (n : ℕ) (a : ℝ) : |monoSumDef_2 s ρ n a| ≤ s.card * ρ :=
  card_abs_sum_le_lem_22 s ρ fun _ => ⟨mul_nonneg ρ.coe_nonneg (le_max_left _ _),
    mul_le_of_le_one_right ρ.coe_nonneg (max_le zero_le_one (min_le_left _ _))⟩

theorem mono_card_eq_lem (n : ℕ) : ConvexMeasureNs412 (monoSumDef_2 s ρ n) :=
  ConvexMeasureNs412.convex_measure_prop_lem_4 (fun a b hab => by unfold monoSumDef_2; gcongr) (card_abs_le_lem_126 s ρ n)

theorem mono_card_le_lem_2 (n : ℕ) :
    Monotone fun a => ((s.card * (ρ * n) : ℝ≥0) : ℝ) * a - monoSumDef_2 s ρ n a := by
  intro a b hab
  have := Finset.sum_le_sum fun g (_ : g ∈ s) => convex_measure_le_lem_3166 ρ (g := g) n hab
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at this
  simp only [monoSumDef_2]
  push_cast
  linarith

theorem tendsto_le_lem_30 (a : ℝ) : Tendsto (fun n => monoSumDef_2 s ρ n a) atTop (𝓝 (convex_measure_eq_lem_2594 s ρ a)) := by
  unfold monoSumDef_2 convex_measure_eq_lem_2594
  refine tendsto_finsetSum _ fun g _ => tendsto_const_nhds.congr' ?_
  by_cases hg : g ≤ a
  · exact .of_forall fun n => by simp [hg, mul_nonneg n.cast_nonneg (sub_nonneg.2 hg)]
  · have hga : 0 < g - a := by linarith [not_le.1 hg]
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (1 / (g - a))]
      with n hn
    have : (n : ℝ) * (a - g) + 1 ≤ 0 := by linarith [(div_lt_iff₀ hga).1 hn]
    simp [hg, min_eq_right (this.trans zero_le_one), max_eq_left this]

theorem tendsto_eq_lem_476 (V : FilteredRingGrading L) :
    Tendsto (fun n => comp _ (mono_card_eq_lem s ρ n) V) atTop (𝓝 (comp _ (convex_measure_le_lem_1352 s ρ) V)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hint : Tendsto (fun n : ℕ => ∫ a, (monoSumDef_2 s ρ n a - convex_measure_eq_lem_2594 s ρ a) ^ 2 ∂V.schemes_curves_eq_lem_2) atTop
      (𝓝 (∫ _a, (0 : ℝ) ∂V.schemes_curves_eq_lem_2)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * (s.card * ρ)) ^ 2)
      (fun n => ?_) (integrable_const _) (fun n => Eventually.of_forall fun a => ?_)
      (Eventually.of_forall fun a => ?_)
    · exact (((mono_card_eq_lem s ρ n).mono.measurable.sub (mono_card_abs_le_lem s ρ).measurable).pow_const
        2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_pow, two_mul]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (card_abs_le_lem_126 s ρ n a) (card_abs_le_lem_76 s ρ a))) 2
    · simpa using ((tendsto_le_lem_30 s ρ a).sub_const (convex_measure_eq_lem_2594 s ρ a)).pow 2
  rw [integral_zero] at hint
  refine (Real.sqrt_zero ▸ hint.sqrt).congr fun n => ?_
  rw [← integral_eq_lem_262 _ _ (mono_card_eq_lem s ρ n) (convex_measure_le_lem_1352 s ρ) V, Real.sqrt_sq dist_nonneg]

theorem convex_measure_le_lem_3726 (V x y : FilteredRingGrading L) : ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤
    dist (x ⊞₂ comp _ (convex_measure_le_lem_1352 s ρ) V) (y ⊞₂ comp _ (convex_measure_le_lem_1352 s ρ) V) := by
  have hc (z : FilteredRingGrading L) := (convex_measure_le_of_cont_lem_2.tendsto _).comp
    ((tendsto_const_nhds (x := z)).prodMk_nhds (tendsto_eq_lem_476 s ρ V))
  refine ge_of_tendsto ((hc x).dist (hc y)) (Eventually.of_forall fun n => ?_)
  exact (ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ _).trans
    (convex_measure_le_of_mono_lem_10 (mono_card_eq_lem s ρ n) (mono_card_le_lem_2 s ρ n) V x y)

theorem convex_measure_le_lem_3800 {φ : ℝ → ℝ} (hφ : ConvexMeasureNs412 φ) (V : FilteredRingGrading L) (g : ℝ) :
    V.step g ≤ (comp φ hφ V).step (φ g) := by
  rw [abs_le_lem_2240]
  exact le_iSup₂_of_le (f := fun b (_ : b ∈ {b | φ g ≤ φ b}) => V.step b) g
    (le_refl (φ g)) le_rfl

theorem convex_measure_le_lem_1678 {φ : ℝ → ℝ} (hφ : ConvexMeasureNs412 φ) (V : FilteredRingGrading L) {g a : ℝ} (h : ∀ b < g, φ b < a) :
    (comp φ hφ V).step a ≤ V.step g := by
  rw [abs_le_lem_2240]
  exact iSup₂_le fun b hb => V.anti (not_lt.1 fun hbg => (h b hbg).not_ge hb)

theorem convex_measure_le_lem_4368 {φ : ℝ → ℝ} (hφ : ConvexMeasureNs412 φ) (V : FilteredRingGrading L) (g a : ℝ) :
    V.step g ≤ (comp φ hφ V).step a ∨ (comp φ hφ V).step a ≤ V.step g := by
  by_cases hb : ∃ b ≤ g, a ≤ φ b
  · obtain ⟨b, hbg, hab⟩ := hb
    exact .inl ((V.anti hbg).trans ((convex_measure_le_lem_3800 hφ V b).trans ((comp φ hφ V).anti hab)))
  · push Not at hb
    exact .inr (convex_measure_le_lem_1678 hφ V fun b hbg => hb b hbg.le)

theorem convex_measure_le_lem_4292 {x Z : FilteredRingGrading L} {A α β : ℝ} (hx : ConvexMeasureNs78 x A) {c : L} (hβ : c ≤ Z.step β)
    (hα : ∀ a > α, Z.step a ≤ c) (abelian_heights_eq_lem_3072 : α + 2 * A ≤ β) (t : ℝ) :
    c ≤ (x ⊞₂ Z).step t ∨ (x ⊞₂ Z).step t ≤ c := by
  by_cases ht : t ≤ β - A
  · have e := convex_measure_le_lem_2472 x Z (-A) (t + A)
    simp [hx.low (-A) le_rfl] at e
    exact .inl (hβ.trans ((Z.anti (by linarith)).trans e))
  · right
    rw [convex_measure_prop_lem_1492]
    refine (iInf₂_le ((α + A + t) / 2) (Set.mem_Iio.2 (by linarith))).trans (iSup_le fun a => ?_)
    by_cases ha : a ≤ A
    · exact inf_le_right.trans (hα _ (by linarith))
    · simp [hx.high a (not_le.1 ha)]

theorem convex_measure_le_lem_3462 {x : FilteredRingGrading L} {A : ℝ≥0} (hx : ConvexMeasureNs78 x A) (V : FilteredRingGrading L) {g : ℝ}
    (hg : g ∈ s) (t : ℝ) :
    V.step g ≤ (x ⊞₂ comp _ (convex_measure_le_lem_1352 s (2 * A)) V).step t ∨
      (x ⊞₂ comp _ (convex_measure_le_lem_1352 s (2 * A)) V).step t ≤ V.step g := by
  refine convex_measure_le_lem_4292 (α := convex_measure_eq_lem_2594 s (2 * A) g - 2 * A) hx
    (convex_measure_le_lem_3800 (convex_measure_le_lem_1352 s (2 * A)) V g)
    (fun a ha => convex_measure_le_lem_1678 (convex_measure_le_lem_1352 s (2 * A)) V fun b hb => ?_) (by linarith) t
  have := convex_measure_le_lem_366 s (2 * A) hg hb
  push_cast at this
  linarith
end FilteredRingGrading

end PlacedTensorLiouville

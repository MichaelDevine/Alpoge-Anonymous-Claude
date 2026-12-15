module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureShapes
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs228
public import Proofs.ConvexMeasure.CoreArithmeticNs3406ConvexMeasureLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs170
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem convex_measure_eq_of_log_lem {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a)
    (haS : ∀ i μ, (a i μ : ℝ) ≤ S) (hS : 1 ≤ S) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    ConvexMeasureShapesNs ω S n (fun _ (_ : Unit) => a) :=
  ⟨fun _ _ => ⟨fun _ => ha, fun _ => haS⟩, by simpa using hS, hn⟩

theorem convex_measure_le_lem_4164 {γ : ℝ → ℝ} (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) (N i : ℕ) (μ : ℝ) :
    (card_exists_lem_2 γ e N i μ : ℝ) ≤ N / 4 := by
  simp only [card_exists_lem_2]
  rw [Real.coe_toNNReal _ (CoreArithmeticNs3406.convex_measure_le_lem_2340 _ _ _ _)]
  exact CoreArithmeticNs3406.convex_measure_le_lem_4164 (hγ μ) he N i

theorem convex_measure_prop_of_measurable_lem_34 {γ : ℝ → ℝ} (h_step_hyp_26646 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {N n : ℕ}
    (hz : ∀ i, n ≤ i → ∀ μ, card_exists_lem_2 γ e N i μ = 0) : ConvexMeasureNs1910 n (card_exists_lem_2 γ e N) := by
  refine ⟨fun i => (CoreArithmeticNs3406.measurable_eq_lem_224 h_step_hyp_26646 e N i).real_toNNReal, ⟨(N : ℝ≥0) / 4, fun i μ => ?_⟩,
    fun i μ => ?_, fun i hi => funext (hz i hi)⟩
  · rw [← NNReal.coe_le_coe]
    push_cast
    exact convex_measure_le_lem_4164 hγ he N i μ
  · exact Real.toNNReal_le_toNNReal (CoreArithmeticNs3406.convex_measure_le_lem_1464 he N (Nat.le_succ i))

theorem log_le_lem_954 {ω : ConvexMeasureNs10} {S : ℝ} (hS : 1 ≤ S) {n q : ℕ} (hq : ArtinGaloisNs1154 ω S n (fun _ : Unit => q)) :
    ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
  intro P hP
  obtain ⟨diff_on_diff_exists_lem_8, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := hq ()
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
  have h4 : (P : ℝ) ^ n ≤ q := by
    have : (1 : ℝ) ≤ 4 * S ^ 20 := by nlinarith [one_le_pow₀ (n := 20) hS]
    nlinarith [polynomial_rings_le_of_mvpoly_poly_lem_152 P hP, pow_pos (lt_of_lt_of_le one_pos hP1) n]
  have hpos : (0 : ℝ) < (P : ℝ) ^ n := pow_pos (lt_of_lt_of_le one_pos hP1) n
  calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := by rw [Real.log_pow]
    _ ≤ Real.log q := Real.log_le_log hpos h4
    _ ≤ S := diff_on_diff_exists_lem_8

theorem convex_measure_eq_lem_4826 {ω : ConvexMeasureNs10} {S : ℝ} {j n q : ℕ} (hjn : j ≤ n) (hq : ArtinGaloisNs1154 ω S n (fun _ : Unit => q)) :
    ArtinGaloisNs1154 ω S j (fun _ : Unit => q) := by
  intro α
  obtain ⟨diff_on_diff_exists_lem_8, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := hq α
  refine ⟨diff_on_diff_exists_lem_8, fun P hP => le_trans ?_ (polynomial_rings_le_of_mvpoly_poly_lem_152 P hP)⟩
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
  have hS : (0 : ℝ) ≤ 4 * S ^ 20 := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 hjn) (by norm_num)) (by positivity)

theorem convex_measure_eq_lem_1016 {ω : ConvexMeasureNs10} {S : ℝ} {n q₀ q q₁ : ℕ} (h₀ : ArtinGaloisNs1154 ω S n (fun _ : Unit => q₀))
    (h₁ : ArtinGaloisNs1154 ω S n (fun _ : Unit => q₁)) (hq₀ : q₀ ≤ q) (hq₁ : q ≤ q₁) (hq : 0 < q) :
    ArtinGaloisNs1154 ω S n (fun _ : Unit => q) := by
  intro α
  refine ⟨le_trans (Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast hq₁)) (h₁ α).1,
    fun P hP => le_trans ((h₀ α).2 P hP) (by exact_mod_cast hq₀)⟩

theorem convex_measure_eq_of_measurable_mono_lem {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) {F : ℝ≥0 → ℝ≥0} (hF : Monotone F)
    (hF0 : F 0 = 0) (h_eq_hyp_1120 : Measurable F) : ConvexMeasureNs1910 n (fun i μ => F (a i μ)) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => h_eq_hyp_1120.comp (hm i), ⟨F B, fun i μ => hF (hB i μ)⟩, fun i μ => hF (hd i μ), fun i hi => ?_⟩
  funext μ
  simp [hz i hi, hF0]

theorem convex_measure_eq_lem_3072 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hb : ConvexMeasureNs1910 n b) :
    ConvexMeasureNs1910 n (fun i μ => a i μ + b i μ) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hb
  refine ⟨fun i => (hm i).add (hm' i), ⟨B + B', fun i μ => add_le_add (hB i μ) (hB' i μ)⟩,
    fun i μ => add_le_add (hd i μ) (hd' i μ), fun i hi => ?_⟩
  funext μ
  simp [hz i hi, hz' i hi]

theorem convex_measure_lt_lem_360 (j : ℕ) (lo hi : ℝ) : ConvexMeasureNs1910 j (core_arithmetic_prop_of_matrix_lem j (Set.Ioc lo hi)) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold core_arithmetic_prop_of_matrix_lem
    split_ifs
    · exact measurable_const.indicator measurableSet_Ioc
    · exact measurable_const
  · unfold core_arithmetic_prop_of_matrix_lem
    split_ifs
    · by_cases hμ : μ ∈ Set.Ioc lo hi <;> simp [Set.indicator_apply, hμ]
    · simp
  · unfold core_arithmetic_prop_of_matrix_lem
    by_cases h : m + 1 < j
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact zero_le
  · funext μ
    unfold core_arithmetic_prop_of_matrix_lem
    rw [if_neg (by omega)]

end AnalyticZeroFree.ConvexMeasureNs170

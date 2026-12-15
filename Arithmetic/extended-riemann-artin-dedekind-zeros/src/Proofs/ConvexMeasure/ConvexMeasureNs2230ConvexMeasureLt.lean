module

public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLePart4
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLt
public import Proofs.ConvexMeasure.AnalyticZeroFreeMeasurableLt22
public import Proofs.ConvexMeasure.AnalyticZeroFreeExpLe84

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs2230

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem convex_measure_lt_lem_262 {g : CoreArithmeticNs2422} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.absDef_114 i) (hj : μ ∈ g.absDef_114 j) : i = j := by
  by_contra coeff_ne_zero_of_val_lem
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.absDef_114 a → μ ∈ g.absDef_114 b → False := by
    intro a b hab ha hb
    have h1 : ((a : ℝ) + 1) * g.η ≤ (b : ℝ) * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hab) g.val_fld_6058.le
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.val_fld_5168.le
    simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at ha hb
    linarith [ha.2, hb.1]
  rcases Nat.lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
  · exact key h hi hj
  · exact key h hj hi

def convexMeasureDef_646 (g : CoreArithmeticNs2422) (l L m : ℕ) (hK : l + L ≤ g.K) : TowerConstants g L where
  scheme_eq_lem_284 := fun i => if i < l + L then m else 0
  anti := by
    intro i j hij
    show (if j < l + L then m else 0) ≤ (if i < l + L then m else 0)
    by_cases h1 : i < l + L
    · rw [if_pos h1]
      split_ifs <;> omega
    · rw [if_neg h1, if_neg (by omega)]
  flat := by
    intro i hi
    show (if i < l + L then m else 0) = (if 0 < l + L then m else 0)
    rw [if_pos (by omega), if_pos (by omega)]
  zero := by
    intro i hi
    show (if i < l + L then m else 0) = 0
    rw [if_neg (by omega)]

theorem convex_measure_le_lem_612 (g : CoreArithmeticNs2422) (l L m : ℕ) (hK : l + L ≤ g.K) : (convexMeasureDef_646 g l L m hK).n ≤ m := by
  show (if 0 < l + L then m else 0) ≤ m
  split_ifs <;> omega

theorem convex_measure_mem_lem_364 (g : CoreArithmeticNs2422) (l L m : ℕ) (hK : l + L ≤ g.K) (i : ℕ) :
    (convexMeasureDef_646 g l L m hK).card_le_lem_910 i = if i ∈ Finset.Ico l (l + L) then m else 0 := by
  show (if i < l + L then m else 0) - (if i + L < l + L then m else 0) = _
  by_cases h1 : i < l + L
  · by_cases h2 : l ≤ i
    · rw [if_pos h1, if_neg (by omega), if_pos (Finset.mem_Ico.mpr ⟨h2, h1⟩), Nat.sub_zero]
    · rw [if_pos h1, if_pos (by omega), Nat.sub_self,
        if_neg (fun h => by rw [Finset.mem_Ico] at h; omega)]
  · rw [if_neg h1, if_neg (by omega), if_neg (fun h => by rw [Finset.mem_Ico] at h; omega)]

theorem convex_measure_lt_lem_314 {g : CoreArithmeticNs2422} {L : ℕ} (t : TowerConstants g L) {n i₀ d : ℕ} {μ : ℝ} (hmem : μ ∈ g.absDef_114 i₀)
    (hi : i₀ < n) : t.IsSumLtPred4 n d μ = if d < t.card_le_lem_910 i₀ then 1 else 0 := by
  unfold TowerConstants.IsSumLtPred4
  rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_range.mpr hi)]
  · split_ifs
    · exact Set.indicator_of_mem hmem _
    · rfl
  · intro j _ hj
    split_ifs
    · exact Set.indicator_of_notMem (fun h' => hj (convex_measure_lt_lem_262 h' hmem)) _
    · rfl

theorem convex_measure_eq_zero_lem_888 {g : CoreArithmeticNs2422} {L : ℕ} (t : TowerConstants g L) {n d : ℕ} {μ : ℝ}
    (h' : ∀ i < n, μ ∉ g.absDef_114 i) : t.IsSumLtPred4 n d μ = 0 := by
  unfold TowerConstants.IsSumLtPred4
  refine Finset.sum_eq_zero fun i hi => ?_
  split_ifs
  · exact Set.indicator_of_notMem (h' i (Finset.mem_range.mp hi)) _
  · rfl

theorem exp_le_of_prime_lem (hS : IsExpGaloisExistsPred) : ∃ cF : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 cF sc g →
    ∀ (q₀ : ℕ) [NeZero q₀], q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → ConvexMeasureNs1910 m a → (∀ j μ, a j μ ≤ 1) → g.CoreArithmeticNs2604 a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.absDef_114 i) →
    ∀ k : ℕ, m ≤ k → sc.Y ^ sc.n * (g.β * sc.T) ^ (cF * (sc.n + 1)) ≤ (q₀ : ℝ) ^ k →
      (q₀ : ℝ) ^ k ≤ Real.exp sc.T →
    (∀ η : ℕ → ℝ → ℝ≥0, ConvexMeasureNs1910 sc.n η → g.CoreArithmeticNs2604 η → (∀ j μ, η j μ ≤ 1) →
      Nonempty (w.ConvexMeasureNs1206 sc (q₀ ^ k) η)) →
    ∃ (η : ℕ → ℝ → ℝ≥0) (J' : w.ConvexMeasureNs1206 sc (q₀ ^ k) η), (∀ j μ, a j μ ≤ η j μ) ∧
      ∀ X : towerBound → ZMod (q₀ ^ k), MatrixLinearNs1134 X →
        tensorLiouvilleDef_126 (J'.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (X o).val / q₀ ^ m) ≤ 1 / sc.T := by
  obtain ⟨c, hc⟩ := AnalyticZeroFree.artinGaloisDef_14 hS (artin_galois_eq_of_galois_lem_2 hS)
  refine ⟨c, ?_⟩
  intro w sc g h_card_lt_hyp q₀ _ hq h_step_hyp_43328 l L h_step_hyp_45838 h_le_hyp_860 a m hm ha polynomial_rings_lt_lem_106 _ haw k artin_galois_eq_lem_782 polynomial_rings_le_of_mvpoly_poly_lem_152 mvpoly_poly_ideal_exists_lem_42 h_step_hyp_23306
  have core_arithmetic_eq_lem_4152 : (convexMeasureDef_646 g l L m h_step_hyp_45838).n ≤ m := convex_measure_le_lem_612 g l L m h_step_hyp_45838
  have h_step_hyp_15200 : ((convexMeasureDef_646 g l L m h_step_hyp_45838).trunc (convexMeasureDef_646 g l L m h_step_hyp_45838).n).convex_measure_eq_lem_2594 =
      (convexMeasureDef_646 g l L m h_step_hyp_45838).IsSumLtPred4 g.K := TowerConstants.core_arithmetic_lt_lem_216 _
  have hIs : ConvexMeasureNs1910 sc.n ((convexMeasureDef_646 g l L m h_step_hyp_45838).trunc (convexMeasureDef_646 g l L m h_step_hyp_45838).n).convex_measure_eq_lem_2594 :=
    TowerConstants.convex_measure_eq_zero_lem_378 _ (core_arithmetic_eq_lem_4152.trans hm)
  have h_mem_hyp_1824 : g.CoreArithmeticNs2604 ((convexMeasureDef_646 g l L m h_step_hyp_45838).trunc (convexMeasureDef_646 g l L m h_step_hyp_45838).n).convex_measure_eq_lem_2594 := by
    rw [h_step_hyp_15200]
    refine ⟨fun d i hi μ hμ μ' hμ' => ?_, fun d μ hμ => convex_measure_eq_zero_lem_888 _ hμ⟩
    rw [convex_measure_lt_lem_314 _ hμ hi, convex_measure_lt_lem_314 _ hμ' hi]
  have hle : ∀ j μ, ((convexMeasureDef_646 g l L m h_step_hyp_45838).trunc (convexMeasureDef_646 g l L m h_step_hyp_45838).n).convex_measure_eq_lem_2594 j μ ≤ 1 := by
    intro j μ
    rw [h_step_hyp_15200]
    by_cases hμ : ∃ i < g.K, μ ∈ g.absDef_114 i
    · obtain ⟨i, hi, h_step_hyp_31552⟩ := hμ
      rw [convex_measure_lt_lem_314 _ h_step_hyp_31552 hi]
      split_ifs
      · exact le_rfl
      · exact zero_le_one
    · push_neg at hμ
      rw [convex_measure_eq_zero_lem_888 _ hμ]
      exact zero_le_one
  have IsSumExistsPred28 : ∀ j μ, a j μ ≤ ((convexMeasureDef_646 g l L m h_step_hyp_45838).trunc (convexMeasureDef_646 g l L m h_step_hyp_45838).n).convex_measure_eq_lem_2594 j μ := by
    intro j μ
    by_cases h0 : a j μ = 0
    · rw [h0]; exact zero_le
    · obtain ⟨i, h_step_hyp_39924, h_step_hyp_31552⟩ := haw j μ h0
      have hjm : j < m := by
        by_contra hj
        exact h0 (by rw [ha.2.2.2 j (not_lt.mp hj)]; rfl)
      have h_step_hyp_53404 : i < g.K := by
        have := (Finset.mem_Ico.mp h_step_hyp_39924).2
        omega
      rw [h_step_hyp_15200, convex_measure_lt_lem_314 _ h_step_hyp_31552 h_step_hyp_53404, convex_measure_mem_lem_364, if_pos h_step_hyp_39924, if_pos hjm]
      exact polynomial_rings_lt_lem_106 j μ
  obtain ⟨J⟩ := h_step_hyp_23306 _ hIs h_mem_hyp_1824 hle
  refine ⟨_, J, IsSumExistsPred28, fun X hX => ?_⟩
  exact hc w sc g h_card_lt_hyp ⟨q₀, hq⟩ h_step_hyp_43328 L (convexMeasureDef_646 g l L m h_step_hyp_45838) (core_arithmetic_eq_lem_4152.trans hm) h_le_hyp_860 k m core_arithmetic_eq_lem_4152 artin_galois_eq_lem_782 polynomial_rings_le_of_mvpoly_poly_lem_152 mvpoly_poly_ideal_exists_lem_42 J X hX

end ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs2230

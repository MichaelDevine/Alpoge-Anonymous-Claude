module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs1030ConvexMeasure270
public import Proofs.ConvexMeasure.ConvexMeasureNs1488AbsVariant4
public import Proofs.ConvexMeasure.ConvexMeasureNs1076CombinatoricsGraphEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesLogExpIff
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasure1458
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasure686

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs576

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight ArtinDedekindLSeries.ConvexMeasureNs1488

section MatrixLinearAlgebraNs2

variable {r : ℕ}

private theorem convex_measure_le_lem_2144 (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : 0 ≤ matrixLinearDef_1192 a b j μ := le_max_left _ _

private theorem convex_measure_le_lem_488 {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : matrixLinearDef_1192 a b j μ ≤ 3 * a * b j μ := by
  unfold matrixLinearDef_1192
  have hb : (0 : ℝ) ≤ b j μ := NNReal.coe_nonneg _
  have h1 := min_le_left (a * b j μ) μ
  have h2 := min_le_right (a * b j μ) μ
  have h3 : 0 ≤ a * b j μ := mul_nonneg ha hb
  refine max_le (by positivity) ?_
  nlinarith

private theorem abs_le_lem_54 {a : ℝ} (ha : 0 ≤ a) {x y : ℝ} (hxy : x ≤ y) (μ : ℝ) :
    |max 0 (6 * min (a * x) μ - 3 * a * x - 2 * μ) - max 0 (6 * min (a * y) μ - 3 * a * y - 2 * μ)| ≤
      3 * a * (y - x) := by
  have hax : a * x ≤ a * y := mul_le_mul_of_nonneg_left hxy ha
  have matrixLinearDef_1242 : |(6 * min (a * x) μ - 3 * a * x - 2 * μ) - (6 * min (a * y) μ - 3 * a * y - 2 * μ)| ≤
      3 * a * (y - x) := by
    rw [abs_le]
    rcases min_cases (a * x) μ with ⟨h1, h_eq_hyp_8490⟩ | ⟨h1, h_eq_hyp_8490⟩ <;>
      rcases min_cases (a * y) μ with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> rw [h1, h2] <;> constructor <;> linarith
  calc _ = |max (6 * min (a * x) μ - 3 * a * x - 2 * μ) 0 - max (6 * min (a * y) μ - 3 * a * y - 2 * μ) 0| := by
        rw [max_comm 0, max_comm 0]
    _ ≤ _ := abs_max_sub_max_le_abs _ _ _
    _ ≤ _ := matrixLinearDef_1242

private theorem convex_measure_le_of_abs_lem_16 {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) {j j' : ℕ} {μ : ℝ} (hb : b j' μ ≤ b j μ) {ρ : ℝ}
    (hρ : |ρ| ≤ r / 2) :
    3 * a * r * (b j' μ : ℝ) / 2 + matrixLinearDef_1192 a b j' μ * ρ ≤ 3 * a * r * (b j μ : ℝ) / 2 + matrixLinearDef_1192 a b j μ * ρ := by
  have hb' : (b j' μ : ℝ) ≤ b j μ := by exact_mod_cast hb
  have h := abs_le_lem_54 ha hb' μ
  have hpos : 0 ≤ 3 * a * ((b j μ : ℝ) - b j' μ) := mul_nonneg (by positivity) (by linarith)
  have hm : (matrixLinearDef_1192 a b j' μ - matrixLinearDef_1192 a b j μ) * ρ ≤ 3 * a * ((b j μ : ℝ) - b j' μ) * (r / 2) := by
    calc _ ≤ |(matrixLinearDef_1192 a b j' μ - matrixLinearDef_1192 a b j μ) * ρ| := le_abs_self _
      _ = |matrixLinearDef_1192 a b j' μ - matrixLinearDef_1192 a b j μ| * |ρ| := abs_mul _ _
      _ ≤ _ := mul_le_mul h hρ (abs_nonneg _) hpos
  nlinarith

private theorem abs_le_lem_1672 (i : Fin (r + 1)) : |ConvexMeasureNs188.rho r i| ≤ r / 2 := by
  unfold ConvexMeasureNs188.rho
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith

end MatrixLinearAlgebraNs2

private theorem convex_measure_exists_lem_366 {m n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : AnalyticZeroFree.ConvexMeasureNs1910 m b) (hmn : m ≤ n) :
    AnalyticZeroFree.ConvexMeasureNs1910 n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun j hj => hb.2.2.2 j (hmn.trans hj)⟩

private theorem convex_measure_prop_lem_1334 {n r : ℕ} {a : ℝ} (ha : 0 ≤ a) {b c : ℕ → ℝ → ℝ≥0} (h_le_hyp_6578 : AnalyticZeroFree.ConvexMeasureNs1910 n b)
    (h_mem_hyp_1054 : AnalyticZeroFree.ConvexMeasureNs1910 n c) (hb1 : ∀ m μ, b m μ ≤ 1) (hcf : ∀ m μ, b m μ + c (m + 1) μ ≤ c m μ) :
    IsConvexMeasureEqPred56 n (convexMeasureDef_196 r a b c) := by
  obtain ⟨artin_galois_exists_lem_376, ⟨matrixDetMatrixDef_18, h_step_hyp_18248⟩, hba, hbz⟩ := h_le_hyp_6578
  obtain ⟨abs_eq_lem_1044, ⟨MatrixLinearNs2072, hBc⟩, hca, hcz⟩ := h_mem_hyp_1054
  intro i
  refine ⟨fun m => ?_, ⟨(3 * a * (MatrixLinearNs2072 + r / 2) + 6 * a * r).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · have hb := artin_galois_exists_lem_376 m
    have hc := abs_eq_lem_1044 m
    refine Measurable.indicator ?_ (measurableSet_Ici : MeasurableSet (Set.Ici (0.76 * a)))
    unfold matrixLinearDef_1192
    fun_prop
  · simp only [convexMeasureDef_196, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (c m μ : ℝ) ≤ MatrixLinearNs2072 := by exact_mod_cast hBc m μ
      have h_le_hyp_7696 : (b m μ : ℝ) ≤ 1 := by exact_mod_cast hb1 m μ
      have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ b m μ := NNReal.coe_nonneg _
      have hg0 := convex_measure_le_lem_2144 a b m μ
      have hg := convex_measure_le_lem_488 ha b m μ
      have hρ := (abs_le.mp (abs_le_lem_1672 (r := r) i)).2
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      have h1 : matrixLinearDef_1192 a b m μ * ConvexMeasureNs188.rho r i ≤ matrixLinearDef_1192 a b m μ * (r / 2) := mul_le_mul_of_nonneg_left hρ hg0
      have h2 : matrixLinearDef_1192 a b m μ * (r / 2) ≤ 3 * a * (r / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
      have h3 : a * c m μ ≤ a * MatrixLinearNs2072 := mul_le_mul_of_nonneg_left hc ha
      have h4 : a * r * b m μ ≤ a * r * 1 := mul_le_mul_of_nonneg_left h_le_hyp_7696 (mul_nonneg ha hr)
      have h5 : (0 : ℝ) ≤ a * r := mul_nonneg ha hr
      linarith
    · exact zero_le
  · simp only [convexMeasureDef_196, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have h_le_hyp_13950 : (b m μ : ℝ) + c (m + 1) μ ≤ c m μ := by exact_mod_cast hcf m μ
      have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ b m μ := NNReal.coe_nonneg _
      have h := convex_measure_le_of_abs_lem_16 (r := r) ha b (hba m μ) (abs_le_lem_1672 i)
      nlinarith
    · exact le_refl _
  · funext μ
    have polynomial_rings_eq_lem_496 : b m μ = 0 := by simp [hbz m hm]
    have hc0 : c m μ = 0 := by simp [hcz m hm]
    have hg : matrixLinearDef_1192 a b m μ = 0 := by
      unfold matrixLinearDef_1192
      rw [polynomial_rings_eq_lem_496]
      simp only [NNReal.coe_zero, mul_zero, sub_zero]
      apply max_eq_left
      have := min_le_left (0 : ℝ) μ
      have := min_le_right (0 : ℝ) μ
      linarith
    simp only [convexMeasureDef_196, Set.indicator, Pi.zero_apply]
    rw [hg, polynomial_rings_eq_lem_496, hc0]
    simp

theorem convex_measure_eq_zero_lem_836 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc : ℝ} {h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    (∀ α j k, (h_step_hyp_58240 α j k : ℝ) ≤ r * ((h_step_hyp_58240 α j k : ℝ) - h_step_hyp_58240 α (j + 1) k)) →
    (∀ α j k, h_step_hyp_58240 α j k ≤ CoreArithmeticNs130.primePrimeDef_36 r η k₀ α.2 j k) → (∀ α j k, ¬ CoreArithmeticNs130.IsExpLePred24 η k → h_step_hyp_58240 α j k = 0) →
    (∀ x : ArtinGaloisNs1314 Φ β r, AnalyticZeroFree.ConvexMeasureNs1910 sc.n (ConvexMeasureNs1030.IsConvexMeasureExistsPred54 h η β r h_step_hyp_58240 x)) ∧
    (∀ α, IsConvexMeasureEqPred56 sc.n (convexMeasureDef_196 (convexMeasureDef_68 β r) (convexMeasureDef_756 h) ((h_step_hyp_58240 α).convex_measure_eq_lem_2594 h η) (AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => (r : ℝ≥0) * h_step_hyp_58240 α j k) h η))) ∧
    (∀ α, IsConvexMeasureEqPred56 sc.n (fun l : Fin (convexMeasureDef_68 β r + 1) => (convexMeasureDef_426 (β := β) h η h_step_hyp_58240 (α, l)).convex_measure_eq_lem_2594 h η)) := by
  refine ⟨0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc h_step_hyp_58240 hN hR hst hle hoff
  have hrn : r ≤ sc.n := hR.r_le
  have h_step_hyp_7150 : ∀ α, (h_step_hyp_58240 α).ConvexMeasureSitesNs2 r k₀ (logDef_50 η) := fun α =>
    convex_measure_prop_lem_1458 hN (hst α) (hle α) (hoff α)
  refine ⟨fun x => ?_, fun α => ?_, fun α l => ?_⟩
  · exact ConvexMeasureNs1076.combinatorics_graph_eq_lem_3096 (AbelianHeightsNs136.measurable_lt_lem_22 (h_step_hyp_7150 x.1) h η) hrn _
  · have hc : AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => (r : ℝ≥0) * h_step_hyp_58240 α j k) h η = (r : ℝ≥0) • (h_step_hyp_58240 α).convex_measure_eq_lem_2594 h η := by
      funext j μ
      simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hc]
    refine convex_measure_prop_lem_1334 (by unfold convexMeasureDef_756; linarith [hN.h_pos])
      (convex_measure_exists_lem_366 (AbelianHeightsNs136.measurable_lt_lem_22 (h_step_hyp_7150 α) h η) hrn)
      (ConvexMeasureNs1076.combinatorics_graph_eq_lem_3096 (AbelianHeightsNs136.measurable_lt_lem_22 (h_step_hyp_7150 α) h η) hrn _) (fun m μ => ?_) (fun m μ => ?_)
    · simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594]
      split_ifs
      · exact (h_step_hyp_7150 α).2.1 _ _
      · exact zero_le_one
    · simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, Pi.smul_apply, smul_eq_mul]
      split_ifs
      · have hs := hst α m (⌈Real.log (μ / h) / η⌉ - 1)
        rw [← NNReal.coe_le_coe]
        push_cast
        linarith
      · simp
  · exact convex_measure_exists_lem_366 (AbelianHeightsNs136.measurable_lt_lem_22 (convex_measure_prop_lem_686 hN (h_step_hyp_7150 α) (Nat.lt_succ_iff.mp l.isLt)) h η) hrn

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs576

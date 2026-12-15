module

public import Proofs.CoreArithmetic.CoreArithmeticNs2038MatrixLinearNs104
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ConvexMeasureBoxNs4BoxConvexMeasureEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2038.CombinatoricsGraphNs756

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

theorem core_arithmetic_eq_lem_19516 (P : AbelianHeightsNs136) (f : ℝ≥0 → ℝ≥0) (hf : f 0 = 0) (h η : ℝ) :
    AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => f (P j k)) h η = fun j μ => f (P.convex_measure_eq_lem_2594 h η j μ) := by
  funext j μ
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
  split_ifs <;> simp [hf]

theorem convex_measure_eq_of_mono_lem_22 {P : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : f 0 = 0)
    (hmono : Monotone f) (hle : ∀ x, x ≤ 1 → f x ≤ 1) : AbelianHeightsNs136.ConvexMeasureSitesNs2 (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k => hmono.comp_antitone (h1 k), fun j k => hle _ (h2 j k), fun j k hj => by simp [h3 j k hj, hf],
    fun j k coeff_ne_zero_of_val_lem => h4 j k ?_⟩
  intro h0
  apply coeff_ne_zero_of_val_lem
  simp [h0, hf]

theorem log_prop_lem_22 (r : ℕ) (hr : 1 ≤ r) {η : ℝ} (hη : 0 < η) {k₀ : ℤ} (hk₀ : k₀ ≤ 0) (i : ℕ) :
    (IsLogLePred52 r η k₀ i).ConvexMeasureSitesNs2 r k₀ ⌈Real.log 2 / η⌉ := by
  have hK : (0 : ℤ) < ⌈Real.log 2 / η⌉ := Int.ceil_pos.mpr (div_pos (Real.log_pos one_lt_two) hη)
  have hr0 : (0 : ℝ≥0) < 5 * (r : ℝ≥0) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [IsLogLePred52]
    split_ifs with schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1694 hj hj'
    · gcongr
    · exact le_rfl
    · omega
    · exact zero_le_one
    · exact le_rfl
    · exact le_rfl
  · intro j k
    simp only [IsLogLePred52]
    split_ifs
    · rw [div_le_one hr0]
      have : r - (i + j) ≤ 5 * r := by omega
      exact_mod_cast this
    · exact le_rfl
    · exact zero_le_one
    · exact zero_le_one
  · intro j k hj
    simp only [IsLogLePred52]
    have : r - (i + j) = 0 := by omega
    split_ifs with schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1694 hj'
    · simp [this]
    · omega
    · rfl
    · rfl
  · intro j k coeff_ne_zero_of_val_lem
    by_contra hk
    apply coeff_ne_zero_of_val_lem
    simp only [IsLogLePred52]
    rw [if_neg (by omega), if_neg (by omega)]

def combinatoricsGraphDef_438 {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {F G : ℕ → ℝ → ℝ≥0} (e : F = G)
    (ζ : ZmodLogZmodStruct w sc q F) : ZmodLogZmodStruct w sc q G :=
  e ▸ ζ

theorem combinatorics_graph_eq_lem_3682 {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {F G : ℕ → ℝ → ℝ≥0} (e : F = G)
    (ζ : ZmodLogZmodStruct w sc q F) : (combinatoricsGraphDef_438 e ζ).toConvexMeasureNs1988 = ζ.toConvexMeasureNs1988 := by
  subst e
  rfl

theorem combinatorics_graph_prop_lem_1310 {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {F G : ℕ → ℝ → ℝ≥0} (e : F = G)
    {ζ : ZmodLogZmodStruct w sc q F} (hζ : ConvexMeasureNs1482.AbsZmodStruct2 ζ) : ConvexMeasureNs1482.AbsZmodStruct2 (combinatoricsGraphDef_438 e ζ) := by
  subst e
  exact hζ

theorem card_eq_lem_188 {w : CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (c : ℝ≥0) {F G : ∀ α, ConvexMeasureNs1988 w (Γ α)} {e : σ → ℝ} (h : ∀ α, MatrixLinearExpansionNs (ConvexMeasureNs1988.smul c (F α)) (G α) (e α)) :
    MatrixLinearExpansionNs (ConvexMeasureNs1988.smul c (ConvexMeasureNs1988.coreArithmeticDef_34 F)) (ConvexMeasureNs1988.coreArithmeticDef_34 G) (Real.sqrt (∑ α, e α ^ 2)) := by
  intro X hX
  have h2 := MatrixLinearExpansionNs.coreArithmeticDef_34 h X hX
  change dist (ConvexMeasureNs1988.IsConvexMeasureEqPred134 (fun α => ConvexMeasureNs1988.smul c (F α)) X) (ConvexMeasureNs1988.IsConvexMeasureEqPred134 G X) ≤ _ at h2
  change dist (c • ConvexMeasureNs1988.IsConvexMeasureEqPred134 F X) (ConvexMeasureNs1988.IsConvexMeasureEqPred134 G X) ≤ _
  unfold ConvexMeasureNs1988.IsConvexMeasureEqPred134 at h2 ⊢
  rw [ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureBoxNs4.convex_measure_eq_lem_336]
  exact h2

theorem sqrt_card_sum_eq_lem_2 {σ : Type} [Fintype σ] {e : ℝ} (he : 0 ≤ e) :
    Real.sqrt (∑ _α : σ, e ^ 2) = e * Real.sqrt (Fintype.card σ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he,
    mul_comm]

theorem combinatorics_graph_eq_lem_412 {w : CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] (y : ConvexMeasureNs1988 w Γ) (X : towerBound → Γ) :
    (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 0) y).Y X = y.Y X := by
  simp [PolynomialRingsNs52.add, ConvexMeasureNs1988.convexMeasureDef_800, ConvexMeasureNs1988.coreArithmeticDef_2316]

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2038.CombinatoricsGraphNs756

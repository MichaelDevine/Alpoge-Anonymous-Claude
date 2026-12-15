module
public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.ConvexMeasureNs236

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs130

theorem sum_le_lem_1180 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

theorem convex_measure_prop_lem_508 {w : CombinatoricsGraphNs232} {N : ℕ} {Γ : Type} [Fintype Γ] {F : Fin N → ConvexMeasureNs1988 w Γ} {S Λ e : ℝ}
    (h : ∀ l, TensorLiouvilleNs16 (F l) S Λ e) : TensorLiouvilleNs16 (ConvexMeasureNs1988.coreArithmeticDef_34 F) S (N * Λ) (N * e) := by
  intro X X' hX hX' τ h_le_hyp_8702 hτ1 hpr
  have h_poly_hyp_12 : ∀ l, MatrixLinearNs1134 fun o => X o l := fun l =>
    ((convex_measure_iff_lem_316 (E := fun l o => X o l)).mp hX).1 l
  have h_step_hyp_51428 : ∀ l, MatrixLinearNs1134 fun o => X' o l := fun l =>
    ((convex_measure_iff_lem_316 (E := fun l o => X' o l)).mp hX').1 l
  have h_step_hyp_30820 : ∀ l, card_abs_prod_le_lem (fun o => X o l ≠ X' o l) ≤ τ := fun l =>
    le_trans (measureReal_mono fun o (ho : X o l ≠ X' o l) (hc : X o = X' o) => ho (congrFun hc l)) hpr
  have hl : ∀ l, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l) ≤ e + Λ * artinGaloisDef_72 τ S :=
    fun l => h l _ _ (h_poly_hyp_12 l) (h_step_hyp_51428 l) τ h_le_hyp_8702 hτ1 (h_step_hyp_30820 l)
  show dist (ConvexMeasureNs1988.IsConvexMeasureEqPred134 F X) (ConvexMeasureNs1988.IsConvexMeasureEqPred134 F X') ≤ N * e + N * Λ * artinGaloisDef_72 τ S
  unfold ConvexMeasureNs1988.IsConvexMeasureEqPred134
  refine (sum_le_lem_1180 _ _ _).trans ?_
  calc ∑ l ∈ Finset.univ, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l)
      ≤ ∑ _l : Fin N, (e + Λ * artinGaloisDef_72 τ S) := Finset.sum_le_sum fun l _ => hl l
    _ = N * e + N * Λ * artinGaloisDef_72 τ S := by simp; ring

theorem sqrt_card_eq_of_log_lem {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : ℕ} [NeZero Q]
    (hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc Q (a α)) {S : ℝ}
    (hS : Fintype.card σ * Real.log Q ≤ S) :
    TensorLiouvilleNs16 (coreArithmeticDef_846 r (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)) S (8 * ((r : ℝ) + 1) * r)
      (((r : ℝ) + 1) * r * (ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card σ))) := by
  set E : ℝ := ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card σ) with hE
  have h_step_hyp_4904 : 0 ≤ E := mul_nonneg (Real.rpow_nonneg (by linarith [sc.artin_galois_le_lem_1846]) _) (Real.sqrt_nonneg _)
  have hS' : ∑ _α : σ, Real.log Q ≤ S := by
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hS
  have hy : TensorLiouvilleNs16 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) S 8 E :=
    ConvexMeasureNs1482.card_eq_of_log_lem_6 (Q := fun _ => Q) hT hσ (fun _ => hQ) J hS'
  have artin_galois_le_lem_3434 : ∀ l : Fin (r + 1),
      TensorLiouvilleNs16 (ConvexMeasureNs1988.smul ((r - (l : ℕ) : ℕ) : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)) S (8 * r) (r * E) := by
    intro l
    have hc : (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) ≤ r := by
      rw [NNReal.coe_natCast]; exact_mod_cast Nat.sub_le r l
    have hc0 : (0 : ℝ) ≤ (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    refine convex_measure_prop_lem_278 (convex_measure_prop_lem_350 _ hy) ?_ ?_
    · nlinarith
    · exact mul_le_mul_of_nonneg_right hc h_step_hyp_4904
  have hpi := convex_measure_prop_lem_508 artin_galois_le_lem_3434
  have matrix_linear_eq_lem_10524 := convex_measure_prop_lem_1650 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (IsZmodPropPred2 σ r Q)) hpi
  refine convex_measure_prop_lem_278 matrix_linear_eq_lem_10524 (le_of_eq ?_) (le_of_eq ?_) <;> push_cast <;> ring

end ArtinDedekindLSeries.CoreArithmeticNs130.ConvexMeasureNs236

module

public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
import Proofs.ConvexMeasure.ConvexMeasureNs508ZmodEq38

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs52

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem core_arithmetic_prop_lem_1292 {Γ : Type} [Fintype Γ] {y : ConvexMeasureNs1988 w Γ} {S S' Λ e : ℝ} (h : TensorLiouvilleNs16 y S Λ e) (hΛ : 0 ≤ Λ)
    (hS : S ≤ S') : TensorLiouvilleNs16 y S' Λ e := by
  intro X X' hX hX' τ h0 h1 hpr
  refine (h X X' hX hX' τ h0 h1 hpr).trans ?_
  unfold artinGaloisDef_72
  gcongr

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem core_arithmetic_prop_of_log_sum_lem {θ : ℝ≥0} (hθ : θ ≤ 1) {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} {S Λ e : ℝ} (h : TensorLiouvilleNs16 y S Λ e)
    (hq : ∑ α, Real.log (q α) ≤ S) (hq' : ∑ α, Real.log (q' α) ≤ S) :
    TensorLiouvilleNs16 (IsZmodZmodPropPred38 θ q' y) S (Λ + 20) e := by
  have coeff_ne_zero_of_val_lem : ∀ (r : σ → ℕ) [∀ α, NeZero (r α)], ∀ α ∈ Finset.univ, ((r α : ℕ) : ℝ) ≠ 0 :=
    fun r _ α _ => Nat.cast_ne_zero.2 (NeZero.ne (r α))
  have hc : Real.log (Fintype.card (∀ α, ZMod (q α))) ≤ S := by
    rw [ConvexMeasureNs508.card_prod_zmod_eq_lem, Real.log_prod (coeff_ne_zero_of_val_lem q)]
    exact hq
  have hc' : Real.log (Fintype.card (∀ α, ZMod (q' α))) ≤ S := by
    rw [ConvexMeasureNs508.card_prod_zmod_eq_lem, Real.log_prod (coeff_ne_zero_of_val_lem q')]
    exact hq'
  have hpre : IsZmodZmodPropPred26 θ q' y = convex_measure_prop_lem_130 θ Prod.snd
      (tensorLiouvilleDef_10 (fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => IsZmodZmodEqPred20 a.1 a.2)
        (ConvexMeasureNs508.zmod_eq_lem_38 q') y) := rfl
  have h1 : TensorLiouvilleNs16 (IsZmodZmodPropPred26 θ q' y) S (Λ + 2 * θ) e := by
    rw [hpre]
    exact convex_measure_prop_of_log_card_lem_44 θ Prod.snd hc' (convex_measure_prop_lem_1650 _ h)
  have h2 : TensorLiouvilleNs16 (ideal_exists_lem 2 Prod.fst Prod.snd (IsZmodZmodPropPred26 θ q' y)) S
      (Λ + 2 * θ + 2 * (2 : ℝ≥0) + 2 * (2 : ℝ≥0)) e :=
    convex_measure_eq_lem_5460 2 (convex_measure_prop_of_log_card_lem_44 2 Prod.snd hc' (convex_measure_prop_of_log_card_lem_44 2 Prod.fst hc h1))
  refine convex_measure_prop_lem_278 (convex_measure_eq_lem_7058 h2) ?_ le_rfl
  have h_le_hyp_10488 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  push_cast
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs52

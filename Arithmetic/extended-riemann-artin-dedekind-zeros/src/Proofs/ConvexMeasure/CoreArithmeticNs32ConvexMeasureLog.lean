module

public import Proofs.ConvexMeasure.CoreArithmeticNs32EntryLift
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1952ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1952ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1952ConvexMeasure1130
public import Proofs.ConvexMeasure.ConvexMeasureNs1952ZmodEq856

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q q Q' q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] [∀ α, NeZero (Q' α)] [∀ α, NeZero (q' α)]

theorem convex_measure_prop_of_log_card_lem_24 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (v : Node2) (core_arithmetic_eq_lem_15176 : ∀ u : ℤ, v = some u → |u| ≤ 2) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (ξ : ConvexMeasureNs1988 w (∀ α, ZMod (Q α))) (Y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) {δ S Λ e : ℝ}
    (h : Le IsZmodZmodEqPred20 ξ Y δ) (hξ : TensorLiouvilleNs16 ξ S Λ e) (hS : Real.log (∏ α, (Q α : ℝ)) ≤ S)
    (hQ' : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α)
    (hq : ∀ α β, 3 ^ r * (r + 1) * (q' β : ℝ) * sc.T ^ 4 ≤ q α)
    (diff_on_diff_exists_lem_8 : Real.log (∏ α, (Q' α : ℝ)) + Real.log (∏ α, (Q α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le IsZmodZmodEqPred20 (wittSubspaceDef_20 Q' v ρ₀ ξ) (wittSubspaceDef_20 q' v ρ₀ Y)
      (δ + e + Λ * artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) S + ConvexMeasureNs1482.tendstoDef sc 5) := by
  classical
  have hbij : ∀ {a b : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (a α)] (d : ∀ α, ZMod (b α)),
      Function.Bijective fun x : (∀ α, ZMod (a α)) => IsZmodZmodEqPred20 x d := by
    intro a b _ d
    refine ⟨fun x y hxy => ?_, fun z => ⟨fun α => z α - ((d α).val : ZMod (a α)), ?_⟩⟩
    · funext α
      have h1 := congrFun hxy α
      simpa [IsZmodZmodEqPred20] using h1
    · funext α
      simp [IsZmodZmodEqPred20]
  have h_step_hyp_40870 : ∀ d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)),
      Function.Bijective fun p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => (IsZmodZmodEqPred20 p.1 d.1, IsZmodZmodEqPred20 p.2 d.2) :=
    fun d => (hbij d.1).prodMap (hbij d.2)
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
    exact h1.trans mvpoly_poly_supp_mem_lem_114.1
  have hτ1 : sc.T ^ (-3 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num)
  have hA := ConvexMeasureNs1952.convex_measure_prop_of_bij_lem h hξ (τ := sc.T ^ (-3 : ℝ)) (by positivity) hτ1
    (fun p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => IsZmodZmodEqPred2 p.2 (polynomial_rings_eq_lem_6924 v (lift p.1)))
    (ConvexMeasureNs1952.zmod_eq_lem_856 v)
    (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => IsZmodZmodEqPred2 p.2 (polynomial_rings_eq_lem_6924 v (lift p.1)))
    (ConvexMeasureNs1952.zmod_eq_lem_856 v) h_step_hyp_40870
    (fun P R hPR => ConvexMeasureNs1952.convex_measure_eq_of_zmod_lem_350 v P R hPR)
    (fun P R hPR => ConvexMeasureNs1952.convex_measure_eq_of_card_abs_lem mvpoly_poly_supp_mem_lem_114 v core_arithmetic_eq_lem_15176 hQ' hq hnm P R hPR)
  have hB := ConvexMeasureNs1952.zmod_eq_lem_954 (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q') v ρ₀
  have hAB := core_arithmetic_le_lem_86 hA hB
  have hE : Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)))
        (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) => (IsZmodZmodEqPred20 p.1 d.1, IsZmodZmodEqPred20 p.2 d.2))
      (IsZmodZmodPropPred44 (q' := Q') v ρ₀ ξ) (IsZmodZmodPropPred44 (q' := q') v ρ₀ Y)
      (δ + e + Λ * artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) S + 0) := by
    refine ⟨hAB.1, fun A X h_log_hyp_334 => ?_⟩
    have h2 := hAB.2 A X h_log_hyp_334
    simpa only [add, ConvexMeasureNs1988.convexMeasureDef_800, tensorLiouvilleDef_10, ConvexMeasureNs1988.tensorLiouvilleDef_10, mvpoly_poly_eq_lem_20, IsZmodZmodPropPred44, zmodDef_268, CoreArithmeticNs3666.convex_measure_eq_lem_2438] using h2
  have hP := convex_measure_prop_of_bij_lem_14 (hbij (a := Q') (b := q')) (fun _ _ => rfl) hE
  have h_sum_hyp_8 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by unfold ConvexMeasureNs1482.tendstoDef; positivity
  exact polynomial_rings_prop_lem_1776 hP (by linarith)

end ArtinDedekindLSeries.CoreArithmeticNs32

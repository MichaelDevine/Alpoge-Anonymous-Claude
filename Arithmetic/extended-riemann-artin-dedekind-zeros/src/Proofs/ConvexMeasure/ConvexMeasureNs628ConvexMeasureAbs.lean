module
public import Proofs.ConvexMeasure.ConvexMeasureNs756ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs756LogLe1360
public import Proofs.ConvexMeasure.ConvexMeasureNs756ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs756SumEqZero
public import Proofs.ConvexMeasure.ConvexMeasureNs756LogLe1042
public import Proofs.ConvexMeasure.ConvexMeasureNs756CardLe78
public import Proofs.ConvexMeasure.ConvexMeasureNs756ConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs628

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720.ConvexMeasureNs756

theorem convex_measure_prop_of_abs_lem_20 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {Pl h_step_hyp_49496 σ : Type} [Fintype Pl]
    [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {N Q : σ → ℕ} [∀ α, NeZero (N α)]
    [∀ α, NeZero (Q α)] (u : ℤ) {CoreArithmeticNs2996 T : ℝ} (matrix_eq_zero_lem_168 : 2 ≤ CoreArithmeticNs2996) (hT : 100 ≤ T) (val_fld_2332 : IsConvexMeasureLePred28 e N (|u| * CoreArithmeticNs2996) 1)
    (hQ : ∀ α, (N α : ℝ) * T ^ 8 ≤ Q α) (B' : towerBound → Box Q) (Z : towerBound → Box N) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z)) :
    dist (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e u Z) (IsZmodEqPred40 e u B')))
      (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e u fun o => IsZmodZmodEqPred20 (B' o) (Z o)) (IsZmodEqPred40 e u Z))) ≤
        √(Fintype.card σ) * (4 * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + 4 / T) := by
  classical
  have hu : ∀ π, |u| * (N (e.lo π) : ℤ) ≤ N (e.up π) := by
    intro π
    have h1 := val_fld_2332 π
    have val_fld_4070 : (0 : ℝ) ≤ N (e.lo π) := Nat.cast_nonneg _
    have ha : (0 : ℝ) ≤ |(u : ℝ)| := abs_nonneg _
    have hk : |(u : ℝ)| * N (e.lo π) * 1 ≤ |(u : ℝ)| * N (e.lo π) * CoreArithmeticNs2996 :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg ha val_fld_4070)
    have h2 : |(u : ℝ)| * (N (e.lo π) : ℝ) ≤ N (e.up π) := by
      push_cast at h1
      linarith
    have h3 : ((|u| * (N (e.lo π) : ℤ) : ℤ) : ℝ) ≤ ((N (e.up π) : ℤ) : ℝ) := by
      push_cast; exact h2
    exact_mod_cast h3
  have h_ne_zero_hyp_118 : ∀ α, N α ≤ Q α := by
    intro α
    have h1 := hQ α
    have h_eq_hyp_7790 : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ (by linarith)
    have val_fld_4070 : (0 : ℝ) ≤ N α := Nat.cast_nonneg _
    have h2 : (N α : ℝ) * 1 ≤ N α * T ^ 8 := mul_le_mul_of_nonneg_left h_eq_hyp_7790 val_fld_4070
    have : (N α : ℝ) ≤ Q α := by linarith
    exact_mod_cast this
  have hloc : ∀ {Γ : Type} (f : Box Q × Box N → Γ), Loc (fun o => f (B' o, Z o)) := by
    intro Γ f
    obtain ⟨I, hI⟩ := h.1
    exact ⟨I, fun x y hxy => congrArg f (hI hxy)⟩
  have key : ∀ (b : Box Q) (z : Box N) (π : Pl), e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 b z) (e.up π) =
      e.wittSubspaceDef_454 u b (e.up π) +
        (((if IsConvexMeasureLePred126 e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) -
        (((if IsConvexMeasureLePred116 e b z π then u * (Q (e.lo π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) +
        (((e.wittSubspaceDef_454 u z (e.up π)).val : ℕ) : ZMod (Q (e.up π))) := by
    intro b z π
    have h1 : e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 b z) (e.up π) = zmodDef_80 e u b z (e.up π) +
        (((e.wittSubspaceDef_454 u z (e.up π)).val : ℕ) : ZMod (Q (e.up π))) := by
      simp only [zmodDef_80, sub_add_cancel]
    rw [h1, zmod_eq_of_abs_lem e u b z π (hu π) (h_ne_zero_hyp_118 _), e.zmod_eq_lem_522 u b π]
  have artin_galois_eq_lem_4406 : ∀ (b : Box Q) (z : Box N) (π : Pl), e.wittSubspaceDef_454 u b (e.up π) =
      e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 b z) (e.up π) -
        (((if IsConvexMeasureLePred126 e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) +
        (((if IsConvexMeasureLePred116 e b z π then u * (Q (e.lo π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) -
        (((e.wittSubspaceDef_454 u z (e.up π)).val : ℕ) : ZMod (Q (e.up π))) := by
    intro b z π
    rw [key b z π]
    ring
  have h_step_hyp_3300 : Loc (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e u Z) (IsZmodEqPred40 e u B')) :=
    hloc fun p => ((fun π => e.wittSubspaceDef_454 u p.2 (e.up π)), fun π => e.wittSubspaceDef_454 u p.1 (e.up π))
  have h_step_hyp_49082 : Loc (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e u fun o => IsZmodZmodEqPred20 (B' o) (Z o)) (IsZmodEqPred40 e u Z)) :=
    hloc fun p => ((fun π => e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 p.1 p.2) (e.up π)), fun π => e.wittSubspaceDef_454 u p.2 (e.up π))
  have h_step_hyp_49566 : Loc (fun o (π : Pl) => (IsConvexMeasureLePred126 e u (Z o) π, IsConvexMeasureLePred116 e (B' o) (Z o) π)) :=
    hloc fun p π => (IsConvexMeasureLePred126 e u p.2 π, IsConvexMeasureLePred116 e p.1 p.2 π)
  have h1 : H (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e u Z) (IsZmodEqPred40 e u B')) (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e u fun o => IsZmodZmodEqPred20 (B' o) (Z o))
      (IsZmodEqPred40 e u Z))) - H (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e u Z) (IsZmodEqPred40 e u B')) ≤
      H (fun o (π : Pl) => (IsConvexMeasureLePred126 e u (Z o) π, IsConvexMeasureLePred116 e (B' o) (Z o) π)) := by
    have hm := log_card_sum_le_lem_82 (hloc fun p => (((fun π => e.wittSubspaceDef_454 u p.2 (e.up π)), fun π => e.wittSubspaceDef_454 u p.1 (e.up π)),
        fun π => (IsConvexMeasureLePred126 e u p.2 π, IsConvexMeasureLePred116 e p.1 p.2 π)))
      (Z' := mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e u Z) (IsZmodEqPred40 e u B')) (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e u fun o => IsZmodZmodEqPred20 (B' o) (Z o))
        (IsZmodEqPred40 e u Z))) (by
        intro x y hxy
        simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at hxy ⊢
        obtain ⟨⟨hs, ht⟩, hl⟩ := hxy
        refine ⟨⟨hs, ht⟩, ?_, hs⟩
        funext π
        have hw : IsConvexMeasureLePred126 e u (Z x) π = IsConvexMeasureLePred126 e u (Z y) π := congrArg Prod.fst (congrFun hl π)
        have hc : IsConvexMeasureLePred116 e (B' x) (Z x) π = IsConvexMeasureLePred116 e (B' y) (Z y) π := congrArg Prod.snd (congrFun hl π)
        have hs' : e.wittSubspaceDef_454 u (Z x) (e.up π) = e.wittSubspaceDef_454 u (Z y) (e.up π) := congrFun hs π
        have ht' : e.wittSubspaceDef_454 u (B' x) (e.up π) = e.wittSubspaceDef_454 u (B' y) (e.up π) := congrFun ht π
        simp only [IsZmodEqPred40]
        rw [key, key, hw, hc, hs', ht'])
    have hp := convex_measure_le_lem_106 h_step_hyp_3300 h_step_hyp_49566
    have hm' : H (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e u Z) (IsZmodEqPred40 e u B')) (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e u fun o => IsZmodZmodEqPred20 (B' o) (Z o)) (IsZmodEqPred40 e u Z))) ≤
        H (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e u Z) (IsZmodEqPred40 e u B')) (fun o (π : Pl) => (IsConvexMeasureLePred126 e u (Z o) π, IsConvexMeasureLePred116 e (B' o) (Z o) π))) := hm
    linarith
  have h2 : H (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e u Z) (IsZmodEqPred40 e u B')) (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e u fun o => IsZmodZmodEqPred20 (B' o) (Z o))
      (IsZmodEqPred40 e u Z))) - H (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e u fun o => IsZmodZmodEqPred20 (B' o) (Z o)) (IsZmodEqPred40 e u Z)) ≤
      H (fun o (π : Pl) => (IsConvexMeasureLePred126 e u (Z o) π, IsConvexMeasureLePred116 e (B' o) (Z o) π)) := by
    have hm := log_card_sum_le_lem_82 (hloc fun p => (((fun π => e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 p.1 p.2) (e.up π)),
        fun π => e.wittSubspaceDef_454 u p.2 (e.up π)), fun π => (IsConvexMeasureLePred126 e u p.2 π, IsConvexMeasureLePred116 e p.1 p.2 π)))
      (Z' := mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e u Z) (IsZmodEqPred40 e u B')) (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e u fun o => IsZmodZmodEqPred20 (B' o) (Z o))
        (IsZmodEqPred40 e u Z))) (by
        intro x y hxy
        simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at hxy ⊢
        obtain ⟨⟨ha, hs⟩, hl⟩ := hxy
        refine ⟨⟨hs, ?_⟩, ha, hs⟩
        funext π
        have hw : IsConvexMeasureLePred126 e u (Z x) π = IsConvexMeasureLePred126 e u (Z y) π := congrArg Prod.fst (congrFun hl π)
        have hc : IsConvexMeasureLePred116 e (B' x) (Z x) π = IsConvexMeasureLePred116 e (B' y) (Z y) π := congrArg Prod.snd (congrFun hl π)
        have hs' : e.wittSubspaceDef_454 u (Z x) (e.up π) = e.wittSubspaceDef_454 u (Z y) (e.up π) := congrFun hs π
        have ha' : e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 (B' x) (Z x)) (e.up π) = e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 (B' y) (Z y)) (e.up π) :=
          congrFun ha π
        simp only [IsZmodEqPred40]
        rw [artin_galois_eq_lem_4406 (B' x) (Z x), artin_galois_eq_lem_4406 (B' y) (Z y), hw, hc, hs', ha'])
    have hp := convex_measure_le_lem_106 h_step_hyp_49082 h_step_hyp_49566
    have hm' : H (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e u Z) (IsZmodEqPred40 e u B')) (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e u fun o => IsZmodZmodEqPred20 (B' o) (Z o)) (IsZmodEqPred40 e u Z))) ≤
        H (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e u fun o => IsZmodZmodEqPred20 (B' o) (Z o)) (IsZmodEqPred40 e u Z)) (fun o (π : Pl) => (IsConvexMeasureLePred126 e u (Z o) π, IsConvexMeasureLePred116 e (B' o) (Z o) π))) := hm
    linarith
  have h_lt_hyp_1466 : (0 : ℝ) < CoreArithmeticNs2996 := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have h_le_hyp_14680 : 1 / CoreArithmeticNs2996 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) matrix_eq_zero_lem_168
  have hpT : (T ^ 8)⁻¹ ≤ 1 / 2 := by
    have h_dvd_hyp_98 : (2 : ℝ) ≤ T ^ 8 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ T) (by norm_num))
    rw [one_div]
    exact inv_anti₀ (by norm_num) h_dvd_hyp_98
  have h_step_hyp_52800 : ∀ π : Pl, H (fun o => (IsConvexMeasureLePred126 e u (Z o) π, IsConvexMeasureLePred116 e (B' o) (Z o) π)) ≤
      (1 / CoreArithmeticNs2996) * Real.log (1 / (1 / CoreArithmeticNs2996)) + 2 * (1 / CoreArithmeticNs2996) +
        ((T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹) := by
    intro π
    have hw := log_le_lem_1360 (hloc fun p => IsConvexMeasureLePred126 e u p.2 π) (convex_measure_le_of_abs_lem_30 e u h.snd h_lt_hyp_1466 val_fld_2332 π) h_le_hyp_14680
    have hc := log_le_lem_1360 (hloc fun p => IsConvexMeasureLePred116 e p.1 p.2 π) (convex_measure_le_lem_4360 e h val_fld_2864 hQ π) hpT
    have hp := convex_measure_le_lem_106 (hloc fun p => IsConvexMeasureLePred126 e u p.2 π) (hloc fun p => IsConvexMeasureLePred116 e p.1 p.2 π)
    simp only [mvpoly_poly_eq_lem_28] at hp
    linarith
  have hΛ := sum_le_lem_1422 (fun (π : Pl) o => (IsConvexMeasureLePred126 e u (Z o) π, IsConvexMeasureLePred116 e (B' o) (Z o) π))
    (fun π => hloc fun p => (IsConvexMeasureLePred126 e u p.2 π, IsConvexMeasureLePred116 e p.1 p.2 π))
  have hsum := Finset.sum_le_sum fun (π : Pl) (_ : π ∈ Finset.univ) => h_step_hyp_52800 π
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have h_eq_hyp_5400 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective (fun π => e.up π) fun a b hab => by
      simpa [CombinatoricsGraphPairNs.up] using hab
  have hnum := log_le_lem_1042 matrix_eq_zero_lem_168 hT (Nat.cast_nonneg _) h_eq_hyp_5400 (hΛ.trans hsum)
  have hd := convex_measure_le_lem_2762 (W := W) h_step_hyp_3300 h_step_hyp_49082
  have hs1 := Real.sqrt_le_sqrt h1
  have det_eq_lem_132 := Real.sqrt_le_sqrt h2
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs628

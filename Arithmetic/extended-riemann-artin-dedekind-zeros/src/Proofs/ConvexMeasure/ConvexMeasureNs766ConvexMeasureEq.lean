module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.ConvexMeasureNs756ConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs756ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs756CardLe78
public import Proofs.ConvexMeasure.ConvexMeasureNs756ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs756SumEqZero
public import Proofs.ConvexMeasure.ConvexMeasureNs756LogLe1360
public import Proofs.ConvexMeasure.ConvexMeasureNs756LogLe1042

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720.ConvexMeasureNs766

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720.ConvexMeasureNs756

theorem convex_measure_eq_of_abs_lem_10 (w : AnalyticZeroFree.CombinatoricsGraphNs232) {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ]
    [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {N Q : σ → ℕ} [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (u : ℤ)
    {CoreArithmeticNs2996 T : ℝ} (matrix_eq_zero_lem_168 : 2 ≤ CoreArithmeticNs2996) (hT : 100 ≤ T) (val_fld_2332 : IsConvexMeasureLePred28 e N (|u| * CoreArithmeticNs2996) 1)
    (hQ : ∀ α, (N α : ℝ) * T ^ 8 ≤ Q α) (B' : towerBound → Box Q) (Z : towerBound → Box N) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z)) :
    ∃ B : towerBound → Box Q, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B fun o => e.wittSubspaceDef_454 u (Z o)) ∧
      (∀ o, e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 (B' o) (Z o)) = IsZmodZmodEqPred20 (B o) (e.wittSubspaceDef_454 u (Z o))) ∧
      dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤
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
      nlinarith
    have h3 : ((|u| * (N (e.lo π) : ℤ) : ℤ) : ℝ) ≤ ((N (e.up π) : ℤ) : ℝ) := by
      push_cast; exact h2
    exact_mod_cast h3
  have h_ne_zero_hyp_118 : ∀ α, N α ≤ Q α := by
    intro α
    have h1 := hQ α
    have h_eq_hyp_7790 : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ (by linarith)
    have val_fld_4070 : (0 : ℝ) ≤ N α := Nat.cast_nonneg _
    have : (N α : ℝ) ≤ Q α := by nlinarith
    exact_mod_cast this
  have hloc : ∀ {Γ : Type} (f : Box Q × Box N → Γ), Loc (fun o => f (B' o, Z o)) := by
    intro Γ f
    obtain ⟨I, hI⟩ := h.1
    exact ⟨I, fun x y hxy => congrArg f (hI hxy)⟩
  have h_eq_hyp_2426 : ∀ π, ¬ e.IsSchemesCurvesEqPred360 (e.lo π) := by
    rintro π ⟨π', h'⟩
    simp [CombinatoricsGraphPairNs.up, CombinatoricsGraphPairNs.lo] at h'
  have hinv : ∀ (b b' : Box Q) (z z' : Box N), zmodDef_80 e u b z = zmodDef_80 e u b' z' →
      (∀ π, IsConvexMeasureLePred126 e u z π = IsConvexMeasureLePred126 e u z' π) → (∀ π, IsConvexMeasureLePred116 e b z π = IsConvexMeasureLePred116 e b' z' π) → b = b' := by
    intro b b' z z' hm hw hc
    have hlo : ∀ π, b (e.lo π) = b' (e.lo π) := by
      intro π
      have := congrFun hm (e.lo π)
      rwa [convex_measure_eq_lem_2066 e u b z _ (h_eq_hyp_2426 π), convex_measure_eq_lem_2066 e u b' z' _ (h_eq_hyp_2426 π)] at this
    funext α
    by_cases hα : e.IsSchemesCurvesEqPred360 α
    · obtain ⟨π, rfl⟩ := hα
      have := congrFun hm (e.up π)
      rw [zmod_eq_of_abs_lem e u b z π (hu π) (h_ne_zero_hyp_118 _), zmod_eq_of_abs_lem e u b' z' π (hu π) (h_ne_zero_hyp_118 _), hw π, hc π, hlo π] at this
      linear_combination this
    · have := congrFun hm α
      rwa [convex_measure_eq_lem_2066 e u b z _ hα, convex_measure_eq_lem_2066 e u b' z' _ hα] at this
  have h_mem_hyp_1448 : ∀ (b : Box Q) (z z' : Box N), (∀ π, IsConvexMeasureLePred126 e u z π = IsConvexMeasureLePred126 e u z' π) →
      (∀ π, IsConvexMeasureLePred116 e b z π = IsConvexMeasureLePred116 e b z' π) → zmodDef_80 e u b z = zmodDef_80 e u b z' := by
    intro b z z' hw hc
    funext α
    by_cases hα : e.IsSchemesCurvesEqPred360 α
    · obtain ⟨π, rfl⟩ := hα
      rw [zmod_eq_of_abs_lem e u b z π (hu π) (h_ne_zero_hyp_118 _), zmod_eq_of_abs_lem e u b z' π (hu π) (h_ne_zero_hyp_118 _), hw π, hc π]
    · rw [convex_measure_eq_lem_2066 e u b z _ hα, convex_measure_eq_lem_2066 e u b z' _ hα]
  let f : Box N → Box Q ≃ Box Q := fun z =>
    ((Equiv.addRight (fun α => (((z α).val : ℕ) : ZMod (Q α)))).trans (e.wittSubspaceDef_454 u)).trans
      (Equiv.subRight (fun α => (((e.wittSubspaceDef_454 u z α).val : ℕ) : ZMod (Q α))))
  have hf : ∀ b z, f z b = zmodDef_80 e u b z := fun b z => rfl
  let Φ : Box Q × Box N ≃ Box Q × Box N :=
    (Equiv.prodComm _ _).trans ((Equiv.prodShear (e.wittSubspaceDef_454 u) f).trans (Equiv.prodComm _ _))
  refine ⟨fun o => zmodDef_80 e u (B' o) (Z o), ?_, ?_, ?_⟩
  · have := h.comp (convex_measure_eq_lem_4216 Φ)
    convert this using 1
    funext o
    simp [Φ, hf]
  · intro o
    funext α
    simp only [IsZmodZmodEqPred20, zmodDef_80, sub_add_cancel]
  have h_step_hyp_13742 : Loc B' := hloc Prod.fst
  have h_mvpoly_poly_hyp_46 : Loc (fun o => zmodDef_80 e u (B' o) (Z o)) := hloc fun p => zmodDef_80 e u p.1 p.2
  have h_step_hyp_49566 : Loc (fun o (π : Pl) => (IsConvexMeasureLePred126 e u (Z o) π, IsConvexMeasureLePred116 e (B' o) (Z o) π)) :=
    hloc fun p π => (IsConvexMeasureLePred126 e u p.2 π, IsConvexMeasureLePred116 e p.1 p.2 π)
  have h1 : H (mvpoly_poly_eq_lem_28 B' fun o => zmodDef_80 e u (B' o) (Z o)) - H (fun o => zmodDef_80 e u (B' o) (Z o)) ≤
      H (fun o (π : Pl) => (IsConvexMeasureLePred126 e u (Z o) π, IsConvexMeasureLePred116 e (B' o) (Z o) π)) := by
    have hm := log_card_sum_le_lem_82 (hloc fun p => (zmodDef_80 e u p.1 p.2, fun π => (IsConvexMeasureLePred126 e u p.2 π, IsConvexMeasureLePred116 e p.1 p.2 π)))
      (Z' := mvpoly_poly_eq_lem_28 B' fun o => zmodDef_80 e u (B' o) (Z o)) (by
        intro x y hxy
        simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at hxy ⊢
        obtain ⟨hb, hl⟩ := hxy
        refine ⟨hinv _ _ _ _ hb (fun π => congrArg Prod.fst (congrFun hl π))
          (fun π => congrArg Prod.snd (congrFun hl π)), hb⟩)
    have hp := convex_measure_le_lem_106 h_mvpoly_poly_hyp_46 h_step_hyp_49566
    simp only [mvpoly_poly_eq_lem_28] at hm hp ⊢
    linarith
  have h2 : H (mvpoly_poly_eq_lem_28 B' fun o => zmodDef_80 e u (B' o) (Z o)) - H B' ≤
      H (fun o (π : Pl) => (IsConvexMeasureLePred126 e u (Z o) π, IsConvexMeasureLePred116 e (B' o) (Z o) π)) := by
    have hm := log_card_sum_le_lem_82 (hloc fun p => (p.1, fun π => (IsConvexMeasureLePred126 e u p.2 π, IsConvexMeasureLePred116 e p.1 p.2 π)))
      (Z' := mvpoly_poly_eq_lem_28 B' fun o => zmodDef_80 e u (B' o) (Z o)) (by
        intro x y hxy
        simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at hxy ⊢
        obtain ⟨hb, hl⟩ := hxy
        refine ⟨hb, ?_⟩
        have hw : ∀ π, IsConvexMeasureLePred126 e u (Z x) π = IsConvexMeasureLePred126 e u (Z y) π := fun π => congrArg Prod.fst (congrFun hl π)
        have hc : ∀ π, IsConvexMeasureLePred116 e (B' y) (Z x) π = IsConvexMeasureLePred116 e (B' y) (Z y) π := fun π => by
          have := congrArg Prod.snd (congrFun hl π)
          simp only at this
          rw [hb] at this
          exact this
        rw [hb]
        exact h_mem_hyp_1448 _ _ _ hw hc)
    have hp := convex_measure_le_lem_106 h_step_hyp_13742 h_step_hyp_49566
    simp only [mvpoly_poly_eq_lem_28] at hm hp ⊢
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
  have hd := convex_measure_le_lem_2762 (W := w.A.toConvexMeasureNs210) h_step_hyp_13742 h_mvpoly_poly_hyp_46
  have hs1 := Real.sqrt_le_sqrt h1
  have det_eq_lem_132 := Real.sqrt_le_sqrt h2
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720.ConvexMeasureNs766

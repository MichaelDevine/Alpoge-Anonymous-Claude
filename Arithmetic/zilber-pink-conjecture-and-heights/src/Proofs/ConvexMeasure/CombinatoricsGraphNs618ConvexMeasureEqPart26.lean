module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeLePart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphLePart2
public import Proofs.CoreArithmetic.AnalyticZeroFreeSqrtLe106
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogSqrtLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone AnalyticZeroFree.ConvexMeasureNs2138 AnalyticZeroFree.ConvexMeasureNs444

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}

theorem convex_measure_eq_lem_4048 (Y N' : ℕ) (i : Fin 2) : IsConvexMeasureEqPred184 (coreArithmeticDef_1686 Y N' i) (IsPrimeLePred116 (coreArithmeticDef_112 Y N')) := by
  intro a b hab
  have h0 : a (val_iff_lem_8 Y 0) = b (val_iff_lem_8 Y 0) := congrFun hab ⟨val_iff_lem_8 Y 0, by simp [coreArithmeticDef_112]⟩
  have h1 : a (val_iff_lem_8 N' 1) = b (val_iff_lem_8 N' 1) := congrFun hab ⟨val_iff_lem_8 N' 1, by simp [coreArithmeticDef_112]⟩
  have h2 : a (val_iff_lem_8 N' 2) = b (val_iff_lem_8 N' 2) := congrFun hab ⟨val_iff_lem_8 N' 2, by simp [coreArithmeticDef_112]⟩
  fin_cases i <;> simp [coreArithmeticDef_1686, coreArithmeticDef_852, coreArithmeticDef_2252, core_arithmetic_iff_lem_206, MatrixLinearNs370.artinGaloisDef_50, h0, h1, h2]

theorem convex_measure_prop_of_log_sqrt_lem_4 (PolynomialRingsNs2078 : WittSubspaceNs1120 D) (hw : IsConvexMeasureIffPred8) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : MeasurableStruct6 t lam e S k i₀ n om) {Y N' : ℕ} {δ ζ : ℝ} (hY : 2 ≤ Y) (hN : 2 ≤ N') (prop_fld_1074 : Y ≤ p)
    (hQ : p ^ (n + 1) ≤ Y * N') (h_dvd_hyp_62 : p ^ n ≤ N') (hS : 1 ≤ S) (hn : (n : ℝ) ≤ S)
    (hnp : n * Real.log p ≤ S) (diff_on_diff_exists_lem_8 : Real.sqrt (2 * Real.log ((Y : ℝ) * N')) + 1 ≤ S) (ht : 1 ≤ t) (prop_fld_520 : 0 < CoreArithmeticNs2884.convexMeasureDef_14 Y S) (h_le_hyp_15170 : CoreArithmeticNs2884.convexMeasureDef_14 Y S ≤ Y)
    (card_le_fld_18 : (p : ℝ) - Y ≤ ζ * CoreArithmeticNs2884.convexMeasureDef_14 Y S) (hζ : ζ ≤ 1) (prop_fld_972 : 0 ≤ ζ)
    (prop_fld_782 : 4 * CoreArithmeticNs2884.convexMeasureDef_14 Y S + k ≤ p) (prop_fld_1940 : 3 ≤ k) (core_arithmetic_eq_lem_17526 : k * t ≤ p)
    (hτ : CoreArithmeticNs2884.IsPrimeSumPrimeLePred p n N' ≤ 1 / 8) (h_le_hyp_5570 : CoreArithmeticNs2884.logPrimeSumDef_10 S p n Y N' ≤ 1) (val_fld_4128 : CoreArithmeticNs2884.logSqrtDef_10 S p n N' ≤ δ ^ 2 / 4)
    (prop_fld_1328 : δ ^ 2 / 4 + 2 * CoreArithmeticNs2884.logSqrtDef_2 S p n Y N' + CoreArithmeticNs2884.sqrt_le_lem_166 S k ≤ δ ^ 2) (hδ1 : δ ^ 2 ≤ 1)
    (prop_fld_1244 : 0 < δ) :
    ∃ h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n), CombinatoricsGraphNs150 (CoreArithmeticNs2884.IsPrimeSumPrimeLePred p n N') ![h_step_hyp_41600, h_zmod_hyp_8] (coreArithmeticDef_1686 Y N') ∧
      ∀ᶠ I in atTop, ∀ [Fintype (Lift.convexMeasureDef_714 (IsPrimeLePred116 (coreArithmeticDef_112 Y N')) I)],
        Nonempty (ConvexMeasureNs2056 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e S k i₀ om (coreArithmeticDef_112 Y N') (Lift.convexMeasureDef_714 (IsPrimeLePred116 (coreArithmeticDef_112 Y N')) I)
          Y N' (CoreArithmeticNs2884.convexMeasureDef_14 Y S) (CoreArithmeticNs2884.sqrt_le_lem_166 S k) (1 / k) δ S (CoreArithmeticNs2884.logSqrtDef_2 S p n Y N') (δ ^ 2 / 4) ζ) := by
  have hp : p.Prime := Fact.out
  have hm : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
  obtain ⟨E₁, E₂, hU, hi, h₁, h₂⟩ := zmod_ne_lem_28 (m := p ^ n) hY hN hm h_dvd_hyp_62
  have e₀ : 2 * ((p ^ n : ℕ) : ℝ) / N' = CoreArithmeticNs2884.IsPrimeSumPrimeLePred p n N' := by simp [CoreArithmeticNs2884.IsPrimeSumPrimeLePred]
  rw [e₀] at h₁ h₂
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h_le_hyp_11690 : 0 ≤ CoreArithmeticNs2884.sqrt_le_lem_166 S k := by unfold CoreArithmeticNs2884.sqrt_le_lem_166; positivity
  have artin_galois_ne_lem_14 : CombinatoricsGraphNs150 (CoreArithmeticNs2884.IsPrimeSumPrimeLePred p n N') ![E₁, E₂] (coreArithmeticDef_1686 Y N') := by
    refine ⟨?_, ?_⟩
    · have e : (fun o (α : Fin 2) => (![E₁, E₂] : Fin 2 → towerBound → ZMod (p ^ n)) α o) = fun o => ![E₁ o, E₂ o] := by
        funext o α
        fin_cases α <;> rfl
      rw [e]
      exact ConvexMeasureNs448.convex_measure_eq_of_zmod_lem_492 hU
    · intro α
      fin_cases α
      · exact h₁
      · exact h₂
  refine ⟨E₁, E₂, artin_galois_ne_lem_14, ?_⟩
  have h_lin_indep_not_hyp : ∀ i, DependsOn (coreArithmeticDef_1686 Y N' i) ((coreArithmeticDef_112 Y N' : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := fun i =>
    CombinatoricsGraphNs104.convex_measure_prop_lem_664 (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 _) (convex_measure_eq_lem_4048 Y N' i)
  have h_lt_hyp_82 : (0 : ℝ) ≤ S + n + 2 := by positivity
  have h_eq_hyp_6262 := log_sqrt_prop_of_zmod_lem PolynomialRingsNs2078 h_lin_indep_not_hyp artin_galois_ne_lem_14 hτ h_lt_hyp_82
  have hHN : IsZmodZmodLePred8 PolynomialRingsNs2078 n (coreArithmeticDef_112 Y N') ![E₁, E₂] (δ ^ 2 / 4) (S + n + 2) := by
    intro a c ha hc ha' hc' v
    exact (h_eq_hyp_6262 a c ha hc ha' hc' v).mono val_fld_4128
  obtain ⟨h_le_hyp_8126, prop_fld_1452, -⟩ := log_sqrt_le_lem_22 W hY hN
  have h_le_hyp_9538 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (coreArithmeticDef_112 Y N'))) + 1 ≤ S := by linarith
  have prop_fld_480 : ∀ v : ℤ, norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (coreArithmeticDef_2752 Y N' v)) ≤ S := fun v => by
    have := prop_fld_1452 v
    linarith
  have h_le_hyp_12572 : 0 ≤ CoreArithmeticNs2884.logPrimeSumDef_10 S p n Y N' := by unfold CoreArithmeticNs2884.logPrimeSumDef_10 CoreArithmeticNs2884.IsPrimeSumPrimeLePred; positivity
  have edges : ∀ v : ℤ, |v| ≤ CoreArithmeticNs2884.convexMeasureDef_14 Y S → |v + p - Y| ≤ 2 * CoreArithmeticNs2884.convexMeasureDef_14 Y S →
      Nonempty (ConvexMeasureNs1686 W n v E₁ E₂ (coreArithmeticDef_112 Y N') (coreArithmeticDef_2752 Y N' v) (coreArithmeticDef_2752 Y N' (v + p))
        (CoreArithmeticNs2884.logSqrtDef_2 S p n Y N')) := by
    intro v core_arithmetic_eq_lem_15176 hv'
    obtain ⟨L⟩ := core_arithmetic_nonempty_of_prime_abs_lem (H' := CoreArithmeticNs2884.convexMeasureDef_14 Y S) hY hN prop_fld_1074 core_arithmetic_eq_lem_15176 hv' hQ hU hi h₁ h₂
    exact ConvexMeasureNs1756.convex_measure_nonempty_of_abs_zmod_lem hY hN prop_fld_1074 core_arithmetic_eq_lem_15176 hv' h_le_hyp_15170 hQ hU h_le_hyp_12572 h_le_hyp_5570 L W
  have h_card_le_hyp_48 : (IsZmodPrimeLePred p (CoreArithmeticNs2884.convexMeasureDef_14 Y S) k).card = k := by
    classical
    unfold IsZmodPrimeLePred
    rw [Finset.card_image_of_injective _ OnePoint.coe_injective]
    exact CombinatoricsGraphNs822.card_zmod_eq_lem_8 (by omega)
  have h_le_hyp_6670 : (0 : ℝ) < 1 / k := by positivity
  obtain ⟨T⟩ := card_nonempty_of_log_lem PolynomialRingsNs2078 hw h hU (N' := IsZmodPrimeLePred p (CoreArithmeticNs2884.convexMeasureDef_14 Y S) k) (by omega) h_le_hyp_6670 hS hn hnp
    le_rfl ht
  have eT : 10 * S ^ 2 * (((IsZmodPrimeLePred p (CoreArithmeticNs2884.convexMeasureDef_14 Y S) k).card : ℝ)⁻¹ + 1 / k) = CoreArithmeticNs2884.sqrt_le_lem_166 S k := by
    rw [h_card_le_hyp_48]
    simp [CoreArithmeticNs2884.sqrt_le_lem_166, one_div]
  rw [eT] at T
  have prop_fld_1140 : 1 / (k : ℝ) ≤ CoreArithmeticNs2884.sqrt_le_lem_166 S k := by
    have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS
    have hki : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.2 core_arithmetic_exists_lem_758.le
    simp only [CoreArithmeticNs2884.sqrt_le_lem_166, one_div]
    nlinarith
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ I in atTop, ∀ s : ZMod p,
      dist (Lift.IsAbsMemPred4 (Lift.convexMeasureDef_714 (IsPrimeLePred116 (coreArithmeticDef_112 Y N')) I)
        (absDef_484 (IsPrimeLePred116 (coreArithmeticDef_112 Y N')) (zmodDef_164 PolynomialRingsNs2078 n (IsConvexMeasureLtPred8 t lam e om n) (IsConvexMeasureLtPred34 t lam e om n) E₁ E₂
          (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • convexMeasureDef_424 W (coreArithmeticDef_112 Y N')))
        (absDef_484 (IsPrimeLePred116 (coreArithmeticDef_112 Y N')) (absDef_484 (IsPrimeLePred116 (coreArithmeticDef_112 Y N')) (zmodDef_164 PolynomialRingsNs2078 n (IsConvexMeasureLtPred8 t lam e om n)
          (IsConvexMeasureLtPred34 t lam e om n) E₁ E₂ (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • convexMeasureDef_424 W (coreArithmeticDef_112 Y N'))) ≤
        δ ^ 2 / 4 :=
    Filter.eventually_all.2 fun s => Lift.convex_measure_eventually_lem_156 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 _) _ (by positivity)
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with I hI
  intro _
  refine ⟨?_⟩
  exact
    { hw := hw
      hyps := h
      deriv_norm_eventually_lem := hU
      T := T
      prop_fld_1140 := prop_fld_1140
      hM := hS
      hn := hn
      hnp := hnp
      hSM := le_rfl
      val_fld_2406 := h_le_hyp_9538
      prop_fld_480 := prop_fld_480
      ht := ht
      hH := hHN
      edges := edges
      prop_fld_1074 := prop_fld_1074
      card_le_fld_18 := card_le_fld_18
      hζ := hζ
      prop_fld_782 := prop_fld_782
      prop_fld_1940 := prop_fld_1940
      core_arithmetic_eq_lem_17526 := core_arithmetic_eq_lem_17526
      hG := fun g hg => hg.1
      hpr := hI
      hη := by unfold CoreArithmeticNs2884.logSqrtDef_2; positivity
      val_fld_4128 := by positivity
      prop_fld_1328 := prop_fld_1328
      hδ1 := hδ1
      prop_fld_1244 := prop_fld_1244.le
      val_fld_4130 := h_le_hyp_6670.le
      prop_fld_972 := prop_fld_972
      prop_fld_520 := prop_fld_520 }

end AnalyticZeroFree

module
public import Proofs.ConvexMeasure.ConvexMeasureNs1448PolynomialRingsNs50
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureExists
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureLePart2
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPrimeInjLe
public import Proofs.ConvexMeasure.ConvexMeasureNs508ConvexMeasureNs326
public import Proofs.CoreArithmetic.AnalyticZeroFreeDefect
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs320ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1448.ConvexMeasureNs376

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries

private theorem convex_measure_eq_of_zmod_lem_274 {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q q' CoreArithmeticNs3504 : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (CoreArithmeticNs3504 α)] [∀ α, NeZero (q' α)] (ch : Finset σ)
    (X₁ : ∀ k : σ × Fin N, towerBound → ZMod (q k.1)) (E : ∀ k : σ × Fin N, towerBound → ZMod (CoreArithmeticNs3504 k.1))
    (X' : ∀ k : σ × Fin N, towerBound → ZMod (q' k.1)) (hU : MatrixLinearNs1134 (fun ω k => (X₁ k ω, E k ω, X' k ω))) :
    MatrixLinearNs1134 (fun ω k => zmodZmodDef_180 ch X₁ E X' k ω) := by
  let h : ∀ k : σ × Fin N, ZMod (CoreArithmeticNs3504 k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun k b =>
    if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((CoreArithmeticNs3504 k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
  let sh : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (CoreArithmeticNs3504 k.1) × ZMod (q' k.1) ≃
      ZMod (q k.1) × ZMod (CoreArithmeticNs3504 k.1) × ZMod (q' k.1) := fun k =>
    { toFun := fun p => (p.1 + h k p.2, p.2)
      invFun := fun p => (p.1 - h k p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 := PlacedTensorLiouville.Heights.ConvexMeasureNs320.convex_measure_eq_lem_4042 hU (Equiv.piCongrRight sh)
  have h2 : (fun ω => (Equiv.piCongrRight sh) (fun k => (X₁ k ω, E k ω, X' k ω))) =
      fun ω k => (zmodZmodDef_180 ch X₁ E X' k ω, (E k ω, X' k ω)) := by
    funext ω k
    simp only [Equiv.piCongrRight_apply, sh, h, Equiv.coe_fn_mk, zmodZmodDef_180]
    by_cases hk : k.1 ∈ ch <;> simp [hk, add_assoc]
  rw [h2] at h1
  exact convex_measure_eq_lem_4390 h1

theorem prime_inj_le_lem (hH : IsExpGaloisExistsPred) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : CombinatoricsGraphNs232), IsArtinGaloisEqPred1330 w.A →
    ∀ (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (S z : ℝ), CoreArithmeticNs2922 c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)]
      (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) →
      (∀ j, ∀ X : ∀ k : σ × Fin N, towerBound → ZMod (q k.1), MatrixLinearNs1134 (fun ω k => X k ω) →
        N * ∑ α ∈ A j, sumIntegralDef_12 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.IsZmodPrimeEqPred (Q j) (w.zmodDef_132 N J X) (w.core_arithmetic_eq_lem_2 N (expDef_66 sc g) Ω (Q j) (A j) X)) →
    ∀ (CoreArithmeticNs3504 : σ → ℕ) [∀ α, NeZero (CoreArithmeticNs3504 α)], (∀ α ∈ ch, CoreArithmeticNs3504 α = primeProdPrimeDef_2 Q A α) →
      (∀ α ∈ ch, (CoreArithmeticNs3504 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : towerBound → PolynomialRingsNs50 N ch q CoreArithmeticNs3504) (Z : towerBound → ArtinGaloisNs1492 N ch q q'), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C Z) →
    ∀ (y₀ : w.A.M.F) (ε Hx : ℝ), 0 ≤ ε →
      dist y₀ (w.zmodDef_132 N J fun k ω => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C ω, Z ω) k) ≤
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) →
      norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C) ^ 2 ≤ Hx →
    ∀ j, N * ∑ α ∈ A j, sumIntegralDef_12 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 -
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 -
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * expDef_66 sc g * Real.sqrt Hx ≤
      w.IsZmodPrimeEqPred (Q j) y₀ ((expDef_66 sc g).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C) := by
  obtain ⟨c₀, hR⟩ := prime_inj_le_lem_4 hH
  refine ⟨c₀, ?_⟩
  intro c hc w hw sc g S z h_step_hyp_10188 σ _ _ N a q Ω _ h_step_hyp_39358 J ch q' _ m Q A hQ h_step_hyp_55370 hA hyp CoreArithmeticNs3504 _ h_le_hyp_12796 h_dvd_hyp_224 C Z h_eq_hyp_8466 y₀ ε Hx
    hε hy₀ h_step_hyp_45232 j
  obtain ⟨X₁, E, X', hU, hrm, h_step_hyp_45158, -, -⟩ := ConvexMeasureNs1448.witt_subspace_ne_zero_of_prime_spectrum_ideal_lem N ch q q' CoreArithmeticNs3504 w C Z h_eq_hyp_8466
  have hUV : MatrixLinearNs1134 (fun ω k => zmodZmodDef_180 ch X₁ E X' k ω) := convex_measure_eq_of_zmod_lem_274 ch X₁ E X' hU
  have h1 := hyp j (zmodZmodDef_180 ch X₁ E X') hUV
  have h2 := hR c hc w hw sc g S z h_step_hyp_10188 σ N a q Ω h_step_hyp_39358 J ch q' CoreArithmeticNs3504 m Q A hQ h_step_hyp_55370 hA h_le_hyp_12796 h_dvd_hyp_224 X₁ E X' hU j
  rw [← h_step_hyp_45158] at h2
  have h_eq_hyp_3608 : w.zmodDef_132 N J (fun k ω => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C ω, Z ω) k) = w.zmodDef_132 N J (zmodZmodDef_180 ch X₁ E X') := by
    congr 1; funext k ω; exact hrm k ω
  rw [h_eq_hyp_3608] at hy₀
  set y := w.zmodDef_132 N J (zmodZmodDef_180 ch X₁ E X') with hy
  set t : ℝ := expDef_66 sc g with ht
  set x := t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C with hx
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by
    rw [ht]; unfold expDef_66
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) g.val_fld_5168.le) (Real.exp_pos _).le
  have hxm : x.integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [hx, FilteredRingGrading.integral_le_lem_12, combinatorics_graph_eq_zero_lem_344 w.A.toConvexMeasureNs210 (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_eq_hyp_8466).1, mul_zero]
  have key := ((w.A.pl (Q j)).abs_eq_zero_lem_218 y y₀).2.2.2.2 ((w.A.pl (Q j)).nu_2 x) Chain2.o
    ((w.A.pl (Q j)).abs_eq_zero_lem_218 x x).2.1 (w.A.pl (Q j)).convex_measure_eq_zero_lem_570
  simp only [(w.A.pl (Q j)).convex_measure_eq_zero_lem_268, sub_zero] at key
  rw [(w.A.pl (Q j)).abs_eq_zero_lem_38, core_arithmetic_eq_zero_lem_808 hxm] at key
  have hc' : dist y.matrix_linear_eq_lem_3254 y₀.matrix_linear_eq_lem_3254 ≤ dist y y₀ := FilteredRingGrading.abs_le_lem_1176 (convex_measure_eq_lem_2252 w.A) y y₀
  have h_ne_zero_hyp_980 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C) ≤ Real.sqrt Hx := by
    have := Real.abs_le_sqrt h_step_hyp_45232
    rwa [abs_of_nonneg (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _)] at this
  have hnx : norm_integral_eq_of_measurable_lem x = t * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C) := by
    rw [hx, CoreArithmeticNs3666.convex_measure_eq_lem_6884, Real.coe_toNNReal _ matrix_linear_exists_lem_1318]
  have hd : dist y y₀ ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by rw [dist_comm]; exact hy₀
  have mvpoly_poly_tot_deg_le_lem_206 : dist y.matrix_linear_eq_lem_3254 y₀.matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem x ≤
      ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * t * Real.sqrt Hx := by
    rw [hnx]
    calc dist y.matrix_linear_eq_lem_3254 y₀.matrix_linear_eq_lem_3254 * (t * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C))
        ≤ (ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) * (t * Real.sqrt Hx) :=
          mul_le_mul (hc'.trans hd) (mul_le_mul_of_nonneg_left h_ne_zero_hyp_980 matrix_linear_exists_lem_1318)
            (mul_nonneg matrix_linear_exists_lem_1318 (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _)) (mul_nonneg hε (Real.sqrt_nonneg _))
      _ = ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * t * Real.sqrt Hx := by ring
  have hb : w.IsZmodPrimeEqPred (Q j) y x - w.IsZmodPrimeEqPred (Q j) y₀ x ≤
      ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * t * Real.sqrt Hx := by
    unfold CombinatoricsGraphNs232.IsZmodPrimeEqPred
    exact (le_abs_self _).trans (key.trans mvpoly_poly_tot_deg_le_lem_206)
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs1448.ConvexMeasureNs376

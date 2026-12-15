module
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1312ConvexMeasureSurj
public import Proofs.ConvexMeasure.ConvexMeasureNs1856IntegralLe142
public import Proofs.ConvexMeasure.ConvexMeasureNs1182CoreArithmeticLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1182DepthConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1182ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1182

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1312

variable {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ]

theorem sum_prop_lem_38 (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (f : σ → ℝ) :
    ∑ α, f α = ∑ π, ∑ i : Fin 2, f (injDef_22 e π i) + ∑ i, f (e (Sum.inr i)) := by
  rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

theorem sum_eq_lem_796 (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) :
    sumDef_196 n st = ∑ π, sumDef_196 n (fun i => st (injDef_22 e π i)) + ∑ i, sumIntegralDef n (st (e (Sum.inr i))) (st (e (Sum.inr i))) := by
  unfold sumDef_196
  exact sum_prop_lem_38 e _

theorem sum_eq_lem_2468 (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) :
    sumDef_172 e n st = ∑ π, sumDef_172 abelianHeightsDef_530 n (fun i => st (injDef_22 e π i)) := by
  unfold sumDef_172
  refine Finset.sum_congr rfl fun π _ => ?_
  simp [Fintype.sum_unique]
  rfl

theorem convex_measure_le_lem_948 {x h P K ε : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (hK : 1 ≤ K) (hε : 0 ≤ ε) (prop_fld_734 : ε ≤ 21)
    (hxh : x ≤ h + ε) (hP : h ^ 2 ≤ P) (h3 : h ^ 2 ≤ 3 * K) : x ^ 2 ≤ P + 30 * K * ε := by
  have h1 : h ≤ 4 * K := by nlinarith
  have h2 : x ^ 2 ≤ (h + ε) ^ 2 := pow_le_pow_left₀ hx hxh 2
  nlinarith

theorem convex_measure_le_lem_1554 {x PolynomialRingsNs498 S δ u M K T c : ℝ} (hT : 100 ≤ T) (prop_fld_1244 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (prop_fld_1538 : 0 ≤ M) (h_le_hyp_6800 : M ≤ M ^ 2) (h_step_hyp_29554 : M ≤ T) (hK1 : 1 ≤ K) (h_step_hyp_19976 : M * K ≤ 2 * T ^ 2)
    (hc : 100000 ≤ c) (hx0 : 0 ≤ x) (h_ne_zero_hyp_1368 : 0 ≤ PolynomialRingsNs498) (hx : x ≤ √PolynomialRingsNs498 + δ + 60 * M * u)
    (hA : PolynomialRingsNs498 ≤ S + 30 * M * K * (δ + 20 * u) + M * δ) (hS : S ≤ 2 * M * K) :
    x ^ 2 ≤ S + T ^ 10 * δ + c * (M ^ 2 * K + 1) * u := by
  have hK0 : 0 ≤ K := by linarith
  have hP0 : 0 ≤ M * K := mul_nonneg prop_fld_1538 hK0
  have h_le_hyp_8148 : M ≤ M ^ 2 * K := le_trans h_le_hyp_6800 (le_mul_of_one_le_right (sq_nonneg M) hK1)
  have hPK : M * K ≤ M ^ 2 * K := mul_le_mul_of_nonneg_right h_le_hyp_6800 hK0
  have h_le_hyp_6798 : M ≤ M * K := le_mul_of_one_le_right prop_fld_1538 hK1
  have h_le_hyp_8070 : M * K * u ≤ M * K := mul_le_of_le_one_right hP0 hu1
  have h_le_hyp_6110 : M * δ ≤ M := mul_le_of_le_one_right prop_fld_1538 hδ1
  have h_step_hyp_54136 : M * K * δ ≤ M * K := mul_le_of_le_one_right hP0 hδ1
  have hA' : PolynomialRingsNs498 ≤ S + 30 * (M * K * δ) + 600 * (M * K * u) + M * δ := by
    have : 30 * M * K * (δ + 20 * u) = 30 * (M * K * δ) + 600 * (M * K * u) := by ring
    linarith
  have hA1 : PolynomialRingsNs498 ≤ 700 * (M * K) := by linarith
  have hsq : √PolynomialRingsNs498 ≤ 700 * (M * K) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hs0 : 0 ≤ √PolynomialRingsNs498 := Real.sqrt_nonneg _
  have hx2 : x ^ 2 ≤ (√PolynomialRingsNs498 + (δ + 60 * M * u)) ^ 2 := pow_le_pow_left₀ hx0 (by linarith) 2
  have matrix_linear_eq_lem_5150 : (√PolynomialRingsNs498 + (δ + 60 * M * u)) ^ 2 =
      PolynomialRingsNs498 + 2 * (δ * √PolynomialRingsNs498) + 120 * (M * u * √PolynomialRingsNs498) + (δ + 60 * M * u) ^ 2 := by
    rw [add_sq, Real.sq_sqrt h_ne_zero_hyp_1368]; ring
  have hc1 : δ * √PolynomialRingsNs498 ≤ 700 * (M * K * δ) + δ := by
    have := mul_le_mul_of_nonneg_left hsq prop_fld_1244
    linarith [show δ * (700 * (M * K) + 1) = 700 * (M * K * δ) + δ by ring]
  have h_le_hyp_7920 : 0 ≤ M * u := mul_nonneg prop_fld_1538 hu0
  have norm_le_lem_26 : M * u * √PolynomialRingsNs498 ≤ 700 * (M ^ 2 * K * u) + M * u := by
    have := mul_le_mul_of_nonneg_left hsq h_le_hyp_7920
    linarith [show M * u * (700 * (M * K) + 1) = 700 * (M ^ 2 * K * u) + M * u by ring]
  have h_le_hyp_5010 : M * u ≤ M ^ 2 * K * u := mul_le_mul_of_nonneg_right h_le_hyp_8148 hu0
  have h_le_hyp_1808 : M * K * u ≤ M ^ 2 * K * u := mul_le_mul_of_nonneg_right hPK hu0
  have hE : (δ + 60 * M * u) ^ 2 ≤ δ + 120 * (M * δ) + 3600 * (M ^ 2 * K * u) := by
    have h1 : δ ^ 2 ≤ δ := by nlinarith
    have h2 : δ * (M * u) ≤ M * δ := by
      have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right prop_fld_1538 hu1) prop_fld_1244
      linarith [show δ * M = M * δ by ring]
    have h3 : M ^ 2 * u ^ 2 ≤ M ^ 2 * K * u := by
      have hu2 : u ^ 2 ≤ u := by nlinarith
      have := mul_le_mul_of_nonneg_left hu2 (sq_nonneg M)
      have h4 : M ^ 2 * u ≤ M ^ 2 * K * u :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg M) hK1) hu0
      linarith
    have : (δ + 60 * M * u) ^ 2 = δ ^ 2 + 120 * (δ * (M * u)) + 3600 * (M ^ 2 * u ^ 2) := by ring
    linarith
  have h_ne_zero_hyp_2010 : 4000 * T ^ 2 ≤ T ^ 10 := by
    have : T ^ 10 = T ^ 2 * T ^ 8 := by ring
    have h_dvd_hyp_98 : (4000 : ℝ) ≤ T ^ 8 := by
      calc (4000 : ℝ) ≤ 100 ^ 8 := by norm_num
        _ ≤ T ^ 8 := pow_le_pow_left₀ (by norm_num) hT 8
    rw [this]; nlinarith [sq_nonneg T]
  have h_le_hyp_3158 : M ≤ T ^ 2 := by nlinarith
  have h_step_hyp_39436 : 1430 * (M * K * δ) + 121 * (M * δ) + 3 * δ ≤ T ^ 10 * δ := by
    have h1 : 1430 * (M * K) + 121 * M + 3 ≤ T ^ 10 := by nlinarith
    have := mul_le_mul_of_nonneg_right h1 prop_fld_1244
    linarith [show (1430 * (M * K) + 121 * M + 3) * δ = 1430 * (M * K * δ) + 121 * (M * δ) + 3 * δ by ring]
  have h_prod_ne_zero_hyp_6 : 0 ≤ M ^ 2 * K * u := by positivity
  have hcu : 100000 * (M ^ 2 * K * u) ≤ c * (M ^ 2 * K + 1) * u := by
    have h1 : c * (M ^ 2 * K + 1) * u = c * (M ^ 2 * K * u) + c * u := by ring
    have h2 := mul_le_mul_of_nonneg_right hc h_prod_ne_zero_hyp_6
    have h3 : 0 ≤ c * u := mul_nonneg (by linarith) hu0
    linarith
  linarith

theorem log_le_lem_1346 {m hi t : ℝ} (hm : 0 ≤ m) (hhi : 0 < hi) (h4 : 4 * hi ≤ t) :
    2 * m * hi ^ 2 * Real.log 2 / t ^ 2 ≤ m := by
  have ht : 0 < t := by linarith
  have hl : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h_ne_zero_hyp_608 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  have h_norm_lt_hyp_22 : 16 * hi ^ 2 ≤ t ^ 2 := by nlinarith
  nlinarith [mul_nonneg hm (sq_nonneg hi), mul_nonneg (mul_nonneg hm (sq_nonneg hi)) h_ne_zero_hyp_608.le]

theorem core_arithmetic_eq_of_zmod_lem_212 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (X : towerBound → Box Q) (hX : MatrixLinearNs1134 X) (α : σ) :
    MatrixLinearNs1134 fun o => X o α := by
  let φ : Box Q →+ ZMod (Q α) := Pi.evalAddMonoidHom (fun β => ZMod (Q β)) α
  have hφ : Function.Surjective φ := fun y => ⟨Pi.single α y, by simp [φ]⟩
  exact PolynomialRingsNs52.convex_measure_eq_lem_5558 (convex_measure_prop_of_surj_lem φ hφ) X hX

theorem convex_measure_eq_lem_5430 (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (X : towerBound → Box Q) (hX : MatrixLinearNs1134 X)
    (π : Pl) : MatrixLinearNs1134 fun o (i : Fin 2) => X o (injDef_22 e π i) := by
  let φ : Box Q →+ ∀ i : Fin 2, ZMod (Q (injDef_22 e π i)) :=
    { toFun := fun x i => x (injDef_22 e π i)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact PolynomialRingsNs52.convex_measure_eq_lem_5558 (convex_measure_prop_of_surj_lem φ (surj_eq_lem_10 e π)) X hX

end ArtinDedekindLSeries.ConvexMeasureNs1182

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1856

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34
open ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1312 ArtinDedekindLSeries.ConvexMeasureNs1182

theorem convex_measure_le_lem_2180 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, PolynomialRingsNs52.IsInjNeZeroPred ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) →
      norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v => IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y
              (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) ^ 2 ≤
        sumDef_196 sc.n st - 2 * sumDef_172 e sc.n st / (k * σ') +
          2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 + (sc.T ^ c₁)⁻¹ +
          c * ((Fintype.card σ : ℝ) ^ 2 * (m + 1) + 1) / σ' ∧
      norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v => IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y
              (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) ^ 2 ≤ sumDef_196 sc.n st + Fintype.card Pl * m + (sc.T ^ c₁)⁻¹ +
              c * ((Fintype.card σ : ℝ) ^ 2 * (m + 1) + 1) / σ' := by
  obtain ⟨coreArithmeticDef_2748, hA⟩ := convex_measure_ne_zero_lem_92 hS (c₁ + 10)
  obtain ⟨artinGaloisDef_92, hB⟩ := convex_measure_le_lem_1832 hS (c₁ + 10)
  obtain ⟨mvpoly_poly_coeff_le_lem_92, hC⟩ := zmod_le_lem_118 (c₁ + 10)
  refine ⟨max (max coreArithmeticDef_2748 artinGaloisDef_92) (max mvpoly_poly_coeff_le_lem_92 100000), ?_⟩
  intro c hc w sc g hR hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hs hhi hlh J k ν hν prop_fld_1940 h_mem_hyp_2636 h_step_hyp_12624
    σ' h_le_hyp_14024 h_le_hyp_11510 h_le_hyp_4526 hΛ R hR1 h_le_hyp_668 s hs' h_exp_le_hyp_142 B' Z h_step_hyp_11636
  have h_step_hyp_61688 : coreArithmeticDef_2748 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have h_eq_hyp_5226 : artinGaloisDef_92 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have h_eq_zero_hyp_128 : mvpoly_poly_coeff_le_lem_92 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hc0 : 100000 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  set X : towerBound → Box Q := fun o => IsZmodZmodEqPred20 (B' o) (Z o) with h_mem_hyp_2866
  have hX : MatrixLinearNs1134 X := PolynomialRingsNs52.convex_measure_eq_lem_5558 convex_measure_eq_lem_6780 (mvpoly_poly_eq_lem_28 B' Z) h_step_hyp_11636
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have hσ1 : (1 : ℝ) ≤ σ' := by exact_mod_cast h_le_hyp_14024
  have h_le_hyp_3136 : 1 ≤ lo := le_trans hσ1 h_le_hyp_11510
  have h_lt_hyp_202 : 0 < hi := by linarith
  have core_arithmetic_exists_lem_758 : (3 : ℝ) ≤ k := by exact_mod_cast prop_fld_1940
  have h_lt_hyp_2254 : (0 : ℝ) < k * σ' := by positivity
  obtain ⟨h_sqrt_le_hyp_26, h_le_hyp_13580, h_step_hyp_4834, h_log_hyp_64⟩ := card_le_lem_382 (by omega : 1 ≤ c) hCS hs h_le_hyp_3136 hhi
  have h_step_hyp_11882 : ∀ π, sumDef_196 sc.n (fun i => st (injDef_22 e π i)) ≤ 2 * m ∧
      0 ≤ sumDef_172 abelianHeightsDef_530 sc.n (fun i => st (injDef_22 e π i)) := fun π => by
    obtain ⟨h1, h2, -, -⟩ := card_le_lem_382 (by omega : 1 ≤ c) (convex_measure_eq_lem_2518 e hCS π)
      (fun i j μ h => hs _ j μ h) h_le_hyp_3136 hhi
    refine ⟨?_, h2⟩
    simpa using h1
  set δ : ℝ := (sc.T ^ (c₁ + 10))⁻¹ with h_step_hyp_18116
  have prop_fld_1244 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
  have hu0 : (0 : ℝ) ≤ 1 / (σ' : ℝ) := by positivity
  have hu1 : 1 / (σ' : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hσ1
  have h_step_hyp_14954 : 2 * (m : ℝ) * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ m := log_le_lem_1346 (by positivity) h_lt_hyp_202 h_le_hyp_4526
  have h_step_hyp_60578 : ∀ π, norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v =>
        IsZmodZmodEqPred6 abelianHeightsDef_530 (fun i => (J (injDef_22 e π i)).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y (fun o i => X o (injDef_22 e π i))) ^ 2 ≤
      (sumDef_196 sc.n (fun i => st (injDef_22 e π i)) - 2 * sumDef_172 abelianHeightsDef_530 sc.n (fun i => st (injDef_22 e π i)) / (k * σ') +
        2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) + 30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ))) := fun π => by
    obtain ⟨h, h0, hP, hx⟩ := hA c h_step_hyp_61688 w sc g hR hG abelianHeightsDef_530 (fun i => st (injDef_22 e π i)) m l L q₀ (fun i => N (injDef_22 e π i))
      (fun i => Q (injDef_22 e π i)) H (convex_measure_eq_lem_2518 e hCS π) lo hi (fun i j μ h => hs _ j μ h) hhi hlh
      (fun i => J (injDef_22 e π i)) ν hν prop_fld_1940 h_mem_hyp_2636 h_step_hyp_12624 σ' h_le_hyp_14024 h_le_hyp_11510 h_le_hyp_4526 hΛ R hR1 h_le_hyp_668 s hs' h_exp_le_hyp_142 _ (convex_measure_eq_lem_5430 e X hX π)
    obtain ⟨hp1, hp2⟩ := h_step_hyp_11882 π
    have log_height_le_lem_26 : 0 ≤ 2 * sumDef_172 abelianHeightsDef_530 sc.n (fun i => st (injDef_22 e π i)) / (k * σ') := by positivity
    refine convex_measure_le_lem_948 (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) h0 (by linarith) (by positivity) ?_ ?_ hP ?_
    · have : 20 * (1 / (σ' : ℝ)) ≤ 20 := by linarith
      linarith
    · have : (20 : ℝ) / σ' = 20 * (1 / σ') := by ring
      linarith
    · linarith
  have hyi : ∀ i, norm_integral_eq_of_measurable_lem ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2 ≤
      sumIntegralDef sc.n (st (e (Sum.inr i))) (st (e (Sum.inr i))) + δ := fun i =>
    hC c h_eq_zero_hyp_128 w sc g hR (J _) _ (core_arithmetic_eq_of_zmod_lem_212 X hX _)
  have hsplit := hB c h_eq_hyp_5226 w sc g hR hG e st m l L q₀ N Q H hCS lo hi hs hhi hlh J ν hν prop_fld_1940 h_mem_hyp_2636 h_step_hyp_12624 σ' h_le_hyp_14024 h_le_hyp_11510
    h_le_hyp_4526 hΛ R hR1 h_le_hyp_668 s hs' h_exp_le_hyp_142 X hX
  have h_card_le_hyp_358 : (Fintype.card h_step_hyp_49496 : ℝ) ≤ Fintype.card σ := by
    have hinj : Function.Injective fun i : h_step_hyp_49496 => e (Sum.inr i) := fun a b h => by
      simpa using e.injective h
    exact_mod_cast Fintype.card_le_of_injective _ hinj
  set M : ℝ := (Fintype.card σ : ℝ) with h_log_hyp_324
  have prop_fld_1538 : 0 ≤ M := by positivity
  have hK1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hε0 : 0 ≤ δ + 20 * (1 / (σ' : ℝ)) := by positivity
  have h_step_hyp_4674 := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => h_step_hyp_60578 π
  have h_mem_hyp_3562 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hyi i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h_step_hyp_4674 h_mem_hyp_3562
  have h_step_hyp_30506 : (∑ π, (sumDef_196 sc.n (fun i => st (injDef_22 e π i)) -
        2 * sumDef_172 abelianHeightsDef_530 sc.n (fun i => st (injDef_22 e π i)) / (k * σ') +
        2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2)) +
      ∑ i, sumIntegralDef sc.n (st (e (Sum.inr i))) (st (e (Sum.inr i))) =
      sumDef_196 sc.n st - 2 * sumDef_172 e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 := by
    rw [sum_eq_lem_796 e, sum_eq_lem_2468 e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  have h_step_hyp_29554 : M ≤ sc.T := by
    have h1 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
        _ = sc.T := Real.rpow_one _
    exact le_trans hCS.card_le h1
  have h_step_hyp_19976 : M * ((m : ℝ) + 1) ≤ 2 * sc.T ^ 2 := by
    rcases isEmpty_or_nonempty σ with h_zmod_eq_hyp_50 | ⟨⟨α⟩⟩
    · have : M = 0 := by rw [h_log_hyp_324, Fintype.card_eq_zero]; simp
      rw [this, zero_mul]; positivity
    · have h1 := h_log_hyp_64 α
      have h2 := hCS.log_fld_2 α
      have hl : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have h3 : (m : ℝ) * 0.69 ≤ m * Real.log 2 := mul_le_mul_of_nonneg_left hl.le hm0
      have h_le_hyp_7224 : (m : ℝ) + 1 ≤ 2 * sc.T := by linarith
      calc M * ((m : ℝ) + 1) ≤ sc.T * (2 * sc.T) := mul_le_mul h_step_hyp_29554 h_le_hyp_7224 (by positivity) (by positivity)
        _ = 2 * sc.T ^ 2 := by ring
  have h_le_hyp_6800 : M ≤ M ^ 2 := by
    have := Nat.le_self_pow (two_ne_zero) (Fintype.card σ)
    rw [h_log_hyp_324]; exact_mod_cast this
  have h_card_le_hyp_428 : (0 : ℝ) ≤ Fintype.card Pl := by positivity
  have h_step_hyp_59718 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ M * m := by
    have h1 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 =
        (Fintype.card Pl : ℝ) * (2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) := by ring
    rw [h1]
    calc (Fintype.card Pl : ℝ) * (2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) ≤ (Fintype.card Pl : ℝ) * m :=
          mul_le_mul_of_nonneg_left h_step_hyp_14954 h_card_le_hyp_428
      _ ≤ M * m := mul_le_mul_of_nonneg_right h_step_hyp_4834 (by positivity)
  have h_le_hyp_14546 : 0 ≤ 2 * sumDef_172 e sc.n st / (k * σ') := by positivity
  have hS2 : sumDef_196 sc.n st - 2 * sumDef_172 e sc.n st / (k * σ') +
      2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ 2 * M * ((m : ℝ) + 1) := by
    nlinarith
  have h_log_hyp_526 : (∑ π, norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v =>
        IsZmodZmodEqPred6 abelianHeightsDef_530 (fun i => (J (injDef_22 e π i)).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y (fun o i => X o (injDef_22 e π i))) ^ 2 +
      ∑ i, norm_integral_eq_of_measurable_lem ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) ≤
      (sumDef_196 sc.n st - 2 * sumDef_172 e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) +
        30 * M * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ))) + M * δ := by
    have h1 : (Fintype.card Pl : ℝ) * (30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ)))) ≤
        M * (30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ)))) :=
      mul_le_mul_of_nonneg_right h_step_hyp_4834 (by positivity)
    have h2 : (Fintype.card h_step_hyp_49496 : ℝ) * δ ≤ M * δ := mul_le_mul_of_nonneg_right h_card_le_hyp_358 prop_fld_1244
    have h3 : M * (30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ)))) =
        30 * M * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ))) := by ring
    linarith
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ ∑ π, norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v =>
        IsZmodZmodEqPred6 abelianHeightsDef_530 (fun i => (J (injDef_22 e π i)).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y (fun o i => X o (injDef_22 e π i))) ^ 2 +
      ∑ i, norm_integral_eq_of_measurable_lem ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2 := by positivity
  have hx' : norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v => IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y X) ≤
      √(∑ π, norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v =>
        IsZmodZmodEqPred6 abelianHeightsDef_530 (fun i => (J (injDef_22 e π i)).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y (fun o i => X o (injDef_22 e π i))) ^ 2 +
      ∑ i, norm_integral_eq_of_measurable_lem ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) + δ + 60 * M * (1 / (σ' : ℝ)) := by
    have : 60 * M * (1 / (σ' : ℝ)) = 60 * (Fintype.card σ : ℝ) / σ' := by rw [h_log_hyp_324]; ring
    rw [this]; exact hsplit
  have key := convex_measure_le_lem_1554 hT prop_fld_1244 hδ1 hu0 hu1 prop_fld_1538 h_le_hyp_6800 h_step_hyp_29554 hK1 h_step_hyp_19976 (c := (c : ℝ)) (by exact_mod_cast hc0)
    (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) h_ne_zero_hyp_1368 hx' h_log_hyp_526 hS2
  have h_step_hyp_42658 : sc.T ^ 10 * δ = (sc.T ^ c₁)⁻¹ := by
    rw [h_step_hyp_18116, pow_add]
    have : sc.T ^ 10 ≠ 0 := by positivity
    field_simp
  have hcu : (c : ℝ) * (M ^ 2 * ((m : ℝ) + 1) + 1) * (1 / (σ' : ℝ)) =
      c * ((Fintype.card σ : ℝ) ^ 2 * (m + 1) + 1) / σ' := by rw [h_log_hyp_324]; ring
  rw [h_step_hyp_42658, hcu] at key
  refine ⟨key, ?_⟩
  have h3 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ Fintype.card Pl * m := by
    have h1 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 =
        (Fintype.card Pl : ℝ) * (2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) := by ring
    rw [h1]; exact mul_le_mul_of_nonneg_left h_step_hyp_14954 h_card_le_hyp_428
  linarith


end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1856

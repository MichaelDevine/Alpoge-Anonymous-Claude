module
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureNs1776
public import Proofs.ConvexMeasure.ConvexMeasureNs2162ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs2162ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1796LogSumEq
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasure86
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureExists

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem convex_measure_le_lem_3960 {t h e o : ℝ} (c₁ : ℕ) (ht : 100 ≤ t) (infPlaceFinPlaceDiscrDef : 0 ≤ h) (hh : h ≤ t ^ 2)
    (he : e ≤ (t ^ (2 * c₁ + 3))⁻¹) (ho : o ≤ (t ^ (2 * c₁ + 3))⁻¹) :
    e + √(2 * o + 2 * e * √h) ≤ (t ^ c₁)⁻¹ / 2 := by
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := by linarith
  have hx0 : 0 < (t ^ c₁)⁻¹ := by positivity
  have hx1 : (t ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ core_arithmetic_eq_lem_1284)
  have hs0 : 0 < t⁻¹ := by positivity
  have hs1 : t⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) ht
  have hst : t⁻¹ * t = 1 := inv_mul_cancel₀ matrix_linear_exists_lem_1318.ne'
  have hε : (t ^ (2 * c₁ + 3))⁻¹ = (t ^ c₁)⁻¹ ^ 2 * t⁻¹ ^ 3 := by
    rw [show 2 * c₁ + 3 = c₁ * 2 + 3 by ring, pow_add, pow_mul, mul_inv, inv_pow, inv_pow]
  rw [hε] at he ho
  set x := (t ^ c₁)⁻¹ with hx
  set s := t⁻¹ with hs
  have hsq : √h ≤ t := by
    calc √h ≤ √(t ^ 2) := Real.sqrt_le_sqrt hh
      _ = t := Real.sqrt_sq matrix_linear_exists_lem_1318.le
  have h_coeff_eq_hyp_48 := Real.sqrt_nonneg h
  have hε0 : 0 ≤ x ^ 2 * s ^ 3 := by positivity
  have core_arithmetic_prop_lem_2620 : 2 * o + 2 * e * √h ≤ (2 * x * s) ^ 2 := by
    have h1 : e * √h ≤ x ^ 2 * s ^ 3 * t := by
      calc e * √h ≤ x ^ 2 * s ^ 3 * √h := mul_le_mul_of_nonneg_right he h_coeff_eq_hyp_48
        _ ≤ x ^ 2 * s ^ 3 * t := mul_le_mul_of_nonneg_left hsq hε0
    have h2 : x ^ 2 * s ^ 3 * t = x ^ 2 * s ^ 2 := by
      calc x ^ 2 * s ^ 3 * t = x ^ 2 * s ^ 2 * (s * t) := by ring
        _ = x ^ 2 * s ^ 2 := by rw [hst, mul_one]
    have h3 : x ^ 2 * s ^ 3 ≤ x ^ 2 * s ^ 2 := by
      have : s ^ 3 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
      exact mul_le_mul_of_nonneg_left this (sq_nonneg x)
    nlinarith
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : √(2 * o + 2 * e * √h) ≤ 2 * x * s := by
    calc √(2 * o + 2 * e * √h) ≤ √((2 * x * s) ^ 2) := Real.sqrt_le_sqrt core_arithmetic_prop_lem_2620
      _ = 2 * x * s := Real.sqrt_sq (by positivity)
  have h4 : x ^ 2 * s ^ 3 ≤ x * s := by
    have hxs : 0 ≤ x * s := by positivity
    have : x * s ^ 2 ≤ 1 := by nlinarith
    calc x ^ 2 * s ^ 3 = (x * s) * (x * s ^ 2) := by ring
      _ ≤ (x * s) * 1 := mul_le_mul_of_nonneg_left this hxs
      _ = x * s := mul_one _
  have h5 : x * s ≤ x / 100 := by
    calc x * s ≤ x * (1 / 100) := mul_le_mul_of_nonneg_left hs1 hx0.le
      _ = x / 100 := by ring
  linarith

theorem convex_measure_le_lem_2258 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (sc₂ : CoreArithmeticNs3364) (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)] (J₂ : ∀ α, w.ConvexMeasureNs1206 sc₂ (Q₂ α) (st α)),
      sc₂.ω = sc.ω → sc₂.n = sc.n → sc₂.lo = sc.lo → sc₂.Y = sc.Y → sc.T ≤ sc₂.T → sc.e ≤ sc₂.e →
      sc₂.G = sc.G → sc₂.τ = sc.τ → ConvexMeasureNs326 c₀ sc₂ g →
      (∀ α, (Q α : ℝ) * sc.T ^ c ≤ Q₂ α) → (∀ α, Real.log (Q₂ α) ≤ 2 * sc.T) →
      IsConvexMeasureLePred28 e Q₂ (H * (g.β * sc.T) ^ c) 1 →
      PolynomialRingsNs52.MatrixLinearExpansionNs (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N)
        (matrixLinearDef_1364 e (fun α => (J₂ α).toArtinGaloisNs814.toConvexMeasureNs1988) u N) ((sc.T ^ c₁)⁻¹ / 2) := by
  obtain ⟨matrix_linear_eq_lem_2250, hcu⟩ := ConvexMeasureNs2162.convex_measure_le_lem_758 hS (2 * c₁ + 3)
  obtain ⟨cf, hcf⟩ := ConvexMeasureNs2162.convex_measure_le_lem_1348 hS (2 * c₁ + 3)
  refine ⟨max matrix_linear_eq_lem_2250 cf, ?_⟩
  intro c hc w sc g hR hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_closed_hyp_32 J u hu sc₂ Q₂ _ J₂ hω hn hlo hY hT he
    hG₂ hτ hR₂ hQ₂ h_log_hyp_436 val_fld_2332 Z IsConvexMeasureExistsPred82
  have h_le_hyp_2030 : matrix_linear_eq_lem_2250 ≤ c := le_trans (le_max_left _ _) hc
  have h_le_hyp_6644 : cf ≤ c := le_trans (le_max_right _ _) hc
  obtain ⟨B', hB', h_step_hyp_62732⟩ := sum_eq_zero_of_submodule_card_lem (Box Q) IsConvexMeasureExistsPred82.1
  have h_step_hyp_11636 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) := convex_measure_iff_lem_102.2 ⟨hB', IsConvexMeasureExistsPred82, h_step_hyp_62732⟩
  obtain ⟨D, hD, h_step_hyp_17394⟩ := sum_eq_zero_of_submodule_card_lem (Box Q₂) h_step_hyp_11636.1
  have h_step_hyp_15138 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 D (mvpoly_poly_eq_lem_28 B' Z)) := convex_measure_iff_lem_102.2 ⟨hD, h_step_hyp_11636, h_step_hyp_17394⟩
  have hU : MatrixLinearNs1134 fun o => (B' o, Z o, D o) :=
    MatrixLinearNs1134.comp h_step_hyp_15138 (f := fun p : Box Q₂ × (Box Q × Box N) => (p.2.1, p.2.2, p.1))
      (convex_measure_eq_lem_4216
        { toFun := fun p => (p.2.1, p.2.2, p.1), invFun := fun p => (p.2.2, p.1, p.2.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  let ι : Box Q → Box Q₂ := fun b α => ((b α).val : ZMod (Q₂ α))
  have h_step_hyp_24634 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => D o + ι (B' o)) Z) := by
    obtain ⟨h_le_hyp_15102, -, hind⟩ := convex_measure_iff_lem_102.1 (MatrixLinearNs1134.matrix_linear_eq_lem_2346 h_step_hyp_15138 (fun p => ι p.1))
    exact convex_measure_iff_lem_102.2 ⟨h_le_hyp_15102, IsConvexMeasureExistsPred82, hind.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)⟩
  have h_eq_hyp_4826 : (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z =
      absDef_484 Z ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') := by
    rw [matrixLinearDef_1364, ConvexMeasureNs1988.convex_measure_eq_lem_4878 _ B' Z h_step_hyp_11636]
    show absDef_484 Z ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) ⊞₂
      (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => B' o) = _
    rw [one_smul]
  have h_eq_hyp_8 : (matrixLinearDef_1364 e (fun α => (J₂ α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z =
      absDef_484 Z ((IsZmodZmodEqPred6 e (fun α => (J₂ α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y (fun o => IsZmodZmodEqPred20 (D o + ι (B' o)) (Z o)) ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => D o + ι (B' o))) := by
    rw [matrixLinearDef_1364, ConvexMeasureNs1988.convex_measure_eq_lem_4878 _ _ Z h_step_hyp_24634]
    show absDef_484 Z ((IsZmodZmodEqPred6 e (fun α => (J₂ α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y (fun o => IsZmodZmodEqPred20 (D o + ι (B' o)) (Z o)) ⊞₂
      (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => D o + ι (B' o)) = _
    rw [one_smul]
  have hX₁ : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (B' o) (Z o) := MatrixLinearNs1134.comp h_step_hyp_11636 convex_measure_eq_lem_6780
  have hX₂ : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (D o + ι (B' o)) (Z o) := MatrixLinearNs1134.comp h_step_hyp_24634 convex_measure_eq_lem_6780
  have matrix_eq_lem_2288 := ConvexMeasureConeNs2.mono ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).fix _ hX₁)
    (Z' := mvpoly_poly_eq_lem_28 B' Z) (fun _ _ h => by rw [show B' _ = B' _ from congrArg Prod.fst h,
      show Z _ = Z _ from congrArg Prod.snd h])
  have h_eq_hyp_2346 := ConvexMeasureConeNs2.mono ((IsZmodZmodEqPred6 e (fun α => (J₂ α).toArtinGaloisNs814.toConvexMeasureNs1988) u).fix _ hX₂)
    (Z' := mvpoly_poly_eq_lem_28 (fun o => D o + ι (B' o)) Z) (fun _ _ h => by
      rw [show D _ + ι (B' _) = D _ + ι (B' _) from congrArg Prod.fst h, show Z _ = Z _ from congrArg Prod.snd h])
  have hd := hcu c h_le_hyp_2030 w sc g hR hG e st m l L q₀ N Q H h_closed_hyp_32 J u hu sc₂ Q₂ J₂ hω hn hlo hY hT he hG₂ hτ
    (max matrix_linear_eq_lem_2250 cf) (le_max_left _ _) hR₂ hQ₂ h_log_hyp_436 val_fld_2332 B' Z D hU
  have hip := hcf c h_le_hyp_6644 w sc g hR hG e st m l L q₀ N Q H h_closed_hyp_32 J u hu B' Z h_step_hyp_11636
  have hs := ArtinDedekindLSeries.PolynomialRingsNs50.convex_measure_prop_lem_86 w.A hU ι ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).mean _ hX₁) matrix_eq_lem_2288
    ((IsZmodZmodEqPred6 e (fun α => (J₂ α).toArtinGaloisNs814.toConvexMeasureNs1988) u).mean _ hX₂) h_eq_hyp_2346 hd hip
  have h_mem_hyp_2262 := ConvexMeasureNs1796.log_sum_eq_lem_28 IsConvexMeasureExistsPred82
  have h_le_hyp_3870 := ConvexMeasureNs1796.log_sum_eq_lem_28 hB'
  have matrix_linear_le_lem_250 := ConvexMeasureNs1796.convex_measure_le_lem_3030 h_closed_hyp_32 IsConvexMeasureExistsPred82 hB'
  have val_fld_4070 : 0 ≤ ∑ α, Real.log (N α) := Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _
  have h_ne_zero_hyp_604 : 0 ≤ ∑ α, Real.log (Q α) := Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _
  rw [h_eq_hyp_4826, h_eq_hyp_8]
  refine hs.2.1.trans (convex_measure_le_lem_3960 c₁ sc.artin_galois_le_lem_1846 ?_ ?_ le_rfl le_rfl)
  · rw [h_le_hyp_3870]; exact h_ne_zero_hyp_604
  · rw [h_mem_hyp_2262] at matrix_linear_le_lem_250; linarith

end ArtinDedekindLSeries.PolynomialRingsNs34

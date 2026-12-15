module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs2226ConvexMeasureExists
public import Proofs.ConvexMeasure.ConvexMeasureNs2226ConvexMeasureExistsPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs2226ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188

def IsConvexMeasureExistsPred24 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_hyp_43606 US zc : ℝ} {MatrixLinearNs900 Q q₁ artinGaloisDef_686 : ℕ} [NeZero MatrixLinearNs900] [NeZero Q] [NeZero q₁] [NeZero artinGaloisDef_686],
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q ≤ MatrixLinearNs900 → 4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * artinGaloisDef_686 ≤ q₁ →
    sc.T ^ C * artinGaloisDef_686 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_step_hyp_43606 ≤ Real.log MatrixLinearNs900 → Real.log MatrixLinearNs900 + Real.log h + 40 * Real.log sc.T ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log artinGaloisDef_686 → h_step_hyp_43606 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η),
      ∀ ζ : ∀ x : ArtinGaloisNs1314 Φ β r, ZmodLogZmodStruct w sc q₁ ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η), (∀ x, ConvexMeasureNs1482.AbsZmodStruct2 (ζ x)) →
        ∀ (v : Fin 3) (B' : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q) (Z : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686),
          MatrixLinearNs1134 (fun o => (B' o, Z o)) →
            dist ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y
                  (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
              ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) artinGaloisDef_686 (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988)).Y Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤
              C * ConvexMeasureNs1482.tendstoDef sc 6 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))

theorem convex_measure_le_lem_1052 {w : AnalyticZeroFree.CombinatoricsGraphNs232} (s o F : w.A.M.F) {eA eB polynomialRingsDef_244 : ℝ}
    (hA : norm_integral_eq_of_measurable_lem o ^ 2 ≤ norm_integral_eq_of_measurable_lem s ^ 2 + eA) (hB : norm_integral_eq_of_measurable_lem s ^ 2 - eB ≤ tensorLiouvilleDef_126 (o ⊞₂ F) s) (hC : tensorLiouvilleDef_126 s F ≤ polynomialRingsDef_244) :
    dist (s ⊞₂ F) (o ⊞₂ F) ^ 2 ≤ eA + 2 * eB + 2 * polynomialRingsDef_244 := by
  have h1 := abs_le_lem_16 (s ⊞₂ F) (o ⊞₂ F)
  have h2 := convex_measure_le_lem_3988 s F
  have h3 := convex_measure_le_lem_3988 o F
  have h4 := convex_measure_le_lem_3684 (o ⊞₂ F) s F
  have h5 := convex_measure_le_lem_3684 F o F
  have core_arithmetic_eq_lem_23628 := convex_measure_eq_lem_500 (s ⊞₂ F) (o ⊞₂ F)
  have h7 := convex_measure_eq_lem_500 (o ⊞₂ F) F
  have h_dvd_hyp_98 := convex_measure_eq_zero_lem_266 F
  have h_eq_hyp_32 := convex_measure_eq_lem_500 o F
  linarith

theorem convex_measure_eq_lem_6110 : IsConvexMeasureExistsPred24 := by
  obtain ⟨c₁, C₁, h₁⟩ := ConvexMeasureNs2226.convex_measure_eq_lem_7388
  obtain ⟨c₂, C₂, h₂⟩ := ConvexMeasureNs2226.convex_measure_eq_lem_586
  obtain ⟨c₃, C₃, h₃⟩ := ConvexMeasureNs2226.convex_measure_eq_lem_926
  set C' : ℝ := |C₁| + 2 * |C₂| + 2 * |C₃| with hC'
  refine ⟨max c₁ (max c₂ c₃), max (Real.sqrt C') (max C₁ (max C₂ C₃)), ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc MatrixLinearNs900 Q q₁ artinGaloisDef_686 _ _ _ _ hN hR h_le_hyp_8790 hq₁ hQ hY hl₁ hl₂ h_step_hyp_1076 h_step_hyp_59314 h_step_hyp_272 h_step_hyp_11946
    J ζ hζ v B' Z hU
  have hR₁ := hR.mono (le_max_left c₁ (max c₂ c₃))
  have hR₂ := hR.mono ((le_max_left c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have h_le_hyp_12424 := hR.mono ((le_max_right c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have hl₂' : Real.log MatrixLinearNs900 ≤ US := by
    have := Real.log_nonneg val_fld_5822
    have := Real.log_nonneg ((one_le_pow₀ val_fld_5822).trans hR.env.polynomial_rings_le_lem_1844)
    linarith
  have hQi : ∀ MatrixLinearNs356 : ℝ, MatrixLinearNs356 ≤ max (Real.sqrt C') (max C₁ (max C₂ C₃)) → sc.T ^ MatrixLinearNs356 * (artinGaloisDef_686 : ℝ) ≤ Q := fun MatrixLinearNs356 hi =>
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le val_fld_5822 hi) (Nat.cast_nonneg _)) hQ
  have hQ₁ := hQi C₁ ((le_max_left _ _).trans (le_max_right _ _))
  have hQ₂ := hQi C₂ (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have h_eq_hyp_7566 := hQi C₃ (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hA := h₁ hN hR₁ h_le_hyp_8790 hq₁ hQ₁ hY hl₁ hl₂' h_step_hyp_1076 h_step_hyp_59314 h_step_hyp_272 h_step_hyp_11946 J ζ hζ v B' Z hU
  have hB := h₂ hN hR₂ h_le_hyp_8790 hq₁ hQ₂ hY hl₁ hl₂ h_step_hyp_1076 h_step_hyp_59314 h_step_hyp_272 h_step_hyp_11946 J ζ hζ v B' Z hU
  have hC := h₃ hN h_le_hyp_12424 h_le_hyp_8790 hq₁ h_eq_hyp_7566 hY hl₁ hl₂' h_step_hyp_1076 h_step_hyp_59314 h_step_hyp_272 h_step_hyp_11946 J ζ hζ v B' Z hU
  clear hY
  have hsq := convex_measure_le_lem_1052 _ _ _ hA hB hC
  set M : ℝ := (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) with hM
  have prop_fld_1538 : 0 ≤ M := Nat.cast_nonneg _
  have h_exp_le_hyp_48 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by unfold ConvexMeasureNs1482.tendstoDef; exact Real.rpow_nonneg (by linarith [sc.artin_galois_le_lem_1846]) _
  have h_step_hyp_51080 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M := mul_nonneg (sq_nonneg _) prop_fld_1538
  have val_fld_5594 : 0 ≤ C' := by positivity
  have key : ∀ d : ℝ, 0 ≤ d →
      d ^ 2 ≤ C₁ * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M + 2 * (C₂ * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M) + 2 * (C₃ * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M) →
      d ≤ max (Real.sqrt C') (max C₁ (max C₂ C₃)) * ConvexMeasureNs1482.tendstoDef sc 6 * Real.sqrt M := by
    intro d core_arithmetic_exists_lem_828 hd
    have k₁ : C₁ * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M ≤ |C₁| * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) h_step_hyp_51080
    have k₂ : C₂ * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M ≤ |C₂| * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) h_step_hyp_51080
    have k₃ : C₃ * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M ≤ |C₃| * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) h_step_hyp_51080
    have hK : (Real.sqrt C' * ConvexMeasureNs1482.tendstoDef sc 6 * Real.sqrt M) ^ 2 = C' * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M := by
      rw [mul_pow, mul_pow, Real.sq_sqrt val_fld_5594, Real.sq_sqrt prop_fld_1538]
    have hK0 : 0 ≤ Real.sqrt C' * ConvexMeasureNs1482.tendstoDef sc 6 * Real.sqrt M := by positivity
    have has_deriv_eq_lem_62 : d ^ 2 ≤ (Real.sqrt C' * ConvexMeasureNs1482.tendstoDef sc 6 * Real.sqrt M) ^ 2 := by
      have hsplit : (|C₁| + 2 * |C₂| + 2 * |C₃|) * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M = |C₁| * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M +
          2 * (|C₂| * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M) + 2 * (|C₃| * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M) := by ring
      rw [hK, hC', hsplit]; linarith [k₁, k₂, k₃, hd]
    have h_det_mem_hyp : d ≤ Real.sqrt C' * ConvexMeasureNs1482.tendstoDef sc 6 * Real.sqrt M := by
      nlinarith [has_deriv_eq_lem_62, core_arithmetic_exists_lem_828, hK0]
    exact h_det_mem_hyp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h_exp_le_hyp_48)
      (Real.sqrt_nonneg _))
  exact key _ dist_nonneg hsq

end ArtinDedekindLSeries.CutOutInWeight

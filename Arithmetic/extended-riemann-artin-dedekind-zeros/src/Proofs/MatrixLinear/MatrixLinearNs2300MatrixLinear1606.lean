module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasure756
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734.MatrixLinearNs2300

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.PolynomialRingsNs34

theorem matrix_linear_prop_lem_1606 {L : Type*} [CoreArithmeticExtendNs4 L] {y : FilteredRingGrading L} {r R : ℝ} (hy : ConvexMeasureExactNs y r) (t : ℝ≥0)
    (hR : (t : ℝ) * r ≤ R) : (t • y).ConvexMeasureNs78 R := by
  have hw : y.ConvexMeasureNs78 r := by
    refine ⟨fun a ha => ?_, hy.2⟩
    exact top_unique (hy.1 ▸ y.anti ha)
  have hs := hw.smul t
  refine ⟨fun a ha => hs.low a (le_trans ha (neg_le_neg hR)), fun a ha => hs.high a (lt_of_le_of_lt hR ha)⟩

theorem matrix_linear_le_lem_982 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (hM : mass_2 (M.Sub Unit) = 1)
    {x v : M.F} {R : ℕ} (core_arithmetic_eq_lem_15176 : v.ConvexMeasureNs78 (R : ℝ)) {ε : ℝ} (hxv : dist x v ≤ ε) :
    dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R x) x ≤ 1 + 2 * ε := by
  have hc : FilteredRingGrading.convex_measure_le_lem_8 (R : ℝ≥0) v = v := FilteredRingGrading.ConvexMeasureNs78.convex_measure_le_lem_2782 (R := (R : ℝ≥0)) (by simpa using core_arithmetic_eq_lem_15176)
  have hlip : dist (FilteredRingGrading.convex_measure_le_lem_8 (R : ℝ≥0) x) v ≤ dist x v := by
    have := (FilteredRingGrading.abs_integral_eq_lem_10 (L := M.Sub Unit) (R : ℝ≥0)).dist_le_mul x v
    rw [hc, NNReal.coe_one, one_mul] at this
    exact this
  have h_eq_hyp_7540 : dist (FilteredRingGrading.convex_measure_le_lem_8 (R : ℝ≥0) x) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R x) ≤ 1 := by
    have := FilteredRingGrading.convex_measure_le_lem_3330 (L := M.Sub Unit) (θ := 0) one_pos (FilteredRingGrading.convex_measure_le_lem_8 (R : ℝ≥0) x)
    rw [hM, Real.sqrt_one, mul_one] at this
    simpa [ConvexMeasureNs2026.convex_measure_eq_lem_3002] using this
  calc dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R x) x ≤ dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R x) (FilteredRingGrading.convex_measure_le_lem_8 (R : ℝ≥0) x) + dist (FilteredRingGrading.convex_measure_le_lem_8 (R : ℝ≥0) x) x :=
        dist_triangle _ _ _
    _ ≤ 1 + (dist (FilteredRingGrading.convex_measure_le_lem_8 (R : ℝ≥0) x) v + dist v x) := by
        rw [dist_comm]; exact add_le_add h_eq_hyp_7540 (dist_triangle _ _ _)
    _ ≤ 1 + 2 * ε := by rw [dist_comm v x]; linarith

theorem matrix_linear_le_lem_2240 {T s : ℝ} (hT : 100 ≤ T) (hs : 0 ≤ s) : 2 * (s * (T ^ 3)⁻¹) ≤ s / T ^ 2 := by
  have val_fld_2864 : 0 < T := by linarith
  rw [div_eq_mul_inv, ← mul_assoc, mul_comm 2 s, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hs
  rw [show T ^ 3 = T ^ 2 * T by ring, mul_inv, ← mul_assoc]
  have h2 : 0 < (T ^ 2)⁻¹ := by positivity
  have h1 : 2 * T⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one val_fld_2864]; linarith
  nlinarith

theorem inj_le_lem_10 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422),
    ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → (∀ u, (|ν u| : ℝ) ≤ H) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (Z : towerBound → Box N), MatrixLinearNs1134 Z →
      ∃ D : ConvexMeasureNs2026.Data2 w.A.M k, (∀ u, D.g u = convexMeasureDef_306 (ν u)) ∧ (∀ u, D.R u = R) ∧
        ∀ u, dist (D.z u) (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z) ≤
          1 + 2 * ((σ' : ℝ) * (sc.T ^ c₁)⁻¹) := by
  obtain ⟨c₀, hc₀⟩ := convex_measure_le_lem_2718 hS c₁
  refine ⟨c₀, fun c hc w sc g hR hG Pl h_step_hyp_49496 σ _ _ _ _ _ e st m l L q₀ N Q _ _ H h_closed_hyp_32 J k ν hν hH σ' _ R hR₁ _ Z IsConvexMeasureExistsPred82 => ?_⟩
  have hz : ∀ u, dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z))
      (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z) ≤ 1 + 2 * ((σ' : ℝ) * (sc.T ^ c₁)⁻¹) := by
    intro u
    obtain ⟨y, hy, hdy⟩ := (hc₀ c hc w sc g hR hG e st m l L q₀ N Q H h_closed_hyp_32 J (ν u) (hH u)).2.2.2.1 Z IsConvexMeasureExistsPred82
    refine matrix_linear_le_lem_982 w.A.mass (v := σ' • y) (matrix_linear_prop_lem_1606 hy.range σ' ?_) ?_
    · have : (0 : ℝ) ≤ 2 := by norm_num
      linarith
    · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]
      exact mul_le_mul_of_nonneg_left hdy σ'.coe_nonneg
  refine ⟨{ g := fun u => convexMeasureDef_306 (ν u)
            det := fun u => by simp [convexMeasureDef_306, Matrix.det_fin_two]
            IsMatrixLePred24 := fun u v huv => by
              have : (ν u : ℚ) ≠ ν v := by exact_mod_cast hν.ne huv
              simpa [convexMeasureDef_306, eq_comm] using this
            z := fun u => ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z)
            R := fun _ => R
            int := fun u => ConvexMeasureNs2026.convex_measure_eq_lem_1544 R _ }, fun _ => rfl, fun _ => rfl, hz⟩

end ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734.MatrixLinearNs2300

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.PolynomialRingsNs34

theorem inj_le_lem_30 (hS : IsExpGaloisExistsPred) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422),
    ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → (∀ u, (|ν u| : ℝ) ≤ H) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (Z : towerBound → Box N), MatrixLinearNs1134 Z →
      ∃ D : ConvexMeasureNs2026.Data2 w.A.M k, (∀ u, D.g u = convexMeasureDef_306 (ν u)) ∧ (∀ u, D.R u = R) ∧
        ∀ u, dist (D.z u) (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z) ≤ 2 + σ' / sc.T ^ 2 := by
  obtain ⟨c₀, hc₀⟩ := MatrixLinearNs2300.inj_le_lem_10 hS 3
  refine ⟨c₀, fun c hc w sc g hR hG Pl h_step_hyp_49496 σ _ _ _ _ _ e st m l L q₀ N Q _ _ H h_closed_hyp_32 J k ν hν hH σ' h1 R hR₁ hR₂ Z IsConvexMeasureExistsPred82
    => ?_⟩
  obtain ⟨D, hg, h_step_hyp_34740, hd⟩ := hc₀ c hc w sc g hR hG e st m l L q₀ N Q H h_closed_hyp_32 J ν hν hH σ' h1 R hR₁ hR₂ Z IsConvexMeasureExistsPred82
  have h_eq_hyp_322 := MatrixLinearNs2300.matrix_linear_le_lem_2240 sc.artin_galois_le_lem_1846 σ'.coe_nonneg
  exact ⟨D, hg, h_step_hyp_34740, fun u => (hd u).trans (by linarith)⟩

end ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734

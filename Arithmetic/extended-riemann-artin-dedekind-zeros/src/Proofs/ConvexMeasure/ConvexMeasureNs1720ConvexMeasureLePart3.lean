module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureNs1776
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureExists
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLe
public import Proofs.CoreArithmetic.AnalyticZeroFreeMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

theorem convex_measure_le_lem_3140 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], ConvexMeasureNs1776 c sc g e st m l L q₀ N Q' H →
        ∀ J' : ∀ α, w.ConvexMeasureNs1206 sc (Q' α) (st α),
          PolynomialRingsNs52.MatrixLinearExpansionNs (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N)
            (matrixLinearDef_1364 e (fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988) u N) (sc.T ^ c₁)⁻¹ := by
  obtain ⟨cN, hN⟩ := convex_measure_le_lem_2258 hS c₁
  obtain ⟨mvpoly_poly_coeff_le_lem_92, hC⟩ := convex_measure_exists_lem_182 hS (cN + 1) (by omega)
  refine ⟨max cN mvpoly_poly_coeff_le_lem_92, fun c hc w sc g hR hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_closed_hyp_32 J u hu Q' _ h_abs_eq_hyp_4 J' => ?_⟩
  obtain ⟨sc₂, Q₂, hQ₂, J₂, hω, hn, hlo, hY, hT, he, hG₂, hτ, hR₂, matrix_linear_eq_lem_5150, diff_on_diff_exists_lem_8, val_fld_2332⟩ :=
    hC c (le_of_max_le_right hc) w sc g hR hG e st m l L q₀ N Q H h_closed_hyp_32
  have hR₂' : ConvexMeasureNs326 cN sc₂ g := AnalyticZeroFree.ConvexMeasureNs326.mono (by omega) hR₂
  have hle : ∀ (P : σ → ℕ) [∀ α, NeZero (P α)], ConvexMeasureNs1776 c sc g e st m l L q₀ N P H →
      ∀ α, (P α : ℝ) * sc.T ^ c ≤ Q₂ α := by
    intro P _ hP α
    have hpos : (0 : ℝ) < P α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (P α))
    have h_abs_le_hyp_186 : (P α : ℝ) ≤ Real.exp (sc.T / 100) := by
      rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr (hP.log_fld_2 α)
    have val_fld_2864 : (0 : ℝ) ≤ sc.T ^ c := pow_nonneg (by linarith [sc.artin_galois_le_lem_1846]) c
    exact (mul_le_mul_of_nonneg_right h_abs_le_hyp_186 val_fld_2864).trans (matrix_linear_eq_lem_5150 α)
  have h1 := hN c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H h_closed_hyp_32 J u hu sc₂ Q₂ J₂
    hω hn hlo hY hT he hG₂ hτ hR₂' (hle Q h_closed_hyp_32) diff_on_diff_exists_lem_8 val_fld_2332
  have h2 := hN c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q' H h_abs_eq_hyp_4 J' u hu sc₂ Q₂ J₂
    hω hn hlo hY hT he hG₂ hτ hR₂' (hle Q' h_abs_eq_hyp_4) diff_on_diff_exists_lem_8 val_fld_2332
  intro X hX
  calc dist _ _ ≤ dist ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y X)
          ((matrixLinearDef_1364 e (fun α => (J₂ α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y X) +
        dist ((matrixLinearDef_1364 e (fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y X)
          ((matrixLinearDef_1364 e (fun α => (J₂ α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y X) := dist_triangle_right _ _ _
    _ ≤ (sc.T ^ c₁)⁻¹ / 2 + (sc.T ^ c₁)⁻¹ / 2 := add_le_add (h1 X hX) (h2 X hX)
    _ = (sc.T ^ c₁)⁻¹ := by ring

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720

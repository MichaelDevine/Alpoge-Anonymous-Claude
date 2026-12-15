module

public import Proofs.CombinatoricsGraph.ArtinGaloisNs2666Zmod110
public import Proofs.ArtinGalois.CombinatoricsGraphNs150ArtinGalois110
public import Proofs.ArtinGalois.ArtinGaloisNs218Bij2
public import Proofs.ArtinGalois.AbelianHeightsNs136ArtinGaloisEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs2666

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_of_card_lem_48 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0)
    (hA : ConvexMeasureShapesNs ω S n fun _ (ν : κ × Fin (r + 1) × w.D) => A ν.1 ν.2.1)
    (hcard : (Fintype.card ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {q₂ q₃ m : ℕ} [NeZero q₂] [NeZero q₃] [NeZero m] (h_le_hyp_5302 : q₃ = q₂ * m) (h_eq_hyp_6070 : ContainsSpecialLinear ω S n q₂)
    (hm : (4 : ℝ) ^ r * S ^ 30 ≤ m) (h_step_hyp_14562 : ArtinGaloisNs1154 ω S n fun _ : κ × Fin (r + 1) × w.D => q₃)
    (v : ℤ) (core_arithmetic_eq_lem_15176 : 1 ≤ v ∧ v ≤ 3) (Z : κ × Fin (r + 1) → towerBound → convexMeasureDef_696 w.D q₂)
    (U : κ × Fin (r + 1) → towerBound → convexMeasureDef_696 w.D m) (hZU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o ν => Z ν o) fun o ν => U ν o))
    (MatrixLinearNs2220 : WittSubspaceNs122) (h_sum_hyp_130 : MatrixLinearNs2220.Is fun o ν => U ν o) (hoff : MatrixLinearNs2220.IsConvexMeasureLePred66 fun o ν => Z ν o) (ϱ : ℝ≥0)
    (h_le_hyp_520 : (ϱ : ℝ) ≤ S) (h_lt_hyp_82 : ∀ P ∈ ω.S, ∀ (ν : κ × Fin (r + 1) × w.D) μ, A ν.1 ν.2.1 0 μ ≤ ϱ) {P : Nat.Primes} (hP : P ∈ ω.S) :
    ∃ E' : κ × Fin (r + 1) × w.D → towerBound → ZMod ((P : ℕ) ^ n),
      AnalyticZeroFree.CombinatoricsGraphNs150 (tau_2 S) E' (fun ν => PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_iff_lem_206 (zmodDef_110 w q₂ m q₃ v Z U ν)) ∧
      ∀ E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n),
        w.IsPrimeZmodPropPred2 P n (tau_2 S) E (fun ν => w.artinGaloisDef_1058 1 (Z ν)) →
        dist (ArtinDedekindLSeries.ArtinGaloisNs38.ideal_exists_lem (w.A.res P) MatrixLinearNs2220 ϱ (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (fun ν => A ν.1 ν.2.1) E'))
          (primeZmodDef_52 w P n A (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E) ≤ 1 / (2 * S) := by
  classical
  obtain ⟨hSt, h_mem_hyp_1262, h_le_hyp_10786⟩ := hA
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  obtain ⟨F₀, Q, ψ, h_eq_hyp_1298, hX, hH⟩ := CombinatoricsGraphNs150.artin_galois_prop_lem_110 hreg h_le_hyp_5302 h_eq_hyp_6070 hm h_step_hyp_14562 v core_arithmetic_eq_lem_15176 Z U hZU hP
  refine ⟨_, hH, fun E hE => ?_⟩
  have h1 := ArtinGaloisNs218.artin_galois_prop_of_card_lem_84 hreg h_le_hyp_5302 h_mem_hyp_1262 h_eq_hyp_6070 h_step_hyp_14562 v Z U hZU MatrixLinearNs2220 h_sum_hyp_130 hoff hP F₀ Q h_eq_hyp_1298 hX A
    (hSt P hP).1 ϱ h_le_hyp_520 (h_lt_hyp_82 P hP) ψ
  have h2 := AbelianHeightsNs136.artin_galois_prop_of_log_prime_lem hreg hcard h_eq_hyp_6070 hP (h_le_hyp_10786 P hP) Z F₀ Q U h_eq_hyp_1298 hX v A (hSt P hP).1 ϱ h_le_hyp_520
    (h_lt_hyp_82 P hP) E hE
  have hS0 : (0 : ℝ) < S := by linarith
  have matrix_linear_eq_lem_8308 : S ^ (-5 : ℝ) = (S ^ 5)⁻¹ := by rw [Real.rpow_neg hS0.le]; norm_cast
  have h_step_hyp_31906 : S ^ (-13 : ℝ) = (S ^ 13)⁻¹ := by rw [Real.rpow_neg hS0.le]; norm_cast
  have h4 : (14 : ℝ) ≤ S ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 4]
  have h_le_hyp_4850 : (S ^ 13)⁻¹ ≤ (S ^ 5)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hfin : 7 * (S ^ 5)⁻¹ ≤ 1 / (2 * S) := by
    rw [show S ^ 5 = S * S ^ 4 by ring, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h4 hS0.le]
  refine le_trans (dist_triangle _ _ _) (le_trans (add_le_add h1 h2) ?_)
  rw [matrix_linear_eq_lem_8308, h_step_hyp_31906]
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs2666

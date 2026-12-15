module

public import Proofs.ArtinGalois.ArtinGaloisNs38PrimeZmod52
public import Proofs.ArtinGalois.ArtinGaloisNs2666ArtinGaloisCard
public import Proofs.ArtinGalois.ArtinGaloisNs38Smul
public import Proofs.ArtinGalois.CoreArithmeticNs3528ConvexMeasureEq
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyArtinGalois72

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_of_prime_lem_70 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {y : w.W.M.F} {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e e' δ δ' : ℝ} (h : CoreArithmeticNs3040 w ω y x e δ) (he : e ≤ e') (hδ : δ ≤ δ') : CoreArithmeticNs3040 w ω y x e' δ' := by
  obtain ⟨g, hg0, IsSumExistsPred28, hm⟩ := h
  exact ⟨g, hg0, IsSumExistsPred28.trans he, ConvexMeasureNs10.ConvexMeasureNs2124.mono ω hm hδ fun P _ hP => hP.trans (by linarith)⟩

open Classical in
theorem enter {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n N k M r : ℕ}
    (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (h_le_hyp_5606 : c₀ ≤ 1)
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    (h_poly_hyp_56 : ∀ P ∈ ω.S, r < (P : ℕ)) {q₂ q₃ m : ℕ} [NeZero q₂] [NeZero q₃] (h_le_hyp_5302 : q₃ = q₂ * m) (h_eq_hyp_6070 : ContainsSpecialLinear ω S n q₂)
    (hm : (4 : ℝ) ^ r * S ^ 30 ≤ m) (hq₂ : w.ArtinGaloisNs1154 ω S n fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂)
    (h_step_hyp_14562 : ArtinGaloisNs1154 ω S n fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D => q₃)
    (hK : ConvexMeasureShapesNs ω S n fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) =>
      c₀ • CoreArithmeticNs1442 (n := k) f h η r ν.1 ν.2.1)
    {B₁ e₁ : ℝ} (hB : B₁ ≤ G) (he : e₁ ≤ 1)
    (hQ : w.combinatoricsGraphDef_32.ConvexMeasureNs74 ω S n (fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) =>
      c₀ • CoreArithmeticNs1442 (n := k) f h η r ν.1 ν.2.1) (fun _ => q₃) B₁ e₁)
    (v : ℤ) (core_arithmetic_eq_lem_15176 : 1 ≤ v ∧ v ≤ 3) :
    MatrixLinearExpansionNs w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • CoreArithmeticNs1442 (n := k) f h η r β i) (fun P _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n)))
      (S ^ 5) (B₁ + S ^ 31) (e₁ + 1 / S) (S⁻¹ ^ 11) := by
  intro Z IsConvexMeasureExistsPred82
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  haveI : NeZero m := ⟨fun h0 => by
    have h4 : (0 : ℝ) < 4 ^ r * S ^ 30 := by positivity
    rw [h0] at hm
    push_cast at hm
    linarith⟩
  obtain ⟨U₀, hU₀, hI⟩ := sum_eq_zero_of_submodule_card_lem ((Fin N × Fin k × Fin M) × Fin (r + 1) → convexMeasureDef_696 w.D m) IsConvexMeasureExistsPred82.1
  have hZU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o ν => Z ν o) fun o (ν : (Fin N × Fin k × Fin M) × Fin (r + 1)) => U₀ o ν) := by
    have hZ' : MatrixLinearNs1134 (fun o (ν : (Fin N × Fin k × Fin M) × Fin (r + 1)) => Z ν o) :=
      ⟨IsConvexMeasureExistsPred82.1, fun c => (IsConvexMeasureExistsPred82.2 c).trans (by congr!)⟩
    have h2 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (ConvexMeasureNs506.matrix_linear_prop_of_lin_indep_zmod_lem_2 hU₀ hZ' hI) (Equiv.prodComm _ _)
    exact ⟨h2.1, fun c => (h2.2 c).trans (by congr!)⟩
  obtain ⟨MatrixLinearNs2220, h_sum_hyp_130, hoff⟩ := hU₀.core_arithmetic_ne_zero_lem_424 hI
  have h_le_hyp_520 : ((S.toNNReal : ℝ≥0) : ℝ) ≤ S := by rw [Real.coe_toNNReal _ hS0]
  have h_lt_hyp_82 : ∀ P ∈ ω.S, ∀ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) μ,
      (c₀ • CoreArithmeticNs1442 (n := k) f h η r ν.1 ν.2.1) 0 μ ≤ S.toNNReal := fun P hP ν μ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hS0]
    exact (hK.1 P hP).2 ν 0 μ
  have hX := ArtinGaloisNs2666.combinatorics_graph_eq_lem_3866 w h_le_hyp_5302 v Z (fun ν o => U₀ o ν) hZU
  obtain ⟨y, hy, h_eq_hyp_3334⟩ := prime_zmod_mem_lem hreg.2.1 (hQ _ hX)
  have hat : ∀ P, P ∈ ω.S → ∃ E' : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D → towerBound → ZMod ((P : ℕ) ^ n),
      AnalyticZeroFree.CombinatoricsGraphNs150 (tau_2 S) E' (fun ν => PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_iff_lem_206 (ArtinGaloisNs2666.zmodDef_110 w q₂ m q₃ v Z (fun ν o => U₀ o ν) ν)) ∧
      ∀ E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n),
        w.IsPrimeZmodPropPred2 P n (tau_2 S) E (fun ν => w.artinGaloisDef_1058 1 (Z ν)) →
        dist (ArtinDedekindLSeries.ArtinGaloisNs38.ideal_exists_lem (w.A.res P) MatrixLinearNs2220 S.toNNReal
            (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (fun ν => c₀ • CoreArithmeticNs1442 (n := k) f h η r ν.1 ν.2.1) E'))
          (primeZmodDef_52 w P n (fun β i => c₀ • CoreArithmeticNs1442 (n := k) f h η r β i)
            (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E) ≤ 1 / (2 * S) := fun P hP =>
    ArtinGaloisNs2666.artin_galois_prop_of_card_lem_48 hreg (fun β i => c₀ • CoreArithmeticNs1442 (n := k) f h η r β i) hK hcard h_le_hyp_5302 h_eq_hyp_6070 hm h_step_hyp_14562 v core_arithmetic_eq_lem_15176 Z
      (fun ν o => U₀ o ν) hZU MatrixLinearNs2220 h_sum_hyp_130 hoff S.toNNReal h_le_hyp_520 h_lt_hyp_82 hP
  choose! E' h_step_hyp_4754 h_step_hyp_8038 using hat
  have hc := h_eq_hyp_3334 E' h_step_hyp_4754
  have h_ne_hyp_104 : norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.top w.W) ^ 2 ≤ S ^ 2 := by
    rw [h_sum_hyp_130.top, convex_measure_eq_lem_5852 h_sum_hyp_130.core_arithmetic_eq_lem_236]
    refine (AnalyticZeroFree.log_card_sum_le_lem_20 h_sum_hyp_130.core_arithmetic_eq_lem_236).trans ?_
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card, Nat.cast_pow, Real.log_pow]
    have hd : (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * Fintype.card w.D ≤ S := by
      rw [← AnalyticZeroFree.Field.CoreArithmeticNs3528.card_eq_lem_112 w]
      simpa [Fintype.card_prod, Nat.cast_mul] using hcard
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
    have h_log_le_hyp_998 : 0 ≤ Real.log m := Real.log_nonneg hm1
    rcases isEmpty_or_nonempty ((Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) with hE | hN
    · have hc0 := Fintype.card_eq_zero (α := (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D)
      have h0 : (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * Fintype.card w.D = 0 := by
        simp only [Fintype.card_prod] at hc0 ⊢
        have h_le_hyp_10988 : ((Fintype.card (Fin N) * (Fintype.card (Fin k) * Fintype.card (Fin M)) *
            (Fintype.card (Fin (r + 1)) * Fintype.card w.D) : ℕ) : ℝ) = 0 := by exact_mod_cast hc0
        push_cast at h_le_hyp_10988 ⊢
        linarith [h_le_hyp_10988, show ((Fintype.card (Fin N) : ℝ) * (Fintype.card (Fin k) * Fintype.card (Fin M)) *
            (Fintype.card (Fin (r + 1)) * Fintype.card w.D)) = (Fintype.card (Fin N) : ℝ) *
            (Fintype.card (Fin k) * Fintype.card (Fin M) * Fintype.card (Fin (r + 1))) * Fintype.card w.D by ring]
      calc (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * (Fintype.card w.D * Real.log m)
          = ((Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * Fintype.card w.D) * Real.log m := by
            ring
        _ ≤ S ^ 2 := by rw [h0, zero_mul]; positivity
    · obtain ⟨α⟩ := hN
      have hq := (h_step_hyp_14562 α).1
      have matrix_linear_iff_lem_194 : (m : ℝ) ≤ q₃ := by
        rw [h_le_hyp_5302]
        push_cast
        have : (1 : ℝ) ≤ q₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₂)
        nlinarith
      have diff_on_diff_exists_lem_8 : Real.log m ≤ S := (Real.log_le_log (by linarith) matrix_linear_iff_lem_194).trans hq
      calc (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * (Fintype.card w.D * Real.log m)
          = ((Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * Fintype.card w.D) * Real.log m := by
            ring
        _ ≤ S * S := mul_le_mul hd diff_on_diff_exists_lem_8 h_log_le_hyp_998 hS0
        _ = S ^ 2 := by ring
  have h_dvd_hyp_30 : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨y', hy', hc'⟩ := CoreArithmeticNs3040.ideal_exists_lem hreg hy h_dvd_hyp_30 hB hc MatrixLinearNs2220 h_ne_hyp_104 h_le_hyp_520
  refine ⟨y', ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht.trans ?_⟩, fun E hE => ?_⟩
  · have complex_analytic_lt_lem_12 : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h_le_hyp_3688 : 2 * S ^ 4 ≤ S ^ 5 := by
      rw [pow_succ]
      nlinarith [pow_pos (by linarith : (0 : ℝ) < S) 4]
    linarith
  · have h_le_hyp_4444 : S ^ 30 ≤ S ^ 31 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  · have h_cont_hyp_126 := CoreArithmeticNs3040.move hc' (η := 1 / (2 * S)) (by positivity) fun P hP => h_step_hyp_8038 P hP (E P) (hE P hP)
    refine artin_galois_prop_of_prime_lem_70 h_cont_hyp_126 ?_ ?_
    · have : 1 / (2 * S) ≤ 1 / S := by gcongr; linarith
      linarith
    · have matrix_linear_eq_zero_lem_1390 : (0 : ℝ) ≤ S⁻¹ := inv_nonneg.mpr hS0
      have hi1 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have := pow_le_pow_of_le_one matrix_linear_eq_zero_lem_1390 hi1 (show 11 ≤ 12 by norm_num)
      linarith

end ArtinDedekindLSeries.ArtinGaloisNs38

module
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart29

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1856

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

private theorem convex_measure_prop_lem_144 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] (y : ConvexMeasureNs1988 w Γ) {R B o ρ : ℝ}
    (h : ∀ X : towerBound → Γ, MatrixLinearNs1134 X → w.ConvexMeasureNs14 (y.Y X) R B o) (hρ : R ≤ ρ) : PolynomialRingsNs52.WittSubspaceNs982 y ρ o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureExactNs.convex_measure_le_lem_586 hu.range hρ, hd⟩

private theorem log_le_lem_1506 {G e N S : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1) (hN1 : 1 ≤ N)
    (hN : N ≤ 2 * G) (hS : S = N * (G + 2)) :
    8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / 1 ^ 3 ≤ (G / e) ^ 20 := by
  set K := e⁻¹ with hK
  have hK1 : 1 ≤ K := one_le_inv_iff₀.2 ⟨he, he1⟩
  have h_ne_zero_hyp_1506 : 0 ≤ G := by linarith
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have val_fld_1558 : S ≤ 4 * G ^ 2 := by
    rw [hS]; nlinarith
  have h_sum_hyp_216 : 1 ≤ 2 * S / e := by
    rw [le_div_iff₀ he, hS]; nlinarith
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * S / e) := Real.log_nonneg h_sum_hyp_216
  have diff_on_diff_exists_lem_8 : Real.log (2 * S / e) ≤ 8 * G ^ 2 * K := by
    refine (Real.log_le_sub_one_of_pos (by linarith)).trans ?_
    rw [div_eq_mul_inv, ← hK]
    nlinarith
  have val_fld_4070 : 0 ≤ N := by linarith
  have val_fld_3692 : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_hyp_13034 : (10 : ℝ) ^ 20 ≤ G ^ 10 := by
    calc (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
      _ ≤ G ^ 10 := pow_le_pow_left₀ (by norm_num) hG 10
  have h_subset_hyp_216 : K ≤ K ^ 20 := le_self_pow₀ hK1 (by norm_num)
  calc 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / 1 ^ 3
      = 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) := by ring
    _ ≤ 8 * (4 * G ^ 2) * (2 * G) ^ 3 * ((2 * G) * G + 2000 * (2 * G) * (4 * G ^ 2) * (8 * G ^ 2 * K)) := by
        gcongr
    _ = 256 * G ^ 5 * (2 * G ^ 2 + 128000 * G ^ 5 * K) := by ring
    _ ≤ 256 * G ^ 5 * (130000 * G ^ 5 * K) := by
        gcongr
        nlinarith [mul_le_mul val_fld_3692 hK1 zero_le_one (by positivity : (0 : ℝ) ≤ G ^ 5)]
    _ = 33280000 * G ^ 10 * K := by ring
    _ ≤ G ^ 10 * G ^ 10 * K ^ 20 := by
        have hK0 : 0 ≤ K := by linarith
        have h1 : 33280000 * G ^ 10 * K ≤ G ^ 10 * G ^ 10 * K := by
          have : (33280000 : ℝ) ≤ G ^ 10 := by linarith
          have h_eq_hyp_2620 : 0 ≤ G ^ 10 := by positivity
          nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg h_eq_hyp_2620 hK0)]
        exact h1.trans (mul_le_mul_of_nonneg_left h_subset_hyp_216 (by positivity))
    _ = (G / e) ^ 20 := by rw [div_eq_mul_inv, mul_pow, ← hK]; ring

theorem convex_measure_le_lem_334 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H → ∀ ρ : ℝ, sc.G ^ 5 ≤ ρ →
      PolynomialRingsNs52.WittSubspaceNs982 (IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u) ρ (sc.T ^ c₁)⁻¹ ∧
      PolynomialRingsNs52.WittSubspaceNs982 (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N) ρ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨h_step_hyp_55408, h_step_hyp_42924⟩ := convex_measure_le_lem_2718 hS c₁
  refine ⟨max h_step_hyp_55408 (c₁ + 2), fun c hc w sc g hR hβ Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_closed_hyp_32 J u hu ρ hρ => ?_⟩
  have h_eq_hyp_9320 := h_step_hyp_42924 c (le_of_max_le_left hc) w sc g hR hβ e st m l L q₀ N Q H h_closed_hyp_32 J u hu
  refine ⟨?_, convex_measure_prop_lem_144 _ h_eq_hyp_9320.2.2.2.1 hρ⟩
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine h_closed_hyp_32.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  set CoreArithmeticNs3504 := Fintype.card σ + 1 with h_le_hyp_12796
  have h_le_hyp_4034 : (CoreArithmeticNs3504 : ℝ) ≤ sc.T + 1 := by rw [h_le_hyp_12796]; push_cast; linarith
  have h_le_hyp_6240 : (1 : ℝ) ≤ CoreArithmeticNs3504 := by rw [h_le_hyp_12796]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have he : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 := sc.tot_deg_le_lem_36.trans (by rw [div_le_one (by linarith)]; linarith)
  intro X hX
  have hXs : MatrixLinearNs1134 fun o => e.wittSubspaceDef_454 u (X o) := PolynomialRingsNs52.convex_measure_eq_lem_5558 (e.core_arithmetic_prop_lem_1088 u) X hX
  have h_step_hyp_7040 : ∀ α, MatrixLinearNs1134 fun o => e.wittSubspaceDef_454 u (X o) α := fun α =>
    convex_measure_prop_of_zmod_lem_206 (X := fun α o => e.wittSubspaceDef_454 u (X o) α) hXs α
  obtain ⟨h_eq_hyp_6110, -⟩ := w.convex_measure_eq_of_log_card_lem_10 Finset.univ (N := CoreArithmeticNs3504) (by rw [h_le_hyp_12796, Finset.card_univ]; omega)
    (by rw [h_le_hyp_12796]; omega) (fun α => (J α).Y fun o => e.wittSubspaceDef_454 u (X o) α) (fun _ => 1) sc.ω
    (fun α _ => (J α).mean _ (h_step_hyp_7040 α)) (fun α _ => (J α).approx _ (h_step_hyp_7040 α)) (fun _ _ => le_rfl)
    (by linarith) (by linarith) he he1 one_pos rfl
    ((log_le_lem_1506 (by linarith) he he1 h_le_hyp_6240 (by linarith) rfl).trans sc.prop_fld_1558)
  simp only [one_smul] at h_eq_hyp_6110
  obtain ⟨y, hy, hd⟩ := h_eq_hyp_6110
  refine ⟨y, PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureExactNs.convex_measure_le_lem_586 hy.range ?_, hd.trans ?_⟩
  · have h_ne_zero_hyp_1506 : 0 ≤ sc.G := by linarith
    have h3 : (12 : ℝ) ≤ sc.G ^    3 := by
      calc (12 : ℝ) ≤ 100 ^ 3 :=   by norm_num
        _ ≤ sc.G ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have h5 : sc.G ^ 5 = sc.G ^    2 * sc.G ^ 3 := by ring
    have h_dvd_hyp_186 : (CoreArithmeticNs3504 : ℝ) ≤ 2 * sc.G := by linarith
    have : 2 * ((CoreArithmeticNs3504 : ℝ) * (sc.G + 2)) ≤ 12 * sc.G ^ 2 := by nlinarith
    refine le_trans ?_ hρ
    rw [h5]
    nlinarith [sq_nonneg sc.G]
  · have h_prime_mem_hyp_6 : 0 < sc.T := by linarith
    have artin_galois_eq_lem_7246 : sc.e ≤ (sc.T ^ (c₁ + 2))⁻¹ := by
      refine hR.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 ?_))
      exact le_trans (le_max_right _ _) hc
    have h_le_hyp_11598 : 20 * (CoreArithmeticNs3504 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    have hsplit : (sc.T ^ (c₁ +    2))⁻¹ * sc.T ^ 2 = (sc.T ^ c₁)⁻¹ := by
      rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    calc 20 * (CoreArithmeticNs3504 : ℝ) * sc.e ≤ sc.T ^ 2 * (sc.T ^ (c₁ + 2))⁻¹ :=
          mul_le_mul h_le_hyp_11598 artin_galois_eq_lem_7246 he.le (by positivity)
      _ = (sc.T ^ c₁)⁻¹ := by rw   [mul_comm, hsplit]

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1856

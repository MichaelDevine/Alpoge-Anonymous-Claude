module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEqPart8
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEqPart2
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisNe
public import Proofs.ConvexMeasure.ConvexMeasureNs6PolyTotDeg
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ArtinGalois.SchemesCurvesNs564SumLe1366
public import Proofs.ArtinGalois.ArtinGaloisNs3072ArtinGaloisLePart3
public import Proofs.ArtinGalois.ArtinGaloisNs1176SumLe1500
public import Proofs.ConvexMeasure.ArtinGaloisNs2342LogCardLe
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2194
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_zero_lem_702 (E : SchemesCurvesNs564 L) {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} {X : towerBound → convexMeasureDef_696 E.w.D q}
    (hf : E.ArtinGaloisNs1154 m a q) (hX : MatrixLinearNs1134 X) : (E.ℛ.matrix_linear_exists_lem_470 a q X).integrable_integral_eq_of_tendsto_lem = 0 := by
  obtain ⟨h1, hn, -, ha, hq⟩ := hf
  exact (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

theorem sum_mem_lem_2070 (E : SchemesCurvesNs564 L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    (core_arithmetic_prop_lem_1546 s u).integrable_integral_eq_of_tendsto_lem = ∑ i ∈ s, (u i).integrable_integral_eq_of_tendsto_lem := by
  have key : ∀ l : List E.w.W.M.F, (l.foldr (· ⊞₂ ·) 0).integrable_integral_eq_of_tendsto_lem = (l.map FilteredRingGrading.integrable_integral_eq_of_tendsto_lem).sum := by
    intro l
    induction l with
    | nil => simpa using FilteredRingGrading.convex_measure_eq_zero_lem_854
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, FilteredRingGrading.convex_measure_eq_lem_1062, ih]
  unfold core_arithmetic_prop_lem_1546
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem artin_galois_eq_zero_lem_512 : ∀ κ : ℕ, ∃ κ' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ →
    F.p.integrable_integral_eq_of_tendsto_lem = 0 ∧ F.artinGaloisDef_1116.integrable_integral_eq_of_tendsto_lem = 0 ∧ norm_integral_eq_of_measurable_lem F.p ≤ E.Z ^ κ' ∧ norm_integral_eq_of_measurable_lem F.artinGaloisDef_1116 ≤ E.Z ^ κ' := by
  intro κ
  obtain ⟨matrixDef_284, hR⟩ := artin_galois_le_lem_2974 (L := L)
  obtain ⟨cF, hF⟩ := artin_galois_le_lem_2484 (L := L)
  refine ⟨κ + 2, matrixDef_284 + cF, fun E hE F hM => ?_⟩
  obtain ⟨h_eq_hyp_5914, -, -, -⟩ := hF E (hE.mono (by omega)) F
  obtain ⟨hUX, h_step_hyp_53298, -, -⟩ := artin_galois_prop_lem_638 F
  have h_step_hyp_53818 : E.ArtinGaloisNs1154 F.m F.mvpolyPolyDef_720 F.q := h_eq_hyp_5914 F.mvpolyPolyDef_720 (by simp) F.q (by simp)
  have matrix_eq_lem_1888 : E.ArtinGaloisNs1154 F.m F.s F.q₁ := h_eq_hyp_5914 F.s (by simp) F.q₁ (by simp)
  have hfy : E.ArtinGaloisNs1154 F.m F.y F.q₁ := h_eq_hyp_5914 F.y (by simp) F.q₁ (by simp)
  have h_step_hyp_25466 : ∀ k, MatrixLinearNs1134 (F.CombinatoricsGraphNs270 k) := fun k => ArtinGaloisNs1318.artin_galois_prop_lem_2144 E F.CombinatoricsGraphNs270 h_step_hyp_53298 k
  have hp0 : F.p.integrable_integral_eq_of_tendsto_lem = 0 := by
    show (E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q F.X ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun k => E.ℛ.matrix_linear_exists_lem_470 F.s F.q₁ (F.CombinatoricsGraphNs270 k)).integrable_integral_eq_of_tendsto_lem = 0
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, artin_galois_eq_zero_lem_702 E h_step_hyp_53818 hUX, sum_mem_lem_2070,
      Finset.sum_eq_zero fun k _ => artin_galois_eq_zero_lem_702 E matrix_eq_lem_1888 (h_step_hyp_25466 k), add_zero]
  have h_step_hyp_17596 : F.artinGaloisDef_1116.integrable_integral_eq_of_tendsto_lem = 0 := by
    show (core_arithmetic_prop_lem_1546 Finset.univ fun k => E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 k)).integrable_integral_eq_of_tendsto_lem = 0
    rw [sum_mem_lem_2070]
    exact Finset.sum_eq_zero fun k _ => artin_galois_eq_zero_lem_702 E hfy (h_step_hyp_25466 k)
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have hnr : ∀ {q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} {X : towerBound → convexMeasureDef_696 E.w.D q}, E.ArtinGaloisNs1154 F.m a q → MatrixLinearNs1134 X →
      norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a q X) ≤ E.Z := by
    intro q _ a X hf hX
    have h := hR E (hE.mono (by omega)) F.m q a X hf hX
    have h0 := convex_measure_eq_zero_lem_728 (E.ℛ.matrix_linear_exists_lem_470 a q X)
    nlinarith
  have hsum : ∀ a : ConvexMeasureNs884 L, E.ArtinGaloisNs1154 F.m a F.q₁ →
      norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun k => E.ℛ.matrix_linear_exists_lem_470 a F.q₁ (F.CombinatoricsGraphNs270 k)) ≤ E.Z ^ (κ + 1) := by
    intro a hf
    have h1 := ArtinDedekindLSeries.ArtinGaloisNs724.ArtinGaloisNs1176.sum_le_lem_1500 (E := E) Finset.univ fun k => E.ℛ.matrix_linear_exists_lem_470 a F.q₁ (F.CombinatoricsGraphNs270 k)
    have h2 : ∑ k : Fin F.M, norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a F.q₁ (F.CombinatoricsGraphNs270 k)) ≤ ∑ _k : Fin F.M, E.Z :=
      Finset.sum_le_sum fun k _ => hnr hf (h_step_hyp_25466 k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : (F.M : ℝ) * E.Z ≤ E.Z ^ κ * E.Z := mul_le_mul_of_nonneg_right hM (by linarith)
    rw [pow_succ]
    linarith
  have h_sqrt_le_hyp_14 : E.Z ≤ E.Z ^ (κ + 1) := by simpa using pow_le_pow_right₀ val_fld_588 (show 1 ≤ κ + 1 by omega)
  have hZ2 : 2 * E.Z ^ (κ + 1) ≤ E.Z ^ (κ + 2) := by
    rw [show κ + 2 = (κ + 1) + 1 by omega, pow_succ E.Z (κ + 1)]; nlinarith [one_le_pow₀ (n := κ + 1) val_fld_588, E.prop_fld_1142]
  refine ⟨hp0, h_step_hyp_17596, ?_, ?_⟩
  · show norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q F.X ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun k => E.ℛ.matrix_linear_exists_lem_470 F.s F.q₁ (F.CombinatoricsGraphNs270 k)) ≤ _
    have h1 := ArtinDedekindLSeries.ArtinGaloisNs2342.convex_measure_le_lem_1508 (E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q F.X) (core_arithmetic_prop_lem_1546 Finset.univ fun k => E.ℛ.matrix_linear_exists_lem_470 F.s F.q₁ (F.CombinatoricsGraphNs270 k))
    have h2 := hnr h_step_hyp_53818 hUX
    have h3 := hsum F.s matrix_eq_lem_1888
    linarith
  · have h3 := hsum F.y hfy
    have : norm_integral_eq_of_measurable_lem F.artinGaloisDef_1116 ≤ E.Z ^ (κ + 1) := h3
    linarith [one_le_pow₀ (n := κ + 1) val_fld_588]

theorem artin_galois_le_lem_2948 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050,
    (F.M : ℝ) ≤ E.Z ^ κ → (∀ j, -(E.Z ^ k)⁻¹ ≤ tensorLiouvilleDef_126 (F.coreArithmeticDef_926 j) F.p) ∧ -(E.Z ^ k)⁻¹ ≤ tensorLiouvilleDef_126 F.p F.CoreArithmeticNs782 := by
  intro κ k
  obtain ⟨cF, hF⟩ := artin_galois_le_lem_2484 (L := L)
  refine ⟨cF + (k + 2 * κ + 3), fun E hE F hM => ?_⟩
  obtain ⟨h_eq_hyp_5914, -, -, -⟩ := hF E (hE.mono (by omega)) F
  obtain ⟨hUX, h_step_hyp_53298, hUc, -⟩ := artin_galois_prop_lem_638 F
  have h_step_hyp_25466 : ∀ k, MatrixLinearNs1134 (F.CombinatoricsGraphNs270 k) := fun k => ArtinGaloisNs1318.artin_galois_prop_lem_2144 E F.CombinatoricsGraphNs270 h_step_hyp_53298 k
  have h_step_hyp_53818 : E.ArtinGaloisNs1154 F.m F.mvpolyPolyDef_720 F.q := h_eq_hyp_5914 F.mvpolyPolyDef_720 (by simp) F.q (by simp)
  have matrix_eq_lem_1888 : E.ArtinGaloisNs1154 F.m F.s F.q₁ := h_eq_hyp_5914 F.s (by simp) F.q₁ (by simp)
  have hfc : E.ArtinGaloisNs1154 F.m F.c F.q := h_eq_hyp_5914 F.c (by simp) F.q (by simp)
  have hc1 : 1 ≤ E.matrixDef_284 := le_trans (by omega) hE.1
  have hneg : ∀ {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ConvexMeasureNs884 L} {X : towerBound → convexMeasureDef_696 E.w.D q}
      {X' : towerBound → convexMeasureDef_696 E.w.D q'}, E.ArtinGaloisNs1154 F.m a q → E.ArtinGaloisNs1154 F.m a' q' → MatrixLinearNs1134 X → MatrixLinearNs1134 X' →
      -(E.sc.e * E.sc.T ^ 2) ≤ tensorLiouvilleDef_126 (E.ℛ.matrix_linear_exists_lem_470 a q X) (E.ℛ.matrix_linear_exists_lem_470 a' q' X') := by
    intro q q' _ _ a a' X X' hf hf' hX hX'
    obtain ⟨h1, hn, -, ha, hq⟩ := hf
    obtain ⟨h_eq_hyp_8490, hn', -, ha', hq'⟩ := hf'
    exact E.ℛ.artin_galois_le_lem_1428 hc1 ⟨h1, hn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, ha⟩ ⟨h_eq_hyp_8490, hn', E.g, E.exp_eventually_lem_18, E.prop_fld_2382, ha'⟩ hq hq' hX hX'
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.polynomial_rings_lt_lem_40.le (by positivity)
  have h_le_hyp_15358 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2 * κ + 1))⁻¹ := ArtinGaloisNs3072.artin_galois_le_lem_2738 E _ (hE.mono (by omega))
  set ε := E.sc.e * E.sc.T ^ 2 with hε
  have h_step_hyp_13888 : F.p = E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q F.X ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun k => E.ℛ.matrix_linear_exists_lem_470 F.s F.q₁ (F.CombinatoricsGraphNs270 k) := rfl
  have h1 : ∀ j, -((F.M : ℝ) + 1) * ε ≤ tensorLiouvilleDef_126 (F.coreArithmeticDef_926 j) F.p := by
    intro j
    rw [h_step_hyp_13888]
    have hb := convex_measure_le_lem_3684 (F.coreArithmeticDef_926 j) (E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q F.X) (core_arithmetic_prop_lem_1546 Finset.univ fun k => E.ℛ.matrix_linear_exists_lem_470 F.s F.q₁ (F.CombinatoricsGraphNs270 k))
    have ht := ConvexMeasureNs6.sum_le_lem_294 Finset.univ (fun k => E.ℛ.matrix_linear_exists_lem_470 F.s F.q₁ (F.CombinatoricsGraphNs270 k)) (F.coreArithmeticDef_926 j)
    have h0 : -ε ≤ tensorLiouvilleDef_126 (F.coreArithmeticDef_926 j) (E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q F.X) := hneg hfc h_step_hyp_53818 (hUc j) hUX
    have hs : ∑ _k : Fin F.M, (-ε) ≤ ∑ k : Fin F.M, tensorLiouvilleDef_126 (F.coreArithmeticDef_926 j) (E.ℛ.matrix_linear_exists_lem_470 F.s F.q₁ (F.CombinatoricsGraphNs270 k)) :=
      Finset.sum_le_sum fun k _ => hneg hfc matrix_eq_lem_1888 (hUc j) (h_step_hyp_25466 k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have h2 : -((F.M : ℝ) * ((F.M : ℝ) + 1)) * ε ≤ tensorLiouvilleDef_126 F.p F.C := by
    have ht := ConvexMeasureNs6.sum_le_lem_294 Finset.univ F.coreArithmeticDef_926 F.p
    have hl : ∀ l, -((F.M : ℝ) + 1) * ε ≤ tensorLiouvilleDef_126 F.p (F.coreArithmeticDef_926 l) := fun l => by rw [convex_measure_eq_lem_500]; exact h1 l
    have hs : ∑ _l : Fin F.M, (-((F.M : ℝ) + 1) * ε) ≤ ∑ l : Fin F.M, tensorLiouvilleDef_126 F.p (F.coreArithmeticDef_926 l) :=
      Finset.sum_le_sum fun l _ => hl l
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hC : core_arithmetic_prop_lem_1546 Finset.univ F.coreArithmeticDef_926 = F.C := rfl
    rw [hC] at ht
    linarith
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.convex_measure_le_lem_1730
  have hK : 0 ≤ (F.M : ℝ) * ((F.M : ℝ) + 1) * ε := by positivity
  have h3 : -((F.M : ℝ) * ((F.M : ℝ) + 1) * ε) ≤ tensorLiouvilleDef_126 F.p F.CoreArithmeticNs782 := by
    have abs_eq_lem_1044 : tensorLiouvilleDef_126 F.p F.CoreArithmeticNs782 = (((F.M : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * tensorLiouvilleDef_126 F.p F.C := by
      show tensorLiouvilleDef_126 F.p ((F.M : ℝ≥0)⁻¹ • F.C) = _
      rw [convex_measure_eq_lem_5064]
    rw [abs_eq_lem_1044]
    push_cast
    have matrix_linear_exists_lem_1318 : 0 ≤ (F.M : ℝ)⁻¹ := by positivity
    have core_arithmetic_eq_lem_1284 : (F.M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
    have h4 := mul_le_mul_of_nonneg_left h2 matrix_linear_exists_lem_1318
    have h5 := mul_le_of_le_one_left hK core_arithmetic_eq_lem_1284
    linarith
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have h_card_hyp_132 : (F.M : ℝ) * ((F.M : ℝ) + 1) ≤ 2 * E.Z ^ (2 * κ) := by
    have h_lt_hyp_1880 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ val_fld_588
    have core_arithmetic_eq_lem_23628 : (F.M : ℝ) + 1 ≤ 2 * E.Z ^ κ := by linarith
    calc (F.M : ℝ) * ((F.M : ℝ) + 1) ≤ E.Z ^ κ * (2 * E.Z ^ κ) :=
          mul_le_mul hM core_arithmetic_eq_lem_23628 (by positivity) (by positivity)
      _ = 2 * E.Z ^ (2 * κ) := by rw [two_mul κ, pow_add]; ring
  have h_eq_hyp_322 : 2 * E.Z ^ (2 * κ) * (E.Z ^ (k + 2 * κ + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hA : 0 < E.Z ^ (2 * κ) := by positivity
    have hB : 0 < E.Z ^ k := by positivity
    rw [show E.Z ^ (k + 2 * κ + 1) = E.Z ^ (2 * κ) * E.Z ^ k * E.Z by rw [pow_succ, pow_add]; ring]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have he : (E.Z ^ k)⁻¹ * (E.Z ^ (2 * κ) * E.Z ^ k * E.Z) = E.Z ^ (2 * κ) * E.Z := by
      field_simp
    rw [he]
    nlinarith
  have h_eq_hyp_6070 : (F.M : ℝ) * ((F.M : ℝ) + 1) * ε ≤ (E.Z ^ k)⁻¹ := by
    have h7 := mul_le_mul h_card_hyp_132 h_le_hyp_15358 hε0 (by positivity)
    linarith
  have h_step_hyp_47216 : ((F.M : ℝ) + 1) * ε ≤ (F.M : ℝ) * ((F.M : ℝ) + 1) * ε := by
    have h_dvd_hyp_98 : 0 ≤ ((F.M : ℝ) + 1) * ε := by positivity
    nlinarith
  refine ⟨fun j => ?_, by linarith⟩
  have := h1 j
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2194

end

module
public import Proofs.ArtinGalois.ArtinGaloisNs724ArtinGaloisStruct606
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.CoreArithmetic.FieldZmodEq1158
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq
public import Proofs.CoreArithmetic.ArtinGaloisNs1176AbsLe1490

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs724.ArtinGaloisNs1176
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs66

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sum_le_lem_1500 {E : SchemesCurvesNs564 L} {κ : Type} (s : Finset κ) (u : κ → E.w.W.M.F) :
    norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 s u) ≤ ∑ i ∈ s, norm_integral_eq_of_measurable_lem (u i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.combinatorics_graph_le_lem_520 _ _).trans (add_le_add le_rfl ih)

theorem abelian_heights_le_lem_606 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h : x ^ 2 ≤ 4 * t ^ 2) : x ≤ 2 * t := by
  nlinarith [sq_nonneg (x - 2 * t), sq_nonneg (x + 2 * t)]

theorem artin_galois_ne_lem_50 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r : ℕ) (F : ℕ → SchemesCurvesNs564.ArtinGaloisNs950 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.CoreArithmeticNs114 m r F → ∀ h_eq_hyp_8074 : ℕ, cF ≤ h_eq_hyp_8074 → ∀ (K : ArtinGaloisStruct606 E m r F h_eq_hyp_8074) (j : Fin 2),
      ∀ (A : towerBound → convexMeasureDef_696 E.w.D E.top), MatrixLinearNs1134 A →
      card_abs_prod_le_lem (fun ω => E.w.artinGaloisDef_1058 1 A ω ≠
        E.w.artinGaloisDef_1058 1 (convex_measure_eq_lem_1760 (K.g j) fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (K.G.M 0) (K.G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω)) ω) ≤ E.sc.τ / 4 →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (artinGaloisDef_1188 E.ℛ K.G K.C.convex_measure_ne_zero_lem_166)) (K.g j • (E.core_arithmetic_le_lem_14 (E.IsSubmoduleIffPred (F r)) (K.G.M 0) (fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (K.G.M 0) (K.G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω)))) - (E.Z ^ k)⁻¹ / 3 ≤
        tensorLiouvilleDef_126 (E.S.zmodZmodDef (artinGaloisDef_1188 E.ℛ K.G K.C.convex_measure_ne_zero_lem_166)) (E.core_arithmetic_le_lem_14 (E.IsSubmoduleIffPred (F r)) E.top A) := by
  intro k
  refine ⟨k + 8, 0, ?_⟩
  intro E hE m r F hm h_mem_hyp_2948 hmn hr h_lin_indep_hyp_70 hF h_eq_hyp_8074 _ K j A hA hpr
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < E.sc.T := by linarith
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have hcR : k + 8 ≤ E.matrixDef_284 := hE.1
  have hc1 : 1 ≤ E.matrixDef_284 := by omega
  have norm_le_lem_26 : 2 ≤ E.matrixDef_284 := by omega
  have hZT : E.Z ^ (k + 8) ≤ E.sc.T := hE.2.1
  have h_le_hyp_8046 : E.Z ≤ E.sc.T :=
    le_trans (le_self_pow₀ val_fld_588 (by omega)) hZT
  have he : E.sc.e ≤ (E.sc.T ^ (k + 8))⁻¹ :=
    E.exp_eventually_lem_18.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 hE.1))
  have hn : K.G.n = r := K.n_eq
  have core_arithmetic_le_lem_1142 : 0 < K.G.n := by omega
  have hrn : r ≤ K.G.n := hn.ge
  have core_arithmetic_prop_lem_2528 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (E.IsSubmoduleIffPred (F r)) := by
    rw [← K.prop_fld_2302 r hrn]; exact K.core_arithmetic_prop_of_prime_lem_8 r hrn
  have h_dvd_hyp_212 : ConvexMeasureNs1540 E.w E.sc m (K.G.M 0) := (K.adm 0 core_arithmetic_le_lem_1142).2
  have h_step_hyp_43328 : ConvexMeasureNs1540 E.w E.sc m E.top := K.M_eq ▸ h_dvd_hyp_212
  have h_le_hyp_6554 : MatrixLinearNs1134 (fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (K.G.M 0) (K.G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω)) :=
    AnalyticZeroFree.Field.CoreArithmeticNs3528.core_arithmetic_le_lem_5482 K.G (Nat.zero_le _)
  have val_fld_4958 := h_le_hyp_6554.convex_measure_eq_lem_1760 (K.g j)
  have matrix_linear_mem_of_ideal_lem_42 : K.g j • E.core_arithmetic_le_lem_14 (E.IsSubmoduleIffPred (F r)) (K.G.M 0) (fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (K.G.M 0) (K.G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω)) =
      E.core_arithmetic_le_lem_14 (E.IsSubmoduleIffPred (F r)) (K.G.M 0) (convex_measure_eq_lem_1760 (K.g j) fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (K.G.M 0) (K.G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω)) := by
    simp only [SchemesCurvesNs564.core_arithmetic_le_lem_14]
    rw [← ArtinDedekindLSeries.ConvexMeasureIncNs.convex_measure_eq_lem_1212 E.S, E.ℛ.eqv core_arithmetic_prop_lem_2528 h_dvd_hyp_212 (K.g j) _ h_le_hyp_6554]
  rw [matrix_linear_mem_of_ideal_lem_42]
  have h_step_hyp_12752 : card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 A o ≠
      E.w.artinGaloisDef_1058 1 (convex_measure_eq_lem_1760 (K.g j) fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (K.G.M 0) (K.G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω)) o) ≤ E.sc.τ / 2 := by
    linarith [E.sc.core_arithmetic_lt_lem_244]
  have hd := ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_le_lem_2136 E.ℛ hc1 core_arithmetic_prop_lem_2528 h_step_hyp_43328 h_dvd_hyp_212 hA val_fld_4958 h_step_hyp_12752
  have hδ : dist (E.core_arithmetic_le_lem_14 (E.IsSubmoduleIffPred (F r)) (K.G.M 0) (convex_measure_eq_lem_1760 (K.g j) fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (K.G.M 0) (K.G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω)))
      (E.core_arithmetic_le_lem_14 (E.IsSubmoduleIffPred (F r)) E.top A) ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [dist_comm]; exact (ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_606 E.S _ _).trans hd
  have key := core_arithmetic_le_lem_590 (x := E.S.zmodZmodDef (artinGaloisDef_1188 E.ℛ K.G K.C.convex_measure_ne_zero_lem_166)) hδ
  have h_le_hyp_10114 : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h1 : Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      (Nat.lt_pow_self (lt_of_lt_of_le (by norm_num) E.core_arithmetic_le_lem_6742)).le
    have h2 : ((E.P ^ Fintype.card E.w.D : ℕ) : ℝ) ≤ E.Z := by push_cast; exact E.pow_le
    exact le_trans (by exact_mod_cast h1) (h2.trans h_le_hyp_8046)
  have hsq : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ 2 * Fintype.card E.w.D * E.sc.T → x ≤ 2 * E.sc.T := by
    intro x hx h
    apply abelian_heights_le_lem_606 hx val_fld_2864.le
    nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_10114 val_fld_2864.le]
  have hny : norm_integral_eq_of_measurable_lem (E.core_arithmetic_le_lem_14 (E.IsSubmoduleIffPred (F r)) (K.G.M 0) (convex_measure_eq_lem_1760 (K.g j) fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (K.G.M 0) (K.G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω)))
      ≤ 2 * E.sc.T := by
    simp only [SchemesCurvesNs564.core_arithmetic_le_lem_14]
    rw [ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544]
    exact hsq _ dist_nonneg (ArtinDedekindLSeries.ArtinGaloisNs36.card_le_lem_448 E.ℛ hc1 norm_le_lem_26 core_arithmetic_prop_lem_2528 h_dvd_hyp_212 val_fld_4958)
  have h_step_hyp_59244 : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (artinGaloisDef_1188 E.ℛ K.G K.C.convex_measure_ne_zero_lem_166)) ≤ r * (2 * E.sc.T) := by
    rw [ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544]
    unfold artinGaloisDef_1188
    refine (sum_le_lem_1500 (E := E) _ _).trans ?_
    have : ∀ i ∈ Finset.range K.G.n, norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 (K.C.convex_measure_ne_zero_lem_166 (K.G.n - i)) (K.G.CoreArithmeticNs3984 i) (K.G.X i)) ≤ 2 * E.sc.T := by
      intro i hi
      have hi' : i < K.G.n := Finset.mem_range.1 hi
      exact hsq _ dist_nonneg (ArtinDedekindLSeries.ArtinGaloisNs36.card_le_lem_448 E.ℛ hc1 norm_le_lem_26 (K.core_arithmetic_prop_of_prime_lem_8 _ (Nat.sub_le _ _)) (K.adm i hi').1
        (AnalyticZeroFree.Field.CoreArithmeticNs3528.CoreArithmeticNs2550.core_arithmetic_lt_lem_724 K.G hi'))
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hn]
  have h_le_hyp_13692 : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  set t := E.sc.T with ht
  set u : ℝ := t ^ (k + 2) with hu
  have hu0 : 0 < u := by positivity
  have h_le_hyp_5428 : (r : ℝ) ≤ t ^ 3 := h_lin_indep_hyp_70.trans (pow_le_pow_left₀ (by linarith) h_le_hyp_8046 3)
  have matrix_linear_prop_lem_1010 : (1 : ℝ) ≤ t ^ 4 := one_le_pow₀ val_fld_5822
  have hδ1 : E.sc.e * t ^ 2 ≤ 1 / (u * t ^ 4) := by
    have : (t ^ (k + 8))⁻¹ * t ^ 2 = 1 / (u * t ^ 4) := by
      rw [hu, show k + 8 = (k + 2) + 4 + 2 by ring, pow_add, pow_add]
      first | (field_simp; ring) | field_simp
    rw [← this]; exact mul_le_mul_of_nonneg_right he (by positivity)
  have prop_fld_1244 : 0 ≤ E.sc.e * t ^ 2 := by have := E.sc.polynomial_rings_lt_lem_40; positivity
  have h_le_hyp_234 : E.sc.e * t ^ 2 ≤ t ^ 4 := by
    refine hδ1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ u := one_le_pow₀ val_fld_5822
    nlinarith [mul_le_mul matrix_linear_prop_lem_1010 (mul_le_mul this matrix_linear_prop_lem_1010 zero_le_one (by positivity)) (by norm_num) (by positivity)]
  have hsum : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (artinGaloisDef_1188 E.ℛ K.G K.C.convex_measure_ne_zero_lem_166)) +
      2 * norm_integral_eq_of_measurable_lem (E.core_arithmetic_le_lem_14 (E.IsSubmoduleIffPred (F r)) (K.G.M 0) (convex_measure_eq_lem_1760 (K.g j) fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (K.G.M 0) (K.G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω))) +
      E.sc.e * t ^ 2 ≤ 7 * t ^ 4 := by
    have h1 : (r : ℝ) * (2 * t) ≤ 2 * t ^ 4 := by
      nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_5428 (by positivity : (0 : ℝ) ≤ 2 * t)]
    have h2 : t ≤ t ^ 4 := le_self_pow₀ val_fld_5822 (by norm_num)
    linarith
  have hS0 : 0 ≤ norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (artinGaloisDef_1188 E.ℛ K.G K.C.convex_measure_ne_zero_lem_166)) +
      2 * norm_integral_eq_of_measurable_lem (E.core_arithmetic_le_lem_14 (E.IsSubmoduleIffPred (F r)) (K.G.M 0) (convex_measure_eq_lem_1760 (K.g j) fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (K.G.M 0) (K.G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω))) +
      E.sc.e * t ^ 2 := add_nonneg (add_nonneg dist_nonneg (mul_nonneg (by norm_num) dist_nonneg)) prop_fld_1244
  have hmul := mul_le_mul hδ1 hsum hS0 (by positivity)
  have h7 : 1 / (u * t ^ 4) * (7 * t ^ 4) = 7 / u := by
    first | (field_simp; ring) | field_simp
  have mvpoly_poly_tot_deg_le_lem_206 := hmul.trans h7.le
  have h_lt_hyp_1880 : 21 * E.Z ^ k ≤ u := by
    have h1 : E.Z ^ k ≤ t ^ k := pow_le_pow_left₀ (by linarith) h_le_hyp_8046 k
    have h2 : (21 : ℝ) ≤ t ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) h_le_hyp_13692 2
      linarith
    rw [hu, pow_add, mul_comm (21 : ℝ)]
    exact mul_le_mul h1 h2 (by norm_num) (by positivity)
  have hfin : 7 / u ≤ (E.Z ^ k)⁻¹ / 3 := by
    have hz : 0 < E.Z ^ k := by positivity
    rw [div_le_iff₀ hu0]
    calc (7 : ℝ) = (E.Z ^ k)⁻¹ / 3 * (21 * E.Z ^ k) := by first | (field_simp; ring) | field_simp
      _ ≤ (E.Z ^ k)⁻¹ / 3 * u := mul_le_mul_of_nonneg_left h_lt_hyp_1880 (by positivity)
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs724.ArtinGaloisNs1176

end

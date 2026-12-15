module

public import Proofs.ArtinGalois.ArtinGaloisNs2008ClosedAbsExists
public import Proofs.ArtinGalois.ArtinGaloisNs942MatrixLinearNs2588
public import Proofs.ConvexMeasure.ConvexMeasureNs6PolyTotDeg
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ArtinGalois.ConvexMeasureNs1894SumLt90
public import Proofs.ConvexMeasure.ArtinGaloisNs776ConvexMeasureLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.ArtinGaloisNs2008
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem core_arithmetic_eq_lem_14764 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs662) : MatrixLinearNs1134 fun ω (j : Fin F.S.r) => F.X.X' j ω :=
  MatrixLinearNs1134.computable_eq_lem_10 (F.X.matrix_linear_eq_of_zmod_lem_106 F.S.r le_rfl)

theorem artin_galois_eq_lem_7920 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs662) :
    MatrixLinearNs1134 fun ω (j : Fin F.S.r) => (MatrixLinearNs2588 F j ω, F.X.U ω j) := by
  have h := F.X.matrix_linear_eq_of_zmod_lem_106 F.S.r le_rfl
  let e : ((i : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → convexMeasureDef_696 E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred) ≃
      ((j : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N j) × convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → convexMeasureDef_696 E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => (fun j => (p.1 j - Local2.CoreArithmeticNs3248.zmodDef_106 (F.S.N j) (p.2.2 j), p.2.2 j), p.2.1)
      invFun := fun q => (fun j => (q.1 j).1 + Local2.CoreArithmeticNs3248.zmodDef_106 (F.S.N j) (q.1 j).2, q.2,
        fun j => (q.1 j).2)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        refine Prod.ext (funext fun j => ?_) rfl
        simp }
  have h2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (j : Fin F.S.r) => (MatrixLinearNs2588 F j ω, F.X.U ω j))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h e
  exact MatrixLinearNs1134.computable_eq_lem_10 h2

theorem nat_deg_exists_lem_2 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs662,
    -(E.Z ^ k)⁻¹ ≤ tensorLiouvilleDef_126 (u₀ F) (IsClosedAbsExistsPred2 F) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs764.ConvexMeasureNs1894.artin_galois_le_lem_3332 (L := L) (k + 2)
  refine ⟨max c₀ 3, fun E hE F => ?_⟩
  have h_step_hyp_40588 : E.ConvexMeasureSitesNs2 c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.matrixDef_284 := (le_max_right _ _).trans hE.1
  have hc1 : 1 ≤ E.matrixDef_284 := le_trans (by norm_num) hcR
  have hr := F.r_eq
  have IsConvexMeasureExistsPred82 := E.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) IsConvexMeasureExistsPred82
  have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos val_fld_588
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.artin_galois_le_lem_1846]
  have h_ne_zero_hyp_1696 : 0 < E.g.β := E.g.val_fld_5168
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [SchemesCurvesNs564.A, Real.coe_toNNReal _ (mul_nonneg h_ne_zero_hyp_1696.le h_diff_hyp.le)]
  have h_ne_zero_hyp_1368 : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hm1 : 1 ≤ F.m' := F.prop_fld_1336.trans F.combinatorics_graph_le_lem_680
  have h_step_hyp_36928 : ∀ j, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.prop_fld_2122, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, ArtinGaloisNs1214.ArtinGaloisNs776.convex_measure_le_lem_2688 F j⟩
  have h_step_hyp_14174 : ∀ i : Fin F.S.r, ConvexMeasureNs1540 E.w E.sc F.m' (F.S.N i) := fun i => F.adm i (by have := i.isLt; omega)
  have hUX' : ∀ i : Fin F.S.r, MatrixLinearNs1134 (F.X.X' i) := fun i => (convex_measure_iff_lem_316.1 (core_arithmetic_eq_lem_14764 F)).1 i
  have h_card_le_hyp_42 : ∀ j : Fin F.S.r, MatrixLinearNs1134 (MatrixLinearNs2588 F j) := fun j => MatrixLinearNs1134.computable_eq_lem_10 ((convex_measure_iff_lem_316.1 (artin_galois_eq_lem_7920 F)).1 j)
  have h_mem_hyp_2262 : ∀ j : Fin F.S.r, H (MatrixLinearNs2588 F j) ≤ E.sc.T ^ 2 := by
    intro j
    rw [(h_card_le_hyp_42 j).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have h1 := (h_step_hyp_14174 j).2
    have h2 : E.sc.T ≤ E.sc.T ^ 2 := le_self_pow₀ val_fld_5822 (by norm_num)
    linarith
  have he0 : 0 < E.sc.e := E.sc.polynomial_rings_lt_lem_40
  have polynomial_rings_eq_lem_1442 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by positivity
  have h_step_hyp_18170 : ∀ i j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤
      tensorLiouvilleDef_126 (E.ℛ.matrix_linear_exists_lem_470 (F.e i) (F.S.N i) (F.X.X' i)) (IsMvpolyPolyIdealEqZeroPred12 E.w.W (MatrixLinearNs2588 F j)) := fun i j =>
    ArtinDedekindLSeries.ArtinGaloisNs36.convex_measure_le_of_zmod_lem_148 E.ℛ hc1 (h_step_hyp_36928 i) (h_step_hyp_14174 i) (hUX' i) (h_card_le_hyp_42 j).1 (h_mem_hyp_2262 j)
  have artin_galois_le_lem_3434 : ∀ j : Fin F.S.r, -((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ tensorLiouvilleDef_126 (u₀ F) (IsMvpolyPolyIdealEqZeroPred12 E.w.W (MatrixLinearNs2588 F j)) := by
    intro j
    unfold u₀ SchemesCurvesNs564.artinGaloisDef_332
    rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_500]
    refine le_trans ?_ (ArtinDedekindLSeries.SchemesCurvesNs564.ConvexMeasureNs6.sum_le_lem_294 Finset.univ _ _)
    calc -((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)) = ∑ _i : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => by rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_500]; exact h_step_hyp_18170 i j
  have polynomial_rings_eq_lem_774 : 0 ≤ (F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2) := by positivity
  have h_eq_hyp_2368 : -((F.S.r : ℝ) * (E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)))) ≤
      tensorLiouvilleDef_126 (u₀ F) (artinGaloisDef_930 F) := by
    unfold artinGaloisDef_930
    refine le_trans ?_ (ArtinDedekindLSeries.SchemesCurvesNs564.ConvexMeasureNs6.sum_le_lem_294 Finset.univ _ _)
    simp only [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_5064]
    have h_abs_hyp_36 : ∀ j : Fin F.S.r, -(E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2))) ≤
        ((F.σ j).toNNReal : ℝ) * tensorLiouvilleDef_126 (u₀ F) (IsMvpolyPolyIdealEqZeroPred12 E.w.W (MatrixLinearNs2588 F j)) := by
      intro j
      have hs0 : (0 : ℝ) ≤ (F.σ j).toNNReal := NNReal.coe_nonneg _
      have hs1 : ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
        rw [Real.coe_toNNReal']
        exact max_le (F.prop_fld_866 j) (by positivity)
      have p1 := mul_le_mul_of_nonneg_left (artin_galois_le_lem_3434 j) hs0
      have p2 := mul_le_mul_of_nonneg_right hs1 polynomial_rings_eq_lem_774
      linarith
    calc _ = ∑ _j : Fin F.S.r, -(E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun j _ => h_abs_hyp_36 j
  have h_lin_indep_hyp_70 : (F.S.r : ℝ) ≤ E.Z := by
    rw [hr]; exact le_trans (by exact_mod_cast F.r_le) F.prop_fld_1690
  have h_ideal_eq_hyp_18 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := hc₀ E h_step_hyp_40588
  unfold IsClosedAbsExistsPred2
  rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_5064, NNReal.coe_inv]
  have h1 := mul_le_mul_of_nonneg_left h_eq_hyp_2368 (inv_nonneg.mpr h_ne_zero_hyp_1368.le)
  have coeff_ne_zero_of_val_lem : E.g.β * E.Z ≠ 0 := by positivity
  have e1 : (E.A : ℝ)⁻¹ * -((F.S.r : ℝ) * (E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)))) =
      -((F.S.r : ℝ) ^ 2 * (E.sc.e * E.sc.T ^ 2)) := by
    rw [hA]; field_simp
  have norm_le_lem_480 : (F.S.r : ℝ) ^ 2 ≤ E.Z ^ 2 := pow_le_pow_left₀ (by positivity) h_lin_indep_hyp_70 2
  have h2 : (F.S.r : ℝ) ^ 2 * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ 2 * (E.Z ^ (k + 2))⁻¹ :=
    mul_le_mul norm_le_lem_480 h_ideal_eq_hyp_18 polynomial_rings_eq_lem_1442 (by positivity)
  have e2 : E.Z ^ 2 * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ := by
    rw [pow_add]; field_simp
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.ArtinGaloisNs2008

end

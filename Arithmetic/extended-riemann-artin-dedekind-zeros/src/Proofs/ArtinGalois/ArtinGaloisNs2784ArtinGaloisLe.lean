module

public import Proofs.ArtinGalois.ArtinGaloisNs942MatrixLinearNs2588
public import Proofs.ConvexMeasure.ConvexMeasureNs6PolyTotDeg
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ArtinGalois.ConvexMeasureNs1894SumLt90
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.ArtinGaloisNs2784
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_3036 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs662, E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) →
      -(E.g.β * (E.Z ^ k)⁻¹) ≤ tensorLiouvilleDef_126 F.B (ArtinGaloisNs942.artinGaloisDef_552 F) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs764.ConvexMeasureNs1894.artin_galois_le_lem_3332 (L := L) (k + 2)
  refine ⟨0, max c₀ 3, fun E hE F _ => ?_⟩
  have h_step_hyp_40588 : E.ConvexMeasureSitesNs2 c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.matrixDef_284 := (le_max_right _ _).trans hE.1
  have IsConvexMeasureExistsPred82 := E.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) IsConvexMeasureExistsPred82
  have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos val_fld_588
  have hZT : E.Z ^ 3 ≤ E.sc.T := (pow_le_pow_right₀ val_fld_588 (le_max_right c₀ 3)).trans hE.2.1
  have h_ne_zero_hyp_1696 : 0 < E.g.β := E.g.val_fld_5168
  have h_step_hyp_61424 : MatrixLinearNs1134 (F.X.X 0) := by
    have h := F.X.matrix_linear_eq_of_zmod_lem_106 0 (Nat.zero_le _)
    let g : ((i : Fin 0) → convexMeasureDef_696 E.w.D (F.S.N i)) ×
        ((i : Fin (F.S.r + 1 - 0)) → convexMeasureDef_696 E.w.D (F.S.N (0 + (i : ℕ)))) × (Fin F.S.r → convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred) →+
        convexMeasureDef_696 E.w.D (F.S.N 0) :=
      (Pi.evalAddMonoidHom (fun i : Fin (F.S.r + 1 - 0) => convexMeasureDef_696 E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
    have hg : Function.Surjective g := fun y =>
      ⟨(0, Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => convexMeasureDef_696 E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y, 0),
        by
          show Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => convexMeasureDef_696 E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y ⟨0, by omega⟩ = y
          exact Pi.single_eq_same _ _⟩
    exact MatrixLinearNs1134.comp h (convex_measure_prop_of_surj_lem_8 g hg)
  have hU : ∀ j : Fin F.S.r, MatrixLinearNs1134 (fun ω => F.X.U ω j) := by
    intro j
    let f : convexMeasureDef_696 E.w.D F.S.Ω × convexMeasureDef_696 E.w.D F.S.cardSumZmodDef × ((j : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred) →+ convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred :=
      (Pi.evalAddMonoidHom (fun _ : Fin F.S.r => convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred) j).comp
        ((AddMonoidHom.snd _ _).comp ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)))
    have hf : Function.Surjective f := fun y => ⟨(0, 0, 0, fun _ => y), rfl⟩
    exact MatrixLinearNs1134.comp F.X.deriv_norm_eventually_lem (convex_measure_prop_of_surj_lem_8 f hf)
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast le_trans (by norm_num) E.core_arithmetic_le_lem_6742
  have h_eq_hyp_7458 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have h_log_card_le_hyp_24 : Real.log E.Z ≤ E.Z - 1 := Real.log_le_sub_one_of_pos h_diff_hyp
  have h_step_hyp_43338 : (F.S.IsDetNormEqPred : ℝ) ≤ (E.top : ℝ) := by
    have h1 : F.S.IsDetNormEqPred ≤ F.S.N F.r :=
      le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))) F.core_arithmetic_le_lem_1444
    have h2 : F.S.N F.r ≤ E.top := by
      rcases (F.side F.r le_rfl).2.2 with h | h
      · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) h
      · exact h.le
    exact_mod_cast h1.trans h2
  have h_log_card_le_hyp_10 : (Fintype.card E.w.D : ℝ) * Real.log F.S.IsDetNormEqPred ≤ E.Z ^ 6 := by
    have h_lt_hyp_1226 : (0 : ℝ) < F.S.IsDetNormEqPred := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have htop : Real.log (E.top : ℝ) = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
      rw [SchemesCurvesNs564.top, Nat.cast_pow, Real.log_pow]
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hl : Real.log F.S.IsDetNormEqPred ≤ Real.log (E.top : ℝ) := Real.log_le_log h_lt_hyp_1226 h_step_hyp_43338
    have hD0 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    have h_le_hyp_7330 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
    calc (Fintype.card E.w.D : ℝ) * Real.log F.S.IsDetNormEqPred
        ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left hl hD0
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
      _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z :=
          mul_le_mul hceil h_eq_hyp_7458 (mul_nonneg hD0 h_le_hyp_7330) (by positivity)
      _ ≤ (E.Z ^ 5 + 1) * (E.Z - 1) := mul_le_mul_of_nonneg_left h_log_card_le_hyp_24 (by positivity)
      _ ≤ E.Z ^ 6 := by
          have h5 : E.Z ≤ E.Z ^ 5 := le_self_pow₀ val_fld_588 (by norm_num)
          have e : (E.Z ^ 5 + 1) * (E.Z - 1) = E.Z ^ 6 - E.Z ^ 5 + E.Z - 1 := by ring
          rw [e]; linarith
  have h_le_hyp_13082 : E.Z ^ 6 ≤ E.sc.T ^ 2 := by
    have e : E.Z ^ 6 = (E.Z ^ 3) ^ 2 := by ring
    rw [e]; exact pow_le_pow_left₀ (pow_nonneg h_diff_hyp.le 3) hZT 2
  have hc1 : 1 ≤ E.matrixDef_284 := le_trans (by omega) hcR
  have h_step_hyp_36928 : ArtinDedekindLSeries.ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m (E.convex_measure_ne_zero_lem_166 F.v) :=
    ⟨F.artin_galois_le_lem_3760.1, F.artin_galois_le_lem_3760.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, F.artin_galois_le_lem_3760.2.2.2.1⟩
  have hip : ∀ j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤ tensorLiouvilleDef_126 F.B (IsMvpolyPolyIdealEqZeroPred12 E.w.W (fun ω => F.X.U ω j)) := by
    intro j
    have h_le_hyp_1604 : H (fun ω => F.X.U ω j) ≤ E.sc.T ^ 2 := by
      rw [(hU j).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      linarith
    exact ArtinDedekindLSeries.ArtinGaloisNs36.convex_measure_le_of_zmod_lem_148 E.ℛ hc1 h_step_hyp_36928 F.artin_galois_le_lem_3760.2.2.2.2 h_step_hyp_61424 (hU j).1 h_le_hyp_1604
  have h_ideal_eq_hyp_18 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := hc₀ E h_step_hyp_40588
  have hy0 : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have h_abs_hyp_36 : ∀ j : Fin F.S.r, -(E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) ≤
      ((F.σ j).toNNReal : ℝ) * tensorLiouvilleDef_126 F.B (IsMvpolyPolyIdealEqZeroPred12 E.w.W (fun ω => F.X.U ω j)) := by
    intro j
    have hs0 : (0 : ℝ) ≤ (F.σ j).toNNReal := NNReal.coe_nonneg _
    have hs1 : ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
      rw [Real.coe_toNNReal']
      exact max_le (F.prop_fld_866 j) (by positivity)
    have hi := hip j
    have p1 := mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ tensorLiouvilleDef_126 F.B (IsMvpolyPolyIdealEqZeroPred12 E.w.W (fun ω => F.X.U ω j)) + E.sc.e * E.sc.T ^ 2)
    have p2 := mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ - E.sc.e * E.sc.T ^ 2)
    have core_arithmetic_ne_zero_lem_70 := mul_nonneg (by linarith : (0 : ℝ) ≤ E.g.β * E.Z - (F.σ j).toNNReal) hy0
    nlinarith
  unfold ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.artinGaloisDef_552
  refine le_trans ?_ (ArtinDedekindLSeries.SchemesCurvesNs564.ConvexMeasureNs6.sum_le_lem_294 Finset.univ _ F.B)
  simp only [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_5064]
  have hr : (F.S.r : ℝ) ≤ E.Z := by
    rw [F.r_eq]
    exact le_trans (by exact_mod_cast F.r_le) F.prop_fld_1690
  have hq : 0 ≤ E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ := by positivity
  have e1 : E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * E.Z = E.g.β * (E.Z ^ k)⁻¹ := by
    rw [pow_add]
    field_simp
    try ring
  have hqr := mul_le_mul_of_nonneg_left hr hq
  calc -(E.g.β * (E.Z ^ k)⁻¹) ≤ ∑ _j : Fin F.S.r, -(E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg, neg_le_neg_iff]
        calc (F.S.r : ℝ) * (E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹)
            = E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * F.S.r := mul_comm _ _
          _ ≤ E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * E.Z := hqr
          _ = E.g.β * (E.Z ^ k)⁻¹ := e1
    _ ≤ _ := Finset.sum_le_sum fun j _ => h_abs_hyp_36 j

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.ArtinGaloisNs2784

end

module

public import Proofs.ArtinGalois.ArtinGaloisNs2008ClosedAbsExists
public import Proofs.ConvexMeasure.ConvexMeasureNs6PolyTotDeg
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ArtinGalois.ConvexMeasureNs1894SumLt90
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.ArtinGaloisNs428
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : SchemesCurvesNs564 L}

theorem artin_galois_eq_lem_1316 (F : E.ArtinGaloisNs662) : MatrixLinearNs1134 fun ω (j : Fin F.S.r) => (MatrixLinearNs2588 F j ω, F.X.U ω j) := by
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

theorem artin_galois_le_lem_1732 (F : E.ArtinGaloisNs662) (j : Fin F.S.r) : MatrixLinearNs1134 (MatrixLinearNs2588 F j) ∧ H (MatrixLinearNs2588 F j) ≤ E.sc.T ^ 2 := by
  have h_card_le_hyp_42 : MatrixLinearNs1134 (MatrixLinearNs2588 F j) := by
    let g : ((i : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N i) × convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred) →+ convexMeasureDef_696 E.w.D (F.S.N j) :=
      (AddMonoidHom.fst _ _).comp
        (Pi.evalAddMonoidHom (fun i : Fin F.S.r => convexMeasureDef_696 E.w.D (F.S.N i) × convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred) j)
    have hg : Function.Surjective g := fun y =>
      ⟨Pi.single (M := fun i : Fin F.S.r => convexMeasureDef_696 E.w.D (F.S.N i) × convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred) j (y, 0), by
        show (Pi.single (M := fun i : Fin F.S.r => convexMeasureDef_696 E.w.D (F.S.N i) × convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred) j (y, 0) j).1 = y
        rw [Pi.single_eq_same]⟩
    exact MatrixLinearNs1134.comp (artin_galois_eq_lem_1316 F) (convex_measure_prop_of_surj_lem_8 g hg)
  refine ⟨h_card_le_hyp_42, ?_⟩
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have h_step_hyp_14174 : ConvexMeasureNs1540 E.w E.sc F.m' (F.S.N j) := F.adm j (by have h1 := j.isLt; have h2 := F.r_eq; omega)
  rw [MatrixLinearNs1134.H h_card_le_hyp_42]
  have hcard : Real.log (Fintype.card (convexMeasureDef_696 E.w.D (F.S.N j))) =
      (Fintype.card E.w.D : ℝ) * Real.log (F.S.N j) := by
    have : (Fintype.card (convexMeasureDef_696 E.w.D (F.S.N j)) : ℝ) = ((F.S.N j : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      simp [convexMeasureDef_696, Fintype.card_pi, ZMod.card]
    rw [this, Real.log_pow]
  rw [hcard]
  exact h_step_hyp_14174.2.trans (le_self_pow₀ val_fld_5822 (by norm_num))

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.ArtinGaloisNs428

namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.ArtinGaloisNs2008
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem MatrixLinearNs108 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs662,
    -(E.g.β * (E.Z ^ k)⁻¹) ≤ (E.A : ℝ) * tensorLiouvilleDef_126 F.B (IsClosedAbsExistsPred2 F) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs764.ConvexMeasureNs1894.artin_galois_le_lem_3332 (L := L) (k + 2)
  refine ⟨max c₀ 3, fun E hE F => ?_⟩
  have h_step_hyp_40588 : E.ConvexMeasureSitesNs2 c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.matrixDef_284 := (le_max_right _ _).trans hE.1
  have IsConvexMeasureExistsPred82 := E.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) IsConvexMeasureExistsPred82
  have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos val_fld_588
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
  have hc1 : 1 ≤ E.matrixDef_284 := le_trans (by omega) hcR
  have h_step_hyp_36928 : ArtinDedekindLSeries.ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m (E.convex_measure_ne_zero_lem_166 F.v) :=
    ⟨F.artin_galois_le_lem_3760.1, F.artin_galois_le_lem_3760.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, F.artin_galois_le_lem_3760.2.2.2.1⟩
  have hip : ∀ j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤ tensorLiouvilleDef_126 F.B (IsMvpolyPolyIdealEqZeroPred12 E.w.W (ArtinGaloisNs942.MatrixLinearNs2588 F j)) := fun j =>
    ArtinDedekindLSeries.ArtinGaloisNs36.convex_measure_le_of_zmod_lem_148 E.ℛ hc1 h_step_hyp_36928 F.artin_galois_le_lem_3760.2.2.2.2 h_step_hyp_61424 (ArtinGaloisNs428.artin_galois_le_lem_1732 F j).1.1
      (ArtinGaloisNs428.artin_galois_le_lem_1732 F j).2
  have h_ideal_eq_hyp_18 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := hc₀ E h_step_hyp_40588
  have hy0 : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have h_abs_hyp_36 : ∀ j : Fin F.S.r, -(E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) ≤
      ((F.σ j).toNNReal : ℝ) * tensorLiouvilleDef_126 F.B (IsMvpolyPolyIdealEqZeroPred12 E.w.W (ArtinGaloisNs942.MatrixLinearNs2588 F j)) := by
    intro j
    have hs0 : (0 : ℝ) ≤ (F.σ j).toNNReal := NNReal.coe_nonneg _
    have hs1 : ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
      rw [Real.coe_toNNReal']
      exact max_le (F.prop_fld_866 j) (by positivity)
    have hi := hip j
    have p1 := mul_nonneg hs0
      (by linarith : (0 : ℝ) ≤ tensorLiouvilleDef_126 F.B (IsMvpolyPolyIdealEqZeroPred12 E.w.W (ArtinGaloisNs942.MatrixLinearNs2588 F j)) + E.sc.e * E.sc.T ^ 2)
    have p2 := mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ - E.sc.e * E.sc.T ^ 2)
    have core_arithmetic_ne_zero_lem_70 := mul_nonneg (by linarith : (0 : ℝ) ≤ E.g.β * E.Z - (F.σ j).toNNReal) hy0
    nlinarith
  have hsum : -(E.g.β * (E.Z ^ k)⁻¹) ≤ tensorLiouvilleDef_126 F.B (ArtinGaloisNs942.artinGaloisDef_930 F) := by
    unfold ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.artinGaloisDef_930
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
  have h_ne_zero_hyp_1368 : (E.A : ℝ) ≠ 0 := by exact_mod_cast artin_galois_ne_zero_lem_96 E
  rw [IsClosedAbsExistsPred2]
  simp only [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_5064, NNReal.coe_inv]
  rw [← mul_assoc, mul_inv_cancel₀ h_ne_zero_hyp_1368, one_mul]
  exact hsum

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.ArtinGaloisNs2008

end

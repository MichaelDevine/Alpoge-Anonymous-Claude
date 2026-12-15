module

public import Proofs.ArtinGalois.ArtinGaloisNs2008ClosedAbsExists
public import Proofs.ArtinGalois.ArtinGaloisNs1798ArtinGalois1514
public import Proofs.ArtinGalois.ArtinGaloisNs1798ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs1798SumLe1500
public import Proofs.ArtinGalois.SchemesCurvesNs564LogCardLePart3
public import Proofs.CoreArithmetic.CoreArithmeticNs3248CoreArithmeticLt
public import Proofs.ConvexMeasure.ArtinGaloisNs776ConvexMeasureLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.ArtinGaloisNs2008
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem artin_galois_eq_lem_7200 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs662) (j : Fin F.S.r) : E.SchemesCurvesNs40 F.m' F.r (F.S.N j) := by
  have hj := j.isLt
  have hr := F.r_eq
  have hP0 : 0 < E.P := Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero
  have h_le_hyp_11730 : 1 ≤ E.Υ := Nat.one_le_pow _ _ hP0
  have h_le_hyp_11368 : (1 : ℝ) ≤ E.sc.Y := by
    obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := E.sc.ω.artin_galois_eq_of_sum_lem_26
      rw [h, Finset.sum_empty] at this
      norm_num at this
    have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast E.sc.ω.prop_fld_2172 P hP
    linarith [(E.sc.computable_exists_lem_38 P hP).2]
  have log_le_fld_16 : F.S.N F.r ≤ F.S.N j := by
    unfold Local2.CoreArithmeticNs3248.CoreArithmeticNs3722.N
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by rw [F.matrix_linear_eq_lem_6592]; exact hP0) ?_)
    have : F.S.r - F.r ≤ F.S.r - (j : ℕ) := by omega
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _
  have hU := F.core_arithmetic_le_lem_1444
  have h_eq_hyp_2054 := F.combinatorics_graph_le_lem_2790
  have h_prod_le_hyp_18 : (1 : ℝ) ≤ (E.P : ℝ) ^ F.r := one_le_pow₀ (by exact_mod_cast hP0)
  have h_log_le_hyp_598 : (1 : ℝ) ≤ E.sc.Y ^ F.m' := one_le_pow₀ h_le_hyp_11368
  have h_step_hyp_57772 : (0 : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by positivity
  have h_step_hyp_43338 : (F.S.IsDetNormEqPred : ℝ) ≤ F.S.N j := by
    have h1 : F.S.IsDetNormEqPred ≤ E.Υ * F.S.IsDetNormEqPred := Nat.le_mul_of_pos_left _ h_le_hyp_11730
    exact_mod_cast h1.trans (hU.trans log_le_fld_16)
  have h_eq_hyp_6070 : E.sc.Y ^ F.m' * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 ≤ F.S.N j := h_eq_hyp_2054.trans h_step_hyp_43338
  refine ⟨?_, ?_, (F.side j (by omega)).2.2⟩
  · calc E.sc.Y ^ F.m' * (E.Υ : ℝ) ^ 2 = E.sc.Y ^ F.m' * 1 * (E.Υ : ℝ) ^ 2 := by ring
      _ ≤ E.sc.Y ^ F.m' * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_prod_le_hyp_18 (by linarith)) h_step_hyp_57772
      _ ≤ F.S.N j := h_eq_hyp_6070
  · have : ((E.P ^ F.r * E.Υ ^ 2 : ℕ) : ℝ) ≤ F.S.N j := by
      push_cast
      calc (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 = 1 * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by ring
        _ ≤ E.sc.Y ^ F.m' * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_log_le_hyp_598 (by positivity)) h_step_hyp_57772
        _ ≤ F.S.N j := h_eq_hyp_6070
    exact_mod_cast this

theorem matrix_linear_eq_zero_lem_1342 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs662,
    E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) → tensorLiouvilleDef_126 (E.S.zmodZmodDef (u₀ F)) (E.S.zmodZmodDef (IsClosedAbsExistsPred2 F)) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨κ, convexMeasureDef_830, hT⟩ := ArtinGaloisNs1798.artin_galois_le_lem_2202 (L := L)
  obtain ⟨k₁, h_mem_hyp_3274, hO⟩ := card_le_lem_1156 (L := L) (κ + 1) k
  obtain ⟨matrixDef_284, hR⟩ := ArtinGaloisNs1798.artin_galois_prop_lem_1514 (L := L) hH k₁
  obtain ⟨cH, h_has_deriv_hyp_6⟩ := ArtinGaloisNs1798.artin_galois_ne_lem_14 (L := L)
  refine ⟨0, max (max convexMeasureDef_830 h_mem_hyp_3274) (max matrixDef_284 cH), fun E hE F _ => ?_⟩
  have h_le_hyp_7238 : E.ConvexMeasureSitesNs2 convexMeasureDef_830 := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_hyp_38904 : E.ConvexMeasureSitesNs2 h_mem_hyp_3274 := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_le_hyp_1800 : E.ConvexMeasureSitesNs2 matrixDef_284 := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_log_le_hyp_294 : E.ConvexMeasureSitesNs2 cH := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨hTi, hN, h_step_hyp_43650⟩ := hT E h_le_hyp_7238 F
  obtain ⟨Ê, h_step_hyp_53956, h_step_hyp_59994⟩ := h_has_deriv_hyp_6 E h_log_le_hyp_294 F
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith [E.prop_fld_1142]
  have h_le_hyp_5156 : (F.m' : ℝ) ≤ E.Z := F.prop_fld_1690
  have h_lin_indep_hyp_70 : (F.r : ℝ) ≤ E.Z := le_trans (by exact_mod_cast F.r_le) h_le_hyp_5156
  have hcard : (Fintype.card (Fin F.S.r) : ℝ) ≤ E.Z ^ (κ + 1) := by
    rw [Fintype.card_fin, F.r_eq]
    exact h_lin_indep_hyp_70.trans (le_self_pow₀ val_fld_588 (Nat.succ_ne_zero κ))
  have h_le_hyp_5428 : (F.r : ℝ) ≤ E.Z ^ 3 := h_lin_indep_hyp_70.trans (le_self_pow₀ val_fld_588 (by norm_num))
  have hN' : norm_integral_eq_of_measurable_lem (IsClosedAbsExistsPred2 F) ≤ E.Z ^ (κ + 1) := hN.trans (pow_le_pow_right₀ val_fld_588 (Nat.le_succ κ))
  have h_step_hyp_23190 : ∀ j : Fin F.S.r, E.ArtinGaloisNs1154 F.m' (F.e j) (F.S.N j) := fun j =>
    ⟨le_trans F.prop_fld_1336 F.combinatorics_graph_le_lem_680, F.prop_fld_2122, h_le_hyp_5156, ArtinGaloisNs1214.ArtinGaloisNs776.convex_measure_le_lem_2688 F j,
      F.adm j (by have := j.isLt; have := F.r_eq; omega)⟩
  have matrix_eq_zero_lem_168 : E.IsArtinGaloisPropPred54 (fun j : Fin F.S.r => F.X.X' j) := MatrixLinearNs1134.computable_eq_lem_10 (F.X.matrix_linear_eq_of_zmod_lem_106 F.S.r le_rfl)
  exact hO E h_step_hyp_38904 F.m' F.r (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j) (fun j => F.X.X' j) Ê
    (fun ω (j : Fin F.S.r) => MatrixLinearNs2588 F j ω) (IsClosedAbsExistsPred2 F) hcard h_le_hyp_5156 h_le_hyp_5428 h_step_hyp_23190 (fun j => hR E h_le_hyp_1800 F j) (artin_galois_eq_lem_7200 F) matrix_eq_zero_lem_168 h_step_hyp_53956 h_step_hyp_59994
    hTi hN' h_step_hyp_43650

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.ArtinGaloisNs2008

end

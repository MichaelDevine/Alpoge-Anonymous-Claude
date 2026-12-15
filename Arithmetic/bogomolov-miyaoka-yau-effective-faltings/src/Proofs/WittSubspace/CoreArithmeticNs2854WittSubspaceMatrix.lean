import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticEq

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

namespace WittSubspaceNs660

variable {p : ℕ} [Fact p.Prime]

theorem witt_subspace_prop_of_matrix_inj_lem_6 {𝒜 σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : WittSubspaceNs46 p) {M : Matrix σ 𝒜 (WittSubspaceNs46 p)} (hM : IsFrame M) :
    IsFrame (matrixMatrixDef_234 top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold IsFrame at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → MatrixLinearNs370.AlgClosureLoc6 p := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrixMatrixDef_234, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum, apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

theorem matrix_eq_lem_696 {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ] (f : R →+* WittSubspaceNs46 p)
    (top bot : B → σ) (c : R) (w : σ → 𝒜 → R) :
    (Matrix.of fun α l => f (coreArithmeticDef_198 top bot (fun _ => c) w α l)) =
      matrixMatrixDef_234 top bot (f c) (Matrix.of fun α l => f (w α l)) := by
  ext α l
  simp [coreArithmeticDef_198, matrixMatrixDef_234, map_add, map_sum, apply_ite f, map_mul]

end WittSubspaceNs660

theorem matrix_eq_lem_1924 : IsCoreArithmeticEqPred988 := by
  intro h_step_hyp_55342 h_step_hyp_44320 h_step_hyp_24732 A n S 𝒜 σ _ _ _ _ B _ Z w a top bot k R H N z C s e p m X T μ hinj hint hμ hsN hH hX hT hrep
  refine (h_step_hyp_55342 S).mono ((h_step_hyp_55342 S).and hrep (h_step_hyp_24732 S C s X T hsN hH hX hT)) le_rfl ?_
  rintro P hP ⟨⟨hfr, core_arithmetic_eq_lem_15176⟩, h_step_hyp_59154, hunit, h_step_hyp_26672⟩
  have h_step_hyp_44838 : IsFrame (matrixMatrixDef_234 top bot (P.2 s) (Matrix.of fun α l => P.2 (w α l))) :=
    WittSubspaceNs660.witt_subspace_prop_of_matrix_inj_lem_6 hinj _ hfr
  have h_sum_eq_hyp_18 : ConvexMeasureNs2250 P (coreArithmeticDef_198 top bot (fun _ => s) w) := by
    unfold ConvexMeasureNs2250
    rw [WittSubspaceNs660.matrix_eq_lem_696]
    exact h_step_hyp_44838
  refine ⟨h_sum_eq_hyp_18, fun E hE => ?_⟩
  have hU := hE.1
  have cont := S.cont P hP
  set M : Matrix σ 𝒜 (WittSubspaceNs46 P.1) := Matrix.of fun α l => P.2 (w α l) with hM
  set y : Fin k → (A.tensor_liouville_le_lem_2 P).M.F := fun v => S.ξ P.1 E (matrixMatrixDef_234 top bot ((N v : ℤ) : WittSubspaceNs46 P.1) M) a with h_step_hyp_61354
  set Y := S.ξ P.1 E (matrixMatrixDef_234 top bot (P.2 s) M) a with h_step_hyp_30266
  have hy : ∀ v, S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => (N v : A.CoreArithmeticNs16)) w) a P E = y v := fun v => by
    simp only [h_step_hyp_61354, CoreArithmeticNs106.IsConvexMeasureExistsPred2, WittSubspaceNs660.matrix_eq_lem_696, map_intCast, hM]
  have hY : S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => s) w) a P E = Y := by
    simp only [h_step_hyp_30266, CoreArithmeticNs106.IsConvexMeasureExistsPred2, WittSubspaceNs660.matrix_eq_lem_696, hM]
  have h_step_hyp_15586 : S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => s) w) ((k : ℝ≥0) • a) P E = (k : ℝ≥0) • Y := by
    simp only [h_step_hyp_30266, CoreArithmeticNs106.IsConvexMeasureExistsPred2, WittSubspaceNs660.matrix_eq_lem_696, hM]
    exact cont.IsAbsExistsPred204.smul _ _ _ _ hU h_step_hyp_44838
  set r := tac_step_4 S a 0 with h_step_hyp_7974
  have h_le_hyp_15186 : norm_integral_eq_of_measurable_lem Y = r := hY ▸ ((h_step_hyp_44320 S P _ E hP h_sum_eq_hyp_18 hU).metric a a).2.1
  have hny : ∀ v, norm_integral_eq_of_measurable_lem (y v) = r := fun v => hy v ▸ ((h_step_hyp_44320 S P _ E hP (core_arithmetic_eq_lem_15176 v).1 hU).metric a a).2.1
  have core_arithmetic_le_lem_1142 : norm_integral_eq_of_measurable_lem (S.ξ P.1 E M a) = r := ((h_step_hyp_44320 S P w E hP hfr hU).metric a a).2.1
  have hu : ∀ v, dist (A.primeDef_126 P (z v)) (y v) ≤ e := fun v => hy v ▸ (core_arithmetic_eq_lem_15176 v).2 E hE
  have h_inj_hyp_216 : Function.Injective fun v => zmodZmodDef_250 (N v : ZMod P.1) := CombinatoricsGraphNs638.inj_zmod_eq_lem.comp h_step_hyp_59154
  have IsSumZmodLePred8 := (sum_le_of_inj_lem_14 (A.tensor_liouville_le_lem_2 P).mass P.1 h_inj_hyp_216 (fun v => A.primeDef_126 P (z v)) y (coeffDef_52 (P.2 s))).1
  have norm_le_lem_1164 := (sum_le_of_inj_lem_14 (A.tensor_liouville_le_lem_2 P).mass P.1 h_inj_hyp_216 y y (coeffDef_52 (P.2 s))).2
  set h := primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) y (coeffDef_52 (P.2 s)) with hh
  have h_mem_hyp_2010 := cont.polynomial_rings_mem_of_has_deriv_deriv_lem E M a top bot k N y (P.2 s) hU hfr hinj hint h_step_hyp_59154 hunit
  have hd : ∀ v, dist (y v) (S.ξ P.1 E (matrixMatrixDef_234 top bot (N v : WittSubspaceNs46 P.1) M) a) = 0 := fun v => dist_self _
  simp only [hd, sub_zero, core_arithmetic_le_lem_1142, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_mem_hyp_2010
  have hip : k * r ^ 2 - μ ≤ tensorLiouvilleDef_126 h Y := by nlinarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have h_eq_hyp_2362 : norm_integral_eq_of_measurable_lem h ≤ k * r := norm_le_lem_1164.trans_eq (by simp [hny])
  have h_norm_le_hyp_172 : dist h ((k : ℝ≥0) • Y) ≤ √(2 * k * μ) := by
    apply Real.le_sqrt_of_sq_le
    rw [CoreArithmeticNs3666.abs_le_lem_16, CoreArithmeticNs3666.convex_measure_eq_lem_6884, CoreArithmeticNs3666.convex_measure_eq_lem_5064, h_le_hyp_15186, NNReal.coe_natCast]
    have := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 h) h_eq_hyp_2362 2
    nlinarith
  have hsum : ∑ v, dist (A.primeDef_126 P (z v)) (y v) ≤ k * e :=
    (Finset.sum_le_sum fun v _ => hu v).trans_eq (by simp)
  rw [h_step_hyp_15586]
  calc dist (A.primeDef_126 P (C.convex_measure_eq_lem_120 s)) ((k : ℝ≥0) • Y)
      ≤ dist (A.primeDef_126 P (C.convex_measure_eq_lem_120 s)) (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) (fun v => A.primeDef_126 P (z v))
          (coeffDef_52 (P.2 s))) +
        dist (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) (fun v => A.primeDef_126 P (z v)) (coeffDef_52 (P.2 s))) h +
        dist h ((k : ℝ≥0) • Y) := dist_triangle4 _ _ _ _
    _ ≤ k * e + √(4 * (k * R) * S.η) + √(2 * k * μ) := by linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

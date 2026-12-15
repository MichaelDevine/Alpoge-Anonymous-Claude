import Proofs.CoreArithmetic.ConeWittSubspaceSystem
import Proofs.ArtinGalois.ConeSymm

noncomputable section

namespace Arithmetic2.MilnorWood.Cone
open MatrixLinearNs110

section Weights
variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem submodule_eq_lem_404 {U : MatrixLinearNs626 X n} {B : X → ℝ} (h : U.MatrixLinearNs220 B) : U.ConvexMeasureAlgebraNs B :=
  Submodule.subset_span h

private theorem matrix_linear_prop_lem_1392 {U : MatrixLinearNs626 X n} {φ : X → ℝ} (c : ℝ) (hα : U.MatrixLinearNs220 U.α)
    (h : U.MatrixLinearNs220 (φ + c • U.α)) : U.ConvexMeasureAlgebraNs φ := by
  have hφ : φ = (φ + c • U.α) - c • U.α := by simp
  rw [hφ]
  exact Submodule.sub_mem _ (submodule_eq_lem_404 h) (Submodule.smul_mem _ c (submodule_eq_lem_404 hα))

private theorem core_arithmetic_prop_lem_2766 (hP : IsContExistsPred16) (U : MatrixLinearNs626 X n) {T : ArtinGaloisNs88 X n} {φ φ' : X → ℝ}
    (e : ℤ) (h : T.IdealSuppSchemeStruct φ) (h' : T.IdealSuppSchemeStruct φ') : T.IdealSuppSchemeStruct (φ + (e : ℝ) • φ') :=
  ((hP n X U φ φ').2.1 T e).2 h h'

private theorem core_arithmetic_eq_lem_252 (hP : IsContExistsPred16) (U : MatrixLinearNs626 X n) (T : ArtinGaloisNs88 X n) : T.IdealSuppSchemeStruct 0 :=
  ((hP n X U 0 0).2.1 T 0).1

end Weights

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ}

private theorem matrix_linear_eq_lem_190 (A : WittSubspaceSystemNs k K n) (P : ConvexMeasureNs12 K) (a : Fin A.N → Fin n → ℕ) {R : Subalgebra k K}
    (U : MatrixLinearNs626 (PolynomialRingsNs1702 R) n) (c M j e r : ℕ) : target A P a U c M j e r =
      0 + ((M : ℤ) : ℝ) • logDef A U c (coreArithmeticDef_1754 A a) + ((-(j : ℤ) : ℤ) : ℝ) • P.ncard_supp_eq_zero_of_lin_indep_lem 0 + ((j : ℤ) : ℝ) • P.ncard_supp_eq_zero_of_lin_indep_lem 1 +
        ((-(e : ℤ) : ℤ) : ℝ) • P.ncard_supp_eq_zero_of_lin_indep_lem 4 + ((r : ℤ) : ℝ) • P.matrix_linear_mem_of_mvpoly_poly_lem_134 := by
  funext x
  simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  push_cast
  ring

private theorem matrix_linear_eq_lem_3820 (A : WittSubspaceSystemNs k K n) (P : ConvexMeasureNs12 K) (a : Fin A.N → Fin n → ℕ) {R : Subalgebra k K}
    (U : MatrixLinearNs626 (PolynomialRingsNs1702 R) n) (c M j e r : ℕ) :
    logDef A U c (coreArithmeticDef_1754 A a) + target A P a U c M j e r = target A P a U c (M + 1) j e r := by
  funext x
  simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem matrix_linear_eq_lem_1112 : IsCoreArithmeticEqPred674 := by
  intro h principal exact finite base primeDef_50 k K _ _ _ _ n c P A a l R U h_eq_hyp_5914 h_step_hyp_4224 hvol hlead h_step_hyp_20162 hunit h_eq_hyp_6764
    hm B hn h_step_hyp_53306 diff_det_eq_of_matrix_lem_6 h_step_hyp_19934
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨h_supp_mem_hyp_54, h_eq_hyp_6070, N, b, T, inf_place_fld_8, ψ, σ, a₀, h_step_hyp_41566, h_step_hyp_47064, hle, hle', hθ, h_step_hyp_44504, h_step_hyp_51518, hT⟩ :=
    primeDef_50 k K (n + 1) c P A a l R U h_eq_hyp_5914 h_step_hyp_4224 hvol hlead h_step_hyp_20162 hunit h_eq_hyp_6764 hm
  set κ := logDef A U c (coreArithmeticDef_1754 A a)
  have h_step_hyp_20834 : U.IsMatrixLinearEqPred1430 := h_eq_hyp_6764.core_arithmetic_prop_lem_162
  have h_eq_hyp_6454 : U.IsMvpolyPolyAbsNeZeroPred2 := h_step_hyp_20834.1
  obtain ⟨-, -, -, -, -, -, hα, -, h_eq_hyp_1204⟩ := h.witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_prop_of_norm_lem_16 (n + 1) (PolynomialRingsNs1702 R) U h_eq_hyp_6454
  have hcovers : CoreArithmeticNs150 U T := h_step_hyp_47064.covers
  have h_step_hyp_26780 : U.ConvexMeasureAlgebraNs κ := matrix_linear_prop_lem_1392 _ hα h_step_hyp_51518
  have h_step_hyp_46914 : U.ConvexMeasureAlgebraNs ((P.m : ℝ) • ψ) := matrix_linear_prop_lem_1392 _ hα h_step_hyp_44504
  have h_step_hyp_27102 : U.ConvexMeasureAlgebraNs ψ := by
    have hψ : ψ = (P.m : ℝ)⁻¹ • ((P.m : ℝ) • ψ) := by
      rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hm.ne'), one_smul]
    rw [hψ]
    exact Submodule.smul_mem _ _ h_step_hyp_46914
  have h_step_hyp_16428 : U.ConvexMeasureAlgebraNs P.θ :=
    Submodule.sub_mem _ (submodule_eq_lem_404 (h_supp_mem_hyp_54 2)) (submodule_eq_lem_404 (h_supp_mem_hyp_54 3))
  have h_step_hyp_12248 : ∀ v, U.ConvexMeasureAlgebraNs (U.coreArithmeticDef_1216 ((P.m : ℝ) • ψ) κ v) := fun v =>
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (submodule_eq_lem_404 hα))
      (Submodule.smul_mem _ _ h_step_hyp_46914)) (Submodule.smul_mem _ _ h_step_hyp_26780)
  have h_step_hyp_25956 : ∀ M j e r, U.ConvexMeasureAlgebraNs (target A P a U c M j e r) := fun M j e r =>
    Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ h_step_hyp_26780)
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ (submodule_eq_lem_404 (h_supp_mem_hyp_54 0)) (submodule_eq_lem_404 (h_supp_mem_hyp_54 1)))))
      (Submodule.smul_mem _ _ (submodule_eq_lem_404 (h_supp_mem_hyp_54 4)))) (Submodule.smul_mem _ _ (submodule_eq_lem_404 h_eq_hyp_6070))
  have h_step_hyp_830 : ∀ v γ, (T γ).IdealSuppSchemeStruct (U.coreArithmeticDef_1216 ((P.m : ℝ) • ψ) κ v) := by
    intro v γ
    have h_step_hyp_16344 : U.coreArithmeticDef_1216 ((P.m : ℝ) • ψ) κ v =
        0 + ((v.1 : ℤ) : ℝ) • U.α + ((v.2.1 : ℤ) : ℝ) • ((P.m : ℝ) • ψ) + ((v.2.2 : ℤ) : ℝ) • κ := by
      simp [MatrixLinearNs626.coreArithmeticDef_1216]
    rw [h_step_hyp_16344]
    exact core_arithmetic_prop_lem_2766 principal U _ (core_arithmetic_prop_lem_2766 principal U _
      (core_arithmetic_prop_lem_2766 principal U _ (core_arithmetic_eq_lem_252 principal U _) (hT γ).2.2.1) (hT γ).2.2.2.1)
      (hT γ).2.2.2.2.1
  have h_step_hyp_44576 : ∀ M j e r γ, (T γ).IdealSuppSchemeStruct (target A P a U c M j e r) := by
    intro M j e r γ
    have hγ := hT γ
    rw [matrix_linear_eq_lem_190]
    refine core_arithmetic_prop_lem_2766 principal U _ (core_arithmetic_prop_lem_2766 principal U _ (core_arithmetic_prop_lem_2766 principal U _
      (core_arithmetic_prop_lem_2766 principal U _ (core_arithmetic_prop_lem_2766 principal U _ (core_arithmetic_eq_lem_252 principal U _)
      hγ.2.2.2.2.1) (hγ.2.2.2.2.2.2 0)) (hγ.2.2.2.2.2.2 1)) (hγ.2.2.2.2.2.2 4)) hγ.2.2.2.2.2.1
  have h_norm_mem_hyp_2 : ∀ Λ, ContinuousOn Λ U.Ω → (∀ γ, (T γ).IdealSuppSchemeStruct Λ) → B.IsMatrixLinearEqZeroPred38 U κ Λ := fun Λ hΛ h_le_hyp_9626 =>
    h.combinatoricsGraphDef_72 (n + 1) N (PolynomialRingsNs1702 R) U B T P.θ κ Λ (fun γ => a (b γ)) h_step_hyp_20834 hcovers (h_eq_hyp_1204 κ h_step_hyp_26780).1 hΛ
      (fun γ => ⟨(hT γ).1, h_le_hyp_9626 γ, (hT γ).2.1⟩) diff_det_eq_of_matrix_lem_6
  have h_step_hyp_17138 : B.IsMatrixLinearExistsPred468 U ψ κ P.θ P.m :=
    { core_arithmetic_prop_lem_162 := h_step_hyp_20834
      pos := hm
      bound := h.bound (n + 1) (PolynomialRingsNs1702 R) U B ψ h_eq_hyp_6454 h_step_hyp_27102
        (((principal (n + 1) (PolynomialRingsNs1702 R) U P.ψ ψ).2.2.2 hle').2.2 hle B h_step_hyp_53306)
      val_fld_6756 := h.val_fld_6756 (n + 1) (PolynomialRingsNs1702 R) U B P.θ h_eq_hyp_6454 h_step_hyp_16428 diff_det_eq_of_matrix_lem_6 h_step_hyp_19934
      IsAbsExistsPred328 := h.IsAbsExistsPred328 (n + 1) N (PolynomialRingsNs1702 R) U B T P.θ (fun γ => a (b γ)) h_step_hyp_20834 hcovers (fun γ => (hT γ).1) diff_det_eq_of_matrix_lem_6
      free := ⟨c, h_step_hyp_51518, h_step_hyp_44504⟩
      boundary := ⟨⟨P.ncard_supp_eq_zero_of_lin_indep_lem 2, P.ncard_supp_eq_zero_of_lin_indep_lem 3, h_supp_mem_hyp_54 2, h_supp_mem_hyp_54 3, rfl⟩, hθ⟩
      finite := finite (n + 1) N (PolynomialRingsNs1702 R) U T P.θ κ (fun γ => a (b γ)) h_step_hyp_20834 hcovers (h_eq_hyp_1204 _ h_step_hyp_16428).1
        (h_eq_hyp_1204 κ h_step_hyp_26780).1 (fun γ => ⟨(hT γ).1, (hT γ).2.1⟩)
      combinatoricsGraphDef_72 := fun v => h_norm_mem_hyp_2 _ (h_eq_hyp_1204 _ (h_step_hyp_12248 v)).1 (h_step_hyp_830 v)
      exact := ⟨_, fun v => exact (n + 1) _ N c (PolynomialRingsNs1702 R) U _ inf_place_fld_8 T σ a₀ h_step_hyp_20834 h_step_hyp_41566 h_step_hyp_47064 _ (h_step_hyp_12248 v)
        (h_step_hyp_830 v)⟩ }
  refine ⟨fun ε hε => ?_, fun M j e r => ⟨(h_eq_hyp_1204 _ (h_step_hyp_25956 M j e r)).1, ?_⟩⟩
  · have hpos := h.positive n P.m (PolynomialRingsNs1702 R) B U ψ κ P.θ h_step_hyp_17138 ε hε
    obtain ⟨C, hC⟩ := hle'
    have h_step_hyp_40222 : U.Le (κ - ψ + ε • U.α) (κ - P.ψ + ε • U.α) :=
      ⟨C, fun x hx => by simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; linarith [hC x hx]⟩
    exact ((principal (n + 1) (PolynomialRingsNs1702 R) U _ _).2.2.2 h_step_hyp_40222).2.1 hpos
  · rw [← matrix_linear_eq_lem_3820]
    exact base (n + 1) (PolynomialRingsNs1702 R) U B κ _ h_eq_hyp_6454
      (h_norm_mem_hyp_2 _ (h_eq_hyp_1204 _ (h_step_hyp_25956 M j e r)).1 (h_step_hyp_44576 M j e r))

end Arithmetic2.MilnorWood.Cone

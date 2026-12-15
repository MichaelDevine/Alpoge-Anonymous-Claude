import Proofs.CoreArithmetic.OrderCoreArithmeticEq

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.Order
open Hyperbolic (Space2 matrixNormSumDef)

private theorem matrix_linear_prop_lem_974 {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] {π : Z → X} (h : MatrixLinearNs54 G π univ) (Ω : Set X) : MatrixLinearNs54 G π Ω where
  covering := h.covering.mono (subset_univ Ω)
  cont := h.cont
  inv := h.inv
  surj x _ := h.surj x (mem_univ x)
  trans z z' _ hz := h.trans z z' (mem_univ _) hz

private theorem log_norm_ne_lem {X : Type} [TopologicalSpace X] {d : ℕ} (C : MatrixLinearNs626 X 1) (y : X → Space2 (d + 2))
    (hy : C.IsContInjEqZeroPred y) : C.MatrixLinearNs220 (IsSuppAbsLePred y) := by
  refine ⟨d + 2, fun i x => y x i, hy.2.2, fun x _ => ⟨?_, rfl⟩⟩
  show 0 < ∑ i, ‖y x i‖ ^ 2
  have h1 : ‖y x 1‖ ^ 2 = 1 := by rw [(hy.2.1 x).2.2]; simp
  calc (0 : ℝ) < ‖y x 1‖ ^ 2 := by rw [h1]; exact one_pos
    _ ≤ ∑ i, ‖y x i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖y x i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ 1)

theorem matrix_linear_eq_lem_3142 : IsCoreArithmeticEqPred1136 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 val_fld_5398 val_fld_4500 shrink val_fld_1546 d A X Z _ _ _ C y π ι s L hC hy analyticMatrixDef hL hs h_exists_hyp_168
  have h_eq_hyp_2918 : ∀ Ω, MatrixLinearNs54 A.G π Ω := matrix_linear_prop_lem_974 analyticMatrixDef.1
  have hB : {t | ¬IsMvpolyPolyExistsPred84 C π s (IsConvexMeasureExistsPred2 t)}.Finite := val_fld_4500 X Z A.G C π s L hC (h_eq_hyp_2918 _) hL hs h_exists_hyp_168
  obtain ⟨Δ', mvpoly_poly_submodule_exists_lem_6, absDef_164, h_eq_hyp_1204⟩ := shrink X C _ hC hB
  set C' : MatrixLinearNs626 X 1 := ⟨{x ∈ C.Ω | C.p x 0 ∉ {t | ¬IsMvpolyPolyExistsPred84 C π s (IsConvexMeasureExistsPred2 t)}}, C.p, Δ'⟩
  have hsub : C'.Ω ⊆ C.Ω := fun x hx => hx.1
  have h_step_hyp_45922 : C.ConvexMeasureAlgebraNs (IsSuppAbsLePred y) := Submodule.subset_span (log_norm_ne_lem C y hy)
  obtain ⟨hL', h_finrank_le_hyp_44⟩ := h_eq_hyp_1204 L hL
  obtain ⟨h_step_hyp_62622, h_step_hyp_44496⟩ := h_eq_hyp_1204 _ h_step_hyp_45922
  have hcont : ∀ φ, C'.ConvexMeasureAlgebraNs φ → ContinuousOn φ C'.Ω := fun φ hφ =>
    ((witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_prop_of_norm_lem_16 1 X C' mvpoly_poly_submodule_exists_lem_6).2.2.2.2.2.2.2.2 φ hφ).1
  have h_step_hyp_17138 : IsMatrixLinearExistsPred468 A.G C' π A.c s L := by
    refine ⟨mvpoly_poly_submodule_exists_lem_6, h_eq_hyp_2918 _, A.val_fld_2056, A.matrix_eq_lem_1508, ?_, hcont L hL', ?_⟩
    · exact ⟨fun O σ hσ => hs.1 O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨hsub (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩,
        hs.2.imp fun K hK x hx => hK x (hsub hx)⟩
    · intro ξ x hx
      have hA : IsMvpolyPolyExistsPred84 C π s (IsConvexMeasureExistsPred2 (C.p x 0)) := by
        by_contra h
        exact hx.1.2 h
      have matrix_linear_exists_lem_288 : C.p x = IsConvexMeasureExistsPred2 (C.p x 0) := funext fun i => by rw [Subsingleton.elim i 0]; rfl
      exact hA x ⟨hx.1.1, matrix_linear_exists_lem_288⟩
  obtain ⟨k, β, e, σ, r₀, h_mem_hyp_1056⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350.coreArithmeticDef_324 X C' mvpoly_poly_submodule_exists_lem_6
  have hE := witt_subspace_eq_of_mvpoly_poly_lem_350.val_fld_3106 X C' k β e σ r₀ mvpoly_poly_submodule_exists_lem_6 h_mem_hyp_1056
  choose a ha using fun i => hE.2.2.2.1 (IsSuppAbsLePred y) i h_step_hyp_62622
  have h_step_hyp_53306 : ∀ i, IsConvexMeasurePropPred12 A.G π A.c (σ i) (-a i) := by
    intro i
    have h_step_hyp_58956 : ∀ j, MeromorphicAt (fun t => (y ∘ σ i) t j) 0 := fun j =>
      (hE.2.1 _ (absDef_164 _ (hy.2.2 j)).1).mp (absDef_164 _ (hy.2.2 j)) i
    have key := val_fld_5398 d A (y ∘ σ i) (a i) h_step_hyp_58956
      (Filter.Eventually.of_forall fun t => ⟨(hy.2.1 _).1, (hy.2.1 _).2.1⟩) (ha i)
    unfold IsConvexMeasurePropPred12 at key ⊢
    filter_upwards [key] with r hr γ hγ h_mem_hyp_28 g hg
    refine hr (ι ∘ γ) (analyticMatrixDef.2.1.comp_continuousOn hγ) (fun θ hθ => ?_) g ?_
    · simp only [Function.comp]
      rw [analyticMatrixDef.2.2.2, h_mem_hyp_28 θ hθ]
    · simp only [Function.comp]
      rw [hg, analyticMatrixDef.2.2.1]
  have : Nonempty A.T := ⟨A.t₀⟩
  have h_step_hyp_51508 : C'.IsMvpolyPolyLogExistsPred16 L (C'.degree_2 L) := ((witt_subspace_eq_of_mvpoly_poly_lem_350.degree X C' mvpoly_poly_submodule_exists_lem_6).2.2.2.2 L hL').1
  have hbound := val_fld_1546 X Z A.G A.T C' π A.c s L (C'.degree_2 L) k β e σ r₀ (fun i => -a i) h_step_hyp_17138 h_step_hyp_51508
    h_mem_hyp_1056 h_step_hyp_53306
  have h_step_hyp_36574 : C'.degree_2 (IsSuppAbsLePred y) = -∑ i, a i :=
    (witt_subspace_eq_of_mvpoly_poly_lem_350.degree X C' mvpoly_poly_submodule_exists_lem_6).1 _ _ (hE.2.2.2.2.1 (IsSuppAbsLePred y) a (hcont _ h_step_hyp_62622) ha)
  rw [← h_step_hyp_44496, ← h_finrank_le_hyp_44, h_step_hyp_36574]
  have hle := le_abs_self (∑ i, -a i)
  rw [Finset.sum_neg_distrib] at hle hbound
  linarith

end Arithmetic2.MilnorWood.Order

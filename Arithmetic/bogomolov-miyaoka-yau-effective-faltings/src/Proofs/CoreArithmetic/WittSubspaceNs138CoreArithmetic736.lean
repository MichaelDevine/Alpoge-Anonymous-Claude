import Proofs.CoreArithmetic.WittSubspaceNs138CoreArithmeticEqPart2

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.WittSubspaceNs138
open _root_.Arithmetic2.MilnorWood.Order

private theorem core_arithmetic_prop_lem_736 {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] {π : Z → X} {Ω Ω' : Set X} (h : MatrixLinearNs54 G π Ω) (h_step_hyp_61992 : Ω' ⊆ Ω) : MatrixLinearNs54 G π Ω' where
  covering := h.covering.mono h_step_hyp_61992
  cont := h.cont
  inv := h.inv
  surj x hx := h.surj x (h_step_hyp_61992 hx)
  trans z z' hz h_eq_hyp_7932 := h.trans z z' (h_step_hyp_61992 hz) h_eq_hyp_7932

private theorem core_arithmetic_ne_lem_62 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    IsOpen (IsNormAbsNeZeroPred2 e r) ∧ IsNormAbsNeZeroPred2 e r ∈ 𝓝[≠] (0 : ℂ) := by
  have hc : Continuous fun s : ℂ => ‖s‖ ^ e := continuous_norm.pow e
  refine ⟨isOpen_ne.inter (isOpen_lt hc continuous_const), inter_mem_nhdsWithin _ ?_⟩
  exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa [zero_pow he.ne'] using hr))

private theorem abs_subset_lem_12 (β : Option ℂ) (e : ℕ) : MeromorphicAt (convexMeasureDef_864 β e) 0 := by
  cases β with
  | none => exact ((MeromorphicAt.id 0).pow e).inv
  | some b => exact (analyticAt_const.add ((analyticAt_id).pow e)).meromorphicAt

private theorem core_arithmetic_prop_lem_1286 {X : Type} [TopologicalSpace X] {C C' : MatrixLinearNs626 X 1} (hp : C'.p = C.p)
    (h_step_hyp_61992 : C'.Ω ⊆ C.Ω) {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ}
    (h_mem_hyp_1056 : C'.IsConvexMeasurePropPred2 β e σ r) (i : Fin k) : C.IsMvpolyPolyCoeffEqZeroPred2 (σ i) := by
  obtain ⟨hr, -, hi, -⟩ := h_mem_hyp_1056
  obtain ⟨he, -, hcont, hmaps⟩ := hi i
  obtain ⟨hopen, hmem⟩ := core_arithmetic_ne_lem_62 he hr
  refine ⟨?_, fun j => ?_⟩
  · filter_upwards [hmem] with t ht
    exact ⟨hcont.continuousAt (hopen.mem_nhds ht), h_step_hyp_61992 (hmaps t ht).1⟩
  · rw [Subsingleton.elim j 0]
    refine (abs_subset_lem_12 (β i) (e i)).congr ?_
    filter_upwards [hmem] with t ht
    rw [← hp]
    exact ((hmaps t ht).2).symm

theorem abs_eq_lem_846 : IsCoreArithmeticEqPred3056 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 val_fld_4500 shrink val_fld_2554 X Z G T _ _ _ _ _ _ C π c s ψ L hC h_eq_hyp_2918 h_lin_indep_hyp_34 hc hψ hL hs h_exists_hyp_168 h_step_hyp_44144
  have hB : {t | ¬IsMvpolyPolyExistsPred84 C π s (IsConvexMeasureExistsPred2 t)}.Finite := val_fld_4500 X Z G C π s L hC h_eq_hyp_2918 hL hs h_exists_hyp_168
  obtain ⟨Δ', mvpoly_poly_submodule_exists_lem_6, -, h_eq_hyp_1204⟩ := shrink X C _ hC hB
  set C' : MatrixLinearNs626 X 1 := ⟨{x ∈ C.Ω | C.p x 0 ∉ {t | ¬IsMvpolyPolyExistsPred84 C π s (IsConvexMeasureExistsPred2 t)}}, C.p, Δ'⟩
  have hsub : C'.Ω ⊆ C.Ω := fun x hx => hx.1
  obtain ⟨hL', h_finrank_le_hyp_44⟩ := h_eq_hyp_1204 L hL
  obtain ⟨hψ', h_nat_deg_eq_hyp_4⟩ := h_eq_hyp_1204 ψ hψ
  have hcont : ∀ φ, C'.ConvexMeasureAlgebraNs φ → ContinuousOn φ C'.Ω := fun φ hφ =>
    ((witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_prop_of_norm_lem_16 1 X C' mvpoly_poly_submodule_exists_lem_6).2.2.2.2.2.2.2.2 φ hφ).1
  have h_step_hyp_17138 : IsMatrixLinearExistsPred468 G C' π c s L := by
    refine ⟨mvpoly_poly_submodule_exists_lem_6, core_arithmetic_prop_lem_736 h_eq_hyp_2918 hsub, h_lin_indep_hyp_34, hc, ?_, hcont L hL', ?_⟩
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
  choose a ha using fun i => hE.2.2.2.1 ψ i hψ'
  have h_step_hyp_31850 : ∀ i, AbelianHeightsNs166 G π (σ i) (ConvexMeasureNs1152 c (-a i)) := fun i =>
    h_step_hyp_44144 (σ i) (a i) (core_arithmetic_prop_lem_1286 (C := C) (C' := C') rfl hsub h_mem_hyp_1056 i) (ha i)
  have h_step_hyp_51508 : C'.IsMvpolyPolyLogExistsPred16 L (C'.degree_2 L) := ((witt_subspace_eq_of_mvpoly_poly_lem_350.degree X C' mvpoly_poly_submodule_exists_lem_6).2.2.2.2 L hL').1
  have hbound := val_fld_2554 X Z G T C' π c s L (C'.degree_2 L) k β e σ r₀ (fun i => -a i) h_step_hyp_17138 h_step_hyp_51508 h_mem_hyp_1056 h_step_hyp_31850
  have h_step_hyp_7392 : C'.degree_2 ψ = -∑ i, a i :=
    (witt_subspace_eq_of_mvpoly_poly_lem_350.degree X C' mvpoly_poly_submodule_exists_lem_6).1 _ _ (hE.2.2.2.2.1 ψ a (hcont _ hψ') ha)
  rw [← h_nat_deg_eq_hyp_4, ← h_finrank_le_hyp_44, h_step_hyp_7392]
  have hle := le_abs_self (∑ i, -a i)
  rw [Finset.sum_neg_distrib] at hle hbound
  linarith

end Arithmetic2.MilnorWood.WittSubspaceNs138

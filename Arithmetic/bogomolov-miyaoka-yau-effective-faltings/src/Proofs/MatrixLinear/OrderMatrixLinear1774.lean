import Proofs.CoreArithmetic.OrderCoreArithmeticEq

noncomputable section

open Filter Set Topology

namespace Arithmetic2.MilnorWood.Order
open Hyperbolic (Space2 matrixNormSumDef)

private theorem matrix_linear_prop_lem_1774 {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n} {L : X → ℝ}
    (hL : U.MatrixLinearNs48 L) : U.ConvexMeasureAlgebraNs L := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hL
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private theorem matrix_linear_prop_of_exp_norm_lem (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134) {n : ℕ} {X : Type} [TopologicalSpace X] {U : MatrixLinearNs626 X n}
    {L : X → ℝ} {K K' : Set (Space2 n)} {C₀ C₁ c : ℝ} (hU : U.IsMatrixLinearEqPred1430) (hL : U.MatrixLinearNs48 L)
    (hbound : ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ) (b : ℝ), U.AbelianHeightsNs8 π e → 0 ≤ b →
      ∀ f ∈ (U.pull π).core_arithmetic_eq_lem_244 (L ∘ π), (∀ ξ ∈ K, ∑ᶠ z ∈ (U.pull π).abs_le_lem_6 ξ, ‖f z‖ ^ 2 ≤ b) →
        ∀ x ∈ U.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) → ∑ z ∈ A, ‖f z‖ ^ 2 ≤ C₀ * b * Real.exp (L x))
    (h_step_hyp_13806 : ∀ (X : Type) [TopologicalSpace X] (U' : MatrixLinearNs626 X n) (V : Submodule ℂ (X → ℂ)), U'.IsMvpolyPolyAbsNeZeroPred2 →
      U'.Δ = U.Δ → Module.Finite ℂ V → V ≠ ⊥ →
      (∀ f ∈ V, U'.ComplexAnalyticNs154 f ∧ ((∀ x ∈ U'.Ω, U'.p x ∈ K → f x = 0) → f = 0)) → ∃ f ∈ V,
        (∀ ξ ∈ K, ∑ᶠ x ∈ U'.abs_le_lem_6 ξ, ‖f x‖ ^ 2 ≤ 1) ∧
        ∃ x ∈ U'.Ω, U'.p x ∈ K' ∧ (Module.finrank ℂ V : ℝ) ≤ C₁ * U'.deg_ne_lem * ‖f x‖ ^ 2)
    {X' : Type} [TopologicalSpace X'] {π : X' → X} {e : ℕ} (he : 0 < e) (hπ : U.AbelianHeightsNs8 π e) (hc : 0 < c)
    (hdim : c * e ≤ dim ((U.pull π).core_arithmetic_eq_lem_244 (L ∘ π))) :
    ∃ f ∈ (U.pull π).core_arithmetic_eq_lem_244 (L ∘ π), (∀ x ∈ U.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) →
        ∑ z ∈ A, ‖f z‖ ^ 2 ≤ C₀ * Real.exp (L x)) ∧
      ∃ w, π w ∈ U.Ω ∧ U.p (π w) ∈ K' ∧ c ≤ C₁ * U.deg_ne_lem * ‖f w‖ ^ 2 := by
  have hcov := witt_subspace_eq_of_mvpoly_poly_lem_350.cover n X X' U π e hU.1 hπ
  have h_eq_hyp_6454 : (U.pull π).IsMvpolyPolyAbsNeZeroPred2 := hcov.1
  have h_eq_hyp_1204 : (U.pull π).ConvexMeasureAlgebraNs (L ∘ π) := hcov.2.2.2.2.2.1 L (matrix_linear_prop_lem_1774 hL)
  have hfin := ((witt_subspace_eq_of_mvpoly_poly_lem_350.val_fld_2340 n X' (U.pull π) h_eq_hyp_6454).2 (L ∘ π) h_eq_hyp_1204).2.1
  have h_mem_hyp_2074 := (witt_subspace_eq_of_mvpoly_poly_lem_350.mass n X' (U.pull π) h_eq_hyp_6454).2.2.1 (L ∘ π)
  set V := Submodule.span ℂ ((U.pull π).core_arithmetic_eq_lem_244 (L ∘ π)) with hV
  have hmem : ∀ f ∈ V, f ∈ (U.pull π).core_arithmetic_eq_lem_244 (L ∘ π) := fun f hf => (Set.ext_iff.1 h_mem_hyp_2074 f).1 hf
  have witt_subspace_eq_zero_lem_174 : ∀ f ∈ (U.pull π).core_arithmetic_eq_lem_244 (L ∘ π), (∀ x ∈ (U.pull π).Ω, (U.pull π).p x ∈ K → f x = 0) → f = 0 := by
    intro f hf h_mem_hyp_1406
    have h0 := hbound X' π e 0 hπ le_rfl f hf (fun ξ hξ => by
      refine le_of_eq (finsum_mem_eq_zero_of_forall_eq_zero fun z hz => ?_)
      have h_mem_hyp_3330 : (U.pull π).p z ∈ K := (show (U.pull π).p z = ξ from hz.2) ▸ hξ
      simp [h_mem_hyp_1406 z hz.1 h_mem_hyp_3330])
    funext z
    by_cases hz : π z ∈ U.Ω
    · have h1 := h0 (π z) hz {z} (by simp)
      simpa using h1
    · exact hf.2.1 z hz
  have hV0 : V ≠ ⊥ := by
    intro hbot
    have h1 : (dim ((U.pull π).core_arithmetic_eq_lem_244 (L ∘ π)) : ℝ) = 0 := by
      simp [dim, ← hV, hbot]
    have h2 : 0 < c * e := mul_pos hc (Nat.cast_pos.2 he)
    linarith
  obtain ⟨f, h_cont_hyp_40, hK1, w, hw, h_step_hyp_41736, hrank⟩ := h_step_hyp_13806 X' (U.pull π) V h_eq_hyp_6454 rfl hfin hV0
    fun f hf => ⟨(hmem f hf).1, witt_subspace_eq_zero_lem_174 f (hmem f hf)⟩
  have hfb := hmem f h_cont_hyp_40
  refine ⟨f, hfb, fun x hx A hA => by simpa using hbound X' π e 1 hπ zero_le_one f hfb hK1 x hx A hA,
    w, hw, h_step_hyp_41736, ?_⟩
  have IsPolyCoeffNatDegLePred6 : ((U.pull π).deg_ne_lem : ℝ) = e * U.deg_ne_lem := by rw [hcov.2.1]; push_cast; ring
  have h1 : (e : ℝ) * c ≤ e * (C₁ * U.deg_ne_lem * ‖f w‖ ^ 2) := by
    calc (e : ℝ) * c = c * e := by ring
      _ ≤ Module.finrank ℂ V := hdim
      _ ≤ C₁ * (U.pull π).deg_ne_lem * ‖f w‖ ^ 2 := hrank
      _ = e * (C₁ * U.deg_ne_lem * ‖f w‖ ^ 2) := by rw [IsPolyCoeffNatDegLePred6]; ring
  exact le_of_mul_le_mul_left h1 (Nat.cast_pos.2 he)

theorem polynomial_rings_eq_lem_5196 : IsCoreArithmeticEqPred2816 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 h_step_hyp_21922 h_step_hyp_6948 h_step_hyp_14736 h_step_hyp_59918 n d A X Z h_step_hyp_61186 h_step_hyp_46540 h_step_hyp_30556 U y π ι L c hU hy hinj analyticMatrixDef hL hc h_frequently_hyp
  classical
  obtain ⟨K, C₀, hK, hbound⟩ := h_step_hyp_6948 n X U L hU hL
  obtain ⟨K', C₁, hK', h_step_hyp_13806⟩ := h_step_hyp_14736 n U.Δ K hK
  have hcover : ∀ j, U.AbelianHeightsNs8 ((A.F j).proj y) (A.F j).deg := fun j => (h_step_hyp_21922 d X y hy hinj).1 (A.F j) n U
  have h_step_hyp_7254 : ∀ j, ∃ f : (A.F j).Over y → ℂ, f ∈ (U.pull ((A.F j).proj y)).core_arithmetic_eq_lem_244 (L ∘ (A.F j).proj y) ∧
      (∀ x ∈ U.Ω, ∀ B : Finset ((A.F j).Over y), (∀ z ∈ B, (A.F j).proj y z = x) →
        ∑ z ∈ B, ‖f z‖ ^ 2 ≤ max C₀ 0 * Real.exp (L x)) ∧
      (c * (A.F j).deg ≤ dim ((U.pull ((A.F j).proj y)).core_arithmetic_eq_lem_244 (L ∘ (A.F j).proj y)) →
        ∃ w, (A.F j).proj y w ∈ U.Ω ∧ U.p ((A.F j).proj y w) ∈ K' ∧ c ≤ C₁ * U.deg_ne_lem * ‖f w‖ ^ 2) := by
    intro j
    by_cases hj : c * (A.F j).deg ≤ dim ((U.pull ((A.F j).proj y)).core_arithmetic_eq_lem_244 (L ∘ (A.F j).proj y))
    · obtain ⟨f, hf, hb, hw⟩ :=
        matrix_linear_prop_of_exp_norm_lem witt_subspace_eq_of_mvpoly_poly_lem_350 hU hL hbound h_step_hyp_13806 (A.F j).deg_pos (hcover j) hc hj
      exact ⟨f, hf, fun x hx B hB => (hb x hx B hB).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le), fun _ => hw⟩
    · refine ⟨0, ⟨fun O σ _ => differentiableOn_const 0, fun _ _ => rfl, 0, fun _ _ => by simp⟩,
        fun x _ B _ => by simpa using mul_nonneg (le_max_right C₀ 0) (Real.exp_pos (L x)).le,
        fun h => absurd h hj⟩
  choose f hfb h_step_hyp_46048 h_step_hyp_44904 using h_step_hyp_7254
  have hq : ∀ j (z : Z), y (π z) = (A.F j).q (A.r j (ι z)) := fun j z => by
    rw [(A.quotient j).2.2.1 (ι z)]; exact (analyticMatrixDef.2.2.2 z).symm
  let φ : ∀ j, Z → (A.F j).Over y := fun j z => ⟨(π z, A.r j (ι z)), hq j z⟩
  let s : ℕ → Z → ℂ := fun j z => f j (φ j z)
  have h_eq_hyp_2918 : MatrixLinearNs54 A.G π U.Ω :=
    { covering := fun x _ => analyticMatrixDef.1.covering x (mem_univ x)
      cont := analyticMatrixDef.1.cont
      inv := analyticMatrixDef.1.inv
      surj := fun x _ => analyticMatrixDef.1.surj x (mem_univ x)
      trans := fun z z' _ h => analyticMatrixDef.1.trans z z' (mem_univ _) h }
  have h_ideal_hyp_106 : Continuous π := continuousOn_univ.1 (by simpa using analyticMatrixDef.1.covering.continuousOn)
  have h_cont_hyp_166 : ContinuousOn L U.Ω :=
    ((witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_prop_of_norm_lem_16 n X U hU.1).2.2.2.2.2.2.2.2 L (matrix_linear_prop_lem_1774 hL)).1
  have h_step_hyp_59684 : ∀ j, (U.pull π).ComplexAnalyticNs154 (s j) := by
    intro j O σ hσ
    have hφ : Continuous (φ j) := (h_ideal_hyp_106.prodMk ((A.quotient j).1.comp analyticMatrixDef.2.1)).subtype_mk (hq j)
    have h_exists_hyp_148 : (U.pull ((A.F j).proj y)).IsDiffOnDiffMemPred O (φ j ∘ σ) :=
      ⟨hσ.1, hφ.comp_continuousOn hσ.2.1, fun ξ hξ => hσ.2.2 ξ hξ⟩
    exact (hfb j).1 O (φ j ∘ σ) h_exists_hyp_148
  have hsum : ∀ B : Finset A.G, ∀ᶠ j in atTop, ∀ (k : A.G) z, π z ∈ U.Ω →
      ∑ g ∈ B, ‖s j ((k * g) • z)‖ ^ 2 ≤ max C₀ 0 * Real.exp (L (π z)) := by
    intro B
    have h_step_hyp_18170 : ∀ p ∈ B ×ˢ B, ∀ᶠ j in atTop, p.1 ≠ p.2 → p.1 * p.2⁻¹ ∉ A.N j := by
      intro p _
      by_cases hp : p.1 = p.2
      · exact Eventually.of_forall fun _ h => absurd hp h
      · exact (A.residual.2 _ (by rwa [Ne, mul_inv_eq_one])).mono fun _ h _ => h
    filter_upwards [(eventually_all_finset _).2 h_step_hyp_18170] with j hj k z hz
    have h_inj_hyp_122 : Set.InjOn (fun g => φ j ((k * g) • z)) B := by
      intro g hg g' hg' heq
      by_contra coeff_ne_zero_of_val_lem
      refine hj (g, g') (Finset.mk_mem_product hg hg') coeff_ne_zero_of_val_lem ?_
      have h1 : A.r j (ι ((k * g) • z)) = A.r j (ι ((k * g') • z)) :=
        congrArg (fun w : (A.F j).Over y => w.1.2) heq
      simp only [analyticMatrixDef.2.2.1] at h1
      have h2 : A.r j (((k * g) * (k * g')⁻¹) • ((k * g') • ι z)) = A.r j ((k * g') • ι z) := by
        rw [smul_smul, inv_mul_cancel_right]; exact h1
      have h3 := (A.quotient j).2.2.2 _ _ h2
      have h4 := (A.residual.1 j).1.conj_mem _ h3 k⁻¹
      have h5 : g * g'⁻¹ = k⁻¹ * ((k * g) * (k * g')⁻¹) * k⁻¹⁻¹ := by group
      rw [h5]; exact h4
    have hB : ∀ w ∈ B.image (fun g => φ j ((k * g) • z)), (A.F j).proj y w = π z := by
      intro w hw
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hw
      exact analyticMatrixDef.1.inv _ _
    calc ∑ g ∈ B, ‖s j ((k * g) • z)‖ ^ 2 = ∑ w ∈ B.image (fun g => φ j ((k * g) • z)), ‖f j w‖ ^ 2 :=
          (Finset.sum_image (f := fun w => ‖f j w‖ ^ 2) h_inj_hyp_122).symm
      _ ≤ max C₀ 0 * Real.exp (L (π z)) := h_step_hyp_46048 j (π z) hz _ hB
  have hM : 0 < C₁ * U.deg_ne_lem := by
    obtain ⟨j, hj⟩ := h_frequently_hyp.exists
    obtain ⟨w, -, -, hw⟩ := h_step_hyp_44904 j hj
    by_contra hneg
    have : C₁ * U.deg_ne_lem * ‖f j w‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (sq_nonneg _)
    linarith
  have hc' : 0 < Real.sqrt (c / (C₁ * U.deg_ne_lem)) := Real.sqrt_pos.2 (div_pos hc hM)
  have h_eq_hyp_6426 : ∃ᶠ j in atTop, ∃ z, π z ∈ U.Ω ∧ U.p (π z) ∈ K' ∧ Real.sqrt (c / (C₁ * U.deg_ne_lem)) ≤ ‖s j z‖ := by
    refine h_frequently_hyp.mono fun j hj => ?_
    obtain ⟨w, h_step_hyp_51586, hwK, hwc⟩ := h_step_hyp_44904 j hj
    obtain ⟨z₀, hz₀⟩ := analyticMatrixDef.1.surj ((A.F j).proj y w) (mem_univ _)
    obtain ⟨e, he⟩ := (A.quotient j).2.1 w.1.2
    have h_step_hyp_14030 : A.q e = A.q (ι z₀) := by
      rw [← (A.quotient j).2.2.1 e, he, analyticMatrixDef.2.2.2 z₀, hz₀]; exact w.2.symm
    obtain ⟨g, hg, -⟩ := A.principal.trans (ι z₀) e (by rw [analyticMatrixDef.2.2.2 z₀]; exact hinj _) h_step_hyp_14030
    have hφw : φ j (g • z₀) = w := by
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · exact (analyticMatrixDef.1.inv g z₀).trans hz₀
      · change A.r j (ι (g • z₀)) = w.1.2
        rw [analyticMatrixDef.2.2.1, hg, he]
    refine ⟨g • z₀, ?_, ?_, ?_⟩
    · rw [analyticMatrixDef.1.inv]; rw [hz₀]; exact h_step_hyp_51586
    · rw [analyticMatrixDef.1.inv]; rw [hz₀]; exact hwK
    · change Real.sqrt (c / (C₁ * U.deg_ne_lem)) ≤ ‖f j (φ j (g • z₀))‖
      rw [hφw]
      have hle : c / (C₁ * U.deg_ne_lem) ≤ ‖f j w‖ ^ 2 := by
        rw [div_le_iff₀ hM]; linarith
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (norm_nonneg _))
  exact h_step_hyp_59918 n X Z A.G U π L K' (max C₀ 0) (Real.sqrt (c / (C₁ * U.deg_ne_lem))) s hU.1 h_eq_hyp_2918 h_cont_hyp_166 hK' hc' h_step_hyp_59684
    hsum h_eq_hyp_6426

end Arithmetic2.MilnorWood.Order

import Proofs.CoreArithmetic.OrderCoreArithmeticEq

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.Order
open Hyperbolic (Space2)

variable {X Z G : Type}

private lemma cont_eq_lem_166 (ξ : Space2 1) : IsConvexMeasureExistsPred2 (ξ 0) = ξ := by
  funext i
  fin_cases i
  rfl

private lemma diff_cont_eq_lem_12 : Continuous IsConvexMeasureExistsPred2 := continuous_pi fun _ => continuous_id

private lemma mvpoly_poly_diff_exists_lem_2 : Differentiable ℂ IsConvexMeasureExistsPred2 := differentiable_pi.2 fun _ => differentiable_id

private lemma mvpoly_poly_ne_zero_lem_266 {C : MatrixLinearNs626 X 1} (hΔ : C.Δ ≠ 0) :
    ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ t, Q.eval t = MvPolynomial.eval (IsConvexMeasureExistsPred2 t) C.Δ := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ t, ((MvPolynomial.aeval fun _ => Polynomial.X : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] Polynomial ℂ)
      C.Δ).eval t = MvPolynomial.eval (IsConvexMeasureExistsPred2 t) C.Δ := by
    intro t
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [Polynomial.aeval_X]
    rfl
  refine ⟨_, fun hQ => hΔ (MvPolynomial.funext fun ξ => ?_), matrix_linear_eq_of_mvpoly_poly_lem_12⟩
  rw [← cont_eq_lem_166 ξ, ← matrix_linear_eq_of_mvpoly_poly_lem_12, hQ, Polynomial.eval_zero, map_zero]

private lemma polynomial_rings_finite_of_mvpoly_poly_lem_4 {C : MatrixLinearNs626 X 1} {Q : Polynomial ℂ} (hQ : Q ≠ 0)
    (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ t, Q.eval t = MvPolynomial.eval (IsConvexMeasureExistsPred2 t) C.Δ) : (InjMvpolyPolyStruct C).Finite := by
  convert Polynomial.finite_setOfPred_isRoot hQ using 1
  ext t
  simp [InjMvpolyPolyStruct, matrix_linear_eq_of_mvpoly_poly_lem_12]

variable [TopologicalSpace X] [TopologicalSpace Z]

private lemma polynomial_rings_prop_lem_1816 {R : MatrixLinearNs626 X 1} {O : Set (Space2 1)} {σ : Space2 1 → X} (h : R.IsDiffOnDiffMemPred O σ) :
    MatrixStruct46 R (IsConvexMeasureExistsPred2 ⁻¹' O) (σ ∘ IsConvexMeasureExistsPred2) :=
  ⟨h.1.preimage diff_cont_eq_lem_12, h.2.1.comp diff_cont_eq_lem_12.continuousOn (mapsTo_preimage _ _), fun _ ht => h.2.2 _ ht⟩

private lemma polynomial_rings_eq_lem_6590 {R : MatrixLinearNs626 X 1} {O : Set ℂ} {τ : ℂ → X} (h : MatrixStruct46 R O τ) :
    R.IsDiffOnDiffMemPred ((fun ξ : Space2 1 => ξ 0) ⁻¹' O) (fun ξ => τ (ξ 0)) :=
  ⟨h.1.preimage (continuous_apply 0), h.2.1.comp (continuous_apply 0).continuousOn (mapsTo_preimage _ _),
    fun ξ hξ => ⟨(h.2.2 _ hξ).1, (h.2.2 _ hξ).2.trans (cont_eq_lem_166 ξ)⟩⟩

variable [Group G] [MulAction G Z]

private lemma norm_sum_le_lem_152 {π : Z → X} {Ω : Set X} (h : MatrixLinearNs54 G π Ω) {s : Z → ℂ} {b : ℝ} {z : Z}
    (hz : π z ∈ Ω) (hb : ∀ A : Finset Z, (∀ w ∈ A, π w = π z) → ∑ w ∈ A, ‖s w‖ ^ 2 ≤ b) (A : Finset G) :
    ∑ g ∈ A, ‖s (g⁻¹ • z)‖ ^ 2 ≤ b := by
  classical
  have hinj : Set.InjOn (fun g : G => g⁻¹ • z) A := by
    intro g _ k _ hgk
    exact inv_injective ((h.trans z _ hz (h.inv _ _)).unique rfl hgk.symm)
  rw [← Finset.sum_image (f := fun w => ‖s w‖ ^ 2) hinj]
  refine hb _ fun w hw => ?_
  obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hw
  exact h.inv _ _

private lemma norm_prop_of_sum_lem {π : Z → X} {Ω : Set X} (h : MatrixLinearNs54 G π Ω) (s : Z → ℂ) {z : Z}
    (hz : π z ∈ Ω) : matrix_linear_eq_lem_60 π s (π z) = ∑' g : G, ‖s (g⁻¹ • z)‖ ^ 2 := by
  have hbij : Function.Bijective fun g : G => (⟨g⁻¹ • z, h.inv _ _⟩ : π ⁻¹' {π z}) := by
    refine ⟨fun g k hgk => inv_injective ((h.trans z _ hz (h.inv _ _)).unique rfl (Subtype.ext_iff.1 hgk).symm),
      fun w => ?_⟩
    obtain ⟨u, hu, -⟩ := h.trans z w hz w.2
    exact ⟨u⁻¹, Subtype.ext (by simpa using hu)⟩
  exact ((Equiv.ofBijective _ hbij).tsum_eq fun w : π ⁻¹' {π z} => ‖s w‖ ^ 2).symm

theorem polynomial_rings_eq_lem_2976 : IsCoreArithmeticEqPred2774 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 frame X Z G _ _ _ _ C π hC hπ
  obtain ⟨hsplit, matrix_linear_mem_of_ideal_lem_42, hcover, hlocal⟩ := frame 1 X Z G C π hC hπ
  obtain ⟨Q, hQ, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := mvpoly_poly_ne_zero_lem_266 hC.1
  refine ⟨⟨Q, hQ, matrix_linear_eq_of_mvpoly_poly_lem_12⟩, polynomial_rings_finite_of_mvpoly_poly_lem_4 hQ matrix_linear_eq_of_mvpoly_poly_lem_12, ?_, ?_, ?_⟩
  · intro O hO hconv hroots
    obtain ⟨τ, hτ, hbij⟩ := hsplit ((fun ξ : Space2 1 => ξ 0) ⁻¹' O) (hO.preimage (continuous_apply 0))
      (hconv.linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0))
      (fun ξ hξ => by simpa [InjMvpolyPolyStruct, cont_eq_lem_166] using hroots hξ)
    exact ⟨fun i => τ i ∘ IsConvexMeasureExistsPred2, fun i => polynomial_rings_prop_lem_1816 (hτ i), fun t ht => hbij (IsConvexMeasureExistsPred2 t) ht⟩
  · intro z hz
    obtain ⟨O, σ, hσ, hO, h_step_hyp_25610⟩ := hcover z hz
    refine ⟨IsConvexMeasureExistsPred2 ⁻¹' O, σ ∘ IsConvexMeasureExistsPred2, polynomial_rings_prop_lem_1816 hσ, ?_, ?_⟩
    · show IsConvexMeasureExistsPred2 (C.p (π z) 0) ∈ O
      rw [cont_eq_lem_166]
      exact hO
    · show σ (IsConvexMeasureExistsPred2 (C.p (π z) 0)) = z
      rw [cont_eq_lem_166]
      exact h_step_hyp_25610
  · intro O τ hτ
    have hσ := polynomial_rings_eq_lem_6590 hτ
    obtain ⟨hbase, hg, hloc⟩ := matrix_linear_mem_of_ideal_lem_42 _ _ hσ
    have hmem : ∀ w ∈ O, π (τ w) ∈ C.Ω := fun w hw => (hτ.2.2 w hw).1
    refine ⟨fun g => polynomial_rings_prop_lem_1816 (hg g),
      fun t ht => ⟨hloc (IsConvexMeasureExistsPred2 t) ht, (witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem 1 X C hC).2.2.2.1 _ _ hbase (IsConvexMeasureExistsPred2 t) ht⟩, ?_, ?_⟩
    · intro O' τ' t hτ' ht ht' heq
      obtain ⟨g, hgt⟩ := hlocal _ _ _ _ (IsConvexMeasureExistsPred2 t) hσ (polynomial_rings_eq_lem_6590 hτ') ht ht' heq
      exact ⟨g, (diff_cont_eq_lem_12.tendsto t).eventually hgt⟩
    · intro s L hs hL
      obtain ⟨h_step_hyp_59684, K, hK⟩ := hs
      have hcont : ContinuousOn (fun w => π (τ w)) O :=
        hbase.2.1.comp diff_cont_eq_lem_12.continuousOn fun w hw => hw
      refine ⟨⟨hτ.1, fun g => ?_, fun t ht => ?_⟩, fun t ht => norm_prop_of_sum_lem hπ s (hmem t ht)⟩
      · exact (h_step_hyp_59684 _ _ (hg g⁻¹)).comp mvpoly_poly_diff_exists_lem_2.differentiableOn fun w hw => hw
      · have hLc : ContinuousAt (fun w => L (π (τ w))) t :=
          (hL.comp hcont fun w hw => hmem w hw).continuousAt (hτ.1.mem_nhds ht)
        refine ⟨|K| * Real.exp (L (π (τ t)) + 1), ?_⟩
        filter_upwards [hτ.1.mem_nhds ht, Filter.Tendsto.eventually hLc (gt_mem_nhds (lt_add_one (L (π (τ t)))))]
          with w hw hlt A
        exact (norm_sum_le_lem_152 hπ (hmem w hw) (fun A hA => hK _ (hmem w hw) A hA) A).trans
          ((mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hlt.le) (abs_nonneg K)))

end Arithmetic2.MilnorWood.Order

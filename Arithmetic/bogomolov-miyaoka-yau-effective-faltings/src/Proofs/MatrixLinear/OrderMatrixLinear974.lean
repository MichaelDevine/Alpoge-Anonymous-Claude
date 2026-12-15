import Proofs.CoreArithmetic.OrderCoreArithmeticEq

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.Order
open Hyperbolic (Space2 matrixNormSumDef)

private theorem matrix_linear_prop_lem_974 {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] {π : Z → X} {Ω : Set X} (h : MatrixLinearNs54 G π univ) : MatrixLinearNs54 G π Ω where
  covering := fun x _ => h.covering x (mem_univ x)
  cont := h.cont
  inv := h.inv
  surj := fun x _ => h.surj x (mem_univ x)
  trans := fun z z' _ hz' => h.trans z z' (mem_univ _) hz'

private theorem matrix_linear_prop_lem_1774 {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n} {φ : X → ℝ}
    (h : U.MatrixLinearNs48 φ) : U.ConvexMeasureAlgebraNs φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private theorem mvpoly_poly_eq_lem_1632 {X : Type} {n : ℕ} (U : MatrixLinearNs626 X (n + 1)) (L : Space2 (n + 1) × Space2 (n + 1))
    (s : ℂ) : MvPolynomial.eval (IsConvexMeasureExistsPred2 s) (U.poly_eq_lem_2 L).Δ = MvPolynomial.eval (L.1 + s • L.2) U.Δ := by
  simp only [MatrixLinearNs626.poly_eq_lem_2, MvPolynomial.aeval_eq_bind₁]
  rw [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
  congr 1
  show _ = MvPolynomial.eval₂Hom (RingHom.id ℂ) _
  congr 1
  funext i
  simp [IsConvexMeasureExistsPred2, mul_comm]

private theorem matrix_linear_mem_lem_2008 {X : Type} {n : ℕ} {U : MatrixLinearNs626 X (n + 1)}
    {L : Space2 (n + 1) × Space2 (n + 1)} {s : ℂ} {x : X} (hx : x ∈ (U.poly_eq_lem_2 L).abs_le_lem_6 (IsConvexMeasureExistsPred2 s)) :
    x ∈ U.abs_le_lem_6 (L.1 + s • L.2) := by
  obtain ⟨⟨h_mem_hyp_2324, hxL⟩, hxs⟩ := hx
  have hs : U.p x (Fin.last n) = s := congrFun hxs 0
  refine ⟨h_mem_hyp_2324, ?_⟩
  show U.p x = L.1 + s • L.2
  rw [← hs]
  exact hxL

private theorem matrix_linear_prop_lem_2432 {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
    (frame : IsMvpolyPolyConvexEventuallyPred) {n : ℕ} (U : MatrixLinearNs626 X (n + 1)) (π : Z → X) (L : Space2 (n + 1) × Space2 (n + 1))
    (hU : U.IsMvpolyPolyAbsNeZeroPred2) (hπ : MatrixLinearNs54 G π U.Ω) {f : Z → ℂ} (hf : (U.pull π).ComplexAnalyticNs154 f) :
    ((U.poly_eq_lem_2 L).pull π).ComplexAnalyticNs154 f := by
  have hfr := frame (n + 1) X Z G U π hU hπ
  intro O' σ hσ ξ hξ
  obtain ⟨h_eq_hyp_4800, h_cont_hyp_160, h_step_hyp_47972⟩ := hσ
  obtain ⟨⟨h_step_hyp_61992, h_step_hyp_45128⟩, hp⟩ := h_step_hyp_47972 ξ hξ
  obtain ⟨O, τ, hτ, hO, h_eq_hyp_4402⟩ := hfr.2.2.1 (σ ξ) h_step_hyp_61992
  have hloc := (hfr.2.1 O τ hτ).2.2 _ hO
  rw [h_eq_hyp_4402] at hloc
  have h_ne_zero_hyp_416 : U.p (π (σ ξ)) (Fin.last n) = ξ 0 := congrFun hp 0
  have hA : L.1 + ξ 0 • L.2 = U.p (π (σ ξ)) := by rw [← h_ne_zero_hyp_416]; exact h_step_hyp_45128.symm
  have combinatoricsGraphDef_90 : Differentiable ℂ fun ζ : Space2 1 => L.1 + ζ 0 • L.2 := by fun_prop
  have ht : Tendsto σ (𝓝 ξ) (𝓝[π ⁻¹' U.Ω] (σ ξ)) :=
    tendsto_nhdsWithin_iff.2 ⟨h_cont_hyp_160.continuousAt (h_eq_hyp_4800.mem_nhds hξ),
      Filter.mem_of_superset (h_eq_hyp_4800.mem_nhds hξ) fun ζ hζ => (h_step_hyp_47972 ζ hζ).1.1⟩
  have heq : (f ∘ σ) =ᶠ[𝓝 ξ] (f ∘ τ) ∘ fun ζ : Space2 1 => L.1 + ζ 0 • L.2 := by
    filter_upwards [ht.eventually hloc, h_eq_hyp_4800.mem_nhds hξ] with ζ h1 h2
    obtain ⟨⟨-, h_step_hyp_39896⟩, h_step_hyp_39276⟩ := h_step_hyp_47972 ζ h2
    have prop_fld_972 : U.p (π (σ ζ)) (Fin.last n) = ζ 0 := congrFun h_step_hyp_39276 0
    have h_step_hyp_44350 : L.1 + ζ 0 • L.2 = U.p (π (σ ζ)) := by rw [← prop_fld_972]; exact h_step_hyp_39896.symm
    simp only [Function.comp_apply, h_step_hyp_44350]
    exact congrArg f h1.symm
  have hd : DifferentiableAt ℂ ((f ∘ τ) ∘ fun ζ : Space2 1 => L.1 + ζ 0 • L.2) ξ :=
    ((hf O τ hτ).differentiableAt (hτ.1.mem_nhds (hA ▸ hO))).comp ξ (combinatoricsGraphDef_90 ξ)
  exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

theorem inj_eq_lem_494 : IsCoreArithmeticEqPred1796 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 pull frame SchemesCurvesStruct118 generic polynomial_rings_mem_of_has_deriv_deriv_lem d A n X _ U y L c hU h_step_hyp_41566 hL hc h_frequently_hyp
  have hinj : ∀ x, Function.Injective (y x) := fun x => (h_step_hyp_41566.2.1 x).1
  obtain ⟨Z, _, _, π, ι, hP⟩ := (pull (d + 2) X y h_step_hyp_41566.1 hinj).2 A
  have hπ : MatrixLinearNs54 A.G π U.Ω := matrix_linear_prop_lem_974 hP.1
  obtain ⟨f, hf, z₀, hz₀, hfz₀⟩ := SchemesCurvesStruct118 (n + 1) (d + 2) A X Z U y π ι L c hU h_step_hyp_41566.1 hinj hP hL hc h_frequently_hyp
  obtain ⟨O, hOo, h_step_hyp_19804, hO⟩ := generic (n + 1) X Z A.G U π f hU hπ hf.1 ⟨z₀, hz₀, hfz₀⟩
  have h_step_hyp_45128 := witt_subspace_eq_of_mvpoly_poly_lem_350.line n
  refine ((h_step_hyp_45128.2.2.1 O hOo h_step_hyp_19804).and_eventually (h_step_hyp_45128.2.2.2.2.2 X U hU.1)).mono ?_
  rintro l ⟨⟨s, hs⟩, mvpoly_poly_submodule_exists_lem_6, -, -, absDef_164, -, h_eq_hyp_1204, -, -⟩
  have hsum : IsExpNormSumExistsPred2 (U.poly_eq_lem_2 l) π f L := by
    refine ⟨matrix_linear_prop_lem_2432 frame U π l hU.1 hπ hf.1, ?_⟩
    obtain ⟨C, hC⟩ := hf.2
    exact ⟨C, fun x hx => hC x hx.1⟩
  refine polynomial_rings_mem_of_has_deriv_deriv_lem d A X Z (U.poly_eq_lem_2 l) y π ι f L mvpoly_poly_submodule_exists_lem_6 ⟨h_step_hyp_41566.1, h_step_hyp_41566.2.1, fun i => absDef_164 _ (h_step_hyp_41566.2.2 i)⟩ hP
    (h_eq_hyp_1204 L (matrix_linear_prop_lem_1774 hL)) hsum ⟨s, ?_, fun x hx => (hO _ hs).2 x (matrix_linear_mem_lem_2008 hx)⟩
  show MvPolynomial.eval (IsConvexMeasureExistsPred2 s) (U.poly_eq_lem_2 l).Δ ≠ 0
  rw [mvpoly_poly_eq_lem_1632]
  exact (hO _ hs).1

end Arithmetic2.MilnorWood.Order

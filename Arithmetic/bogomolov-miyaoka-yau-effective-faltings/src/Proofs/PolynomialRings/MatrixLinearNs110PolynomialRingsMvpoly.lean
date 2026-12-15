import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEqPart3

open Set Topology Filter Metric

namespace Arithmetic2.MilnorWood.MatrixLinearNs110
open Hyperbolic (Space2)

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_864 {X : Type} [TopologicalSpace X] {n : ℕ} {Ω Ω' : Set X} {p : X → Space2 n}
    {Δ : MvPolynomial (Fin n) ℂ} (h : Ω ⊆ Ω') {O : Set (Space2 n)} {σ : Space2 n → X}
    (hs : MatrixLinearNs626.IsDiffOnDiffMemPred ⟨Ω, p, Δ⟩ O σ) : MatrixLinearNs626.IsDiffOnDiffMemPred ⟨Ω', p, Δ⟩ O σ :=
  ⟨hs.1, hs.2.1, fun ζ hζ => ⟨h (hs.2.2 ζ hζ).1, (hs.2.2 ζ hζ).2⟩⟩

private lemma combinatorics_graph_prop_lem_1486 {X : Type} [TopologicalSpace X] {n : ℕ} {Ω Ω' : Set X} {p : X → Space2 n}
    {Δ : MvPolynomial (Fin n) ℂ} (h : Ω ⊆ Ω') {f : X → ℂ} (hf : MatrixLinearNs626.MatrixLinearNs1264 ⟨Ω', p, Δ⟩ f) :
    MatrixLinearNs626.MatrixLinearNs1264 ⟨Ω, p, Δ⟩ f := by
  obtain ⟨artin_galois_prop_lem_1672, a, C, hC⟩ := hf
  exact ⟨fun O σ hs => artin_galois_prop_lem_1672 O σ (polynomial_rings_prop_of_mvpoly_poly_lem_864 h hs), a, C, fun x hx => hC x (h hx)⟩

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_40 (deriv_sum_eq_of_analytic_lem : IsMvpolyPolyDerivNeZeroPred) {X : Type} [TopologicalSpace X] {n : ℕ}
    (p : X → Space2 n) (Δ : MvPolynomial (Fin n) ℂ) (hU : MatrixLinearNs626.IsMvpolyPolyAbsNeZeroPred2 ⟨univ, p, Δ⟩) (x : X) :
    IsOpen (connectedComponent x) := by
  have hL := deriv_sum_eq_of_analytic_lem n X ⟨univ, p, Δ⟩ hU
  have hp : Continuous p := continuousOn_univ.mp hL.1
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rw [connectedComponent_eq hy]
  have hΔ : MvPolynomial.eval (p y) Δ ≠ 0 := hU.2.1 y (mem_univ y)
  have hopen : IsOpen {ζ : Space2 n | MvPolynomial.eval ζ Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval Δ) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (p y) hΔ
  obtain ⟨σ, hσ, hbij⟩ := hL.2.2.1 (ball (p y) r) isOpen_ball (convex_ball _ _) hball
  obtain ⟨i, -, hi⟩ := (hbij (p y) (mem_ball_self hr)).surjOn ⟨mem_univ y, rfl⟩
  have hconn : IsPreconnected (σ i '' ball (p y) r) :=
    (convex_ball _ r).isPreconnected.image _ (hσ i).2.1
  have hsub : σ i '' ball (p y) r ⊆ connectedComponent y :=
    hconn.subset_connectedComponent ⟨p y, mem_ball_self hr, hi⟩
  have h_step_hyp_47996 := hL.2.2.2.1 (ball (p y) r) (σ i) (hσ i) (p y) (mem_ball_self hr)
  simp only [hi, nhdsWithin_univ] at h_step_hyp_47996
  filter_upwards [h_step_hyp_47996, hp.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hr))]
    with z hz hzb
  exact hsub ⟨p z, hzb, hz⟩

theorem polynomial_rings_eq_lem_3618 : IsCoreArithmeticEqPred266 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 matrix_linear_eq_lem_536 h_step_hyp_13692 h_step_hyp_26994 matrix_linear_eq_zero_of_sum_prod_lem_2 norm_le_lem_532 h_step_hyp_956 k K ι _ _ _ _ _ n ξ D u hM hξ hD
  obtain ⟨t, Δ, Z, IsConvexMeasureExistsPred82, hu⟩ := matrix_linear_eq_lem_536 k K ι n ξ u hM hξ
  obtain ⟨-, -, hΔ, zmodDef_48, -⟩ := h_step_hyp_13692 k K n ξ t Δ Z IsConvexMeasureExistsPred82
  obtain ⟨h_eq_hyp_6454, ⟨x⟩, absDef_164⟩ := h_step_hyp_26994 k K n ξ t Δ Z IsConvexMeasureExistsPred82
  have diff_deriv_eq_lem_12 := matrix_linear_eq_zero_of_sum_prod_lem_2 k K n ξ t Δ Z IsConvexMeasureExistsPred82 D hD
  have supp_coeff_le_of_mvpoly_poly_lem_80 := norm_le_lem_532 k K n ξ t Δ Z IsConvexMeasureExistsPred82
  have h_step_hyp_16692 := h_step_hyp_956 k K n ξ t Δ Z IsConvexMeasureExistsPred82
  have hL := witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n _ _ h_eq_hyp_6454
  have hclosed := isClosed_connectedComponent (x := x)
  have hopen := polynomial_rings_prop_of_mvpoly_poly_lem_40 witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem _ _ h_eq_hyp_6454 x
  have hsub : connectedComponentIn univ x ⊆ univ := subset_univ _
  refine ⟨mvpolyPolyMvpolyDef_406 ξ t Δ, mvpolyPolyDef_870 ξ t Δ (connectedComponentIn univ x), ⟨?_, hL.2.2.2.2.2.2.2 x (mem_univ x), ?_,
    rfl, fun s hs => combinatorics_graph_prop_lem_1486 hsub (absDef_164 s hs), fun s hs j => ⟨(diff_deriv_eq_lem_12 s hs j).1, fun O τ hτ =>
      (diff_deriv_eq_lem_12 s hs j).2 O τ (polynomial_rings_prop_of_mvpoly_poly_lem_864 hsub hτ)⟩, supp_coeff_le_of_mvpoly_poly_lem_80, h_step_hyp_16692 _ ?_⟩, fun i => ?_⟩
  · exact Subalgebra.fg_def.mpr ⟨_, ((finite_range ξ).insert _).insert _, rfl⟩
  · rw [connectedComponentIn_univ]
    exact ⟨hclosed, hopen⟩
  · rw [connectedComponentIn_univ]
    exact ⟨hclosed, hopen⟩
  · obtain ⟨S, hS⟩ := hu i
    have hinv : (MvPolynomial.aeval ξ Δ)⁻¹ ∈ mvpolyPolyMvpolyDef_406 ξ t Δ :=
      Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert _ _))
    have hmem := mul_mem hinv (zmodDef_48 S).1
    rwa [hS, inv_mul_cancel_left₀ hΔ] at hmem

end Arithmetic2.MilnorWood.MatrixLinearNs110

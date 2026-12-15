import Proofs.PolynomialRings.MatrixLinearNs116MvpolyPolyExistsPart2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

theorem convex_measure_mem_lem_490 : IsPolynomialRingsEqPred912 := by
  intro combinatoricsGraphDef_234 sh abelian_heights_eq_lem_3072 n X _ U f hU hf
  classical
  choose r hr σ hσ h_step_hyp_32424 using fun x (hx : x ∈ U.Ω) => convex_measure_exists_lem_188 sh hU hx
  let D : Fin n → X → ℂ := fun j x =>
    if hx : x ∈ U.Ω then fderiv ℂ (f ∘ σ x hx) (U.p x) (Pi.single j 1) else 0
  have key : ∀ O τ, U.IsDiffOnDiffMemPred O τ → ∀ ξ ∈ O, ∀ j, fderiv ℂ (f ∘ τ) ξ (Pi.single j 1) = D j (τ ξ) := by
    intro O τ hτ ξ hξ j
    obtain ⟨hm, hp⟩ := hτ.2.2 ξ hξ
    have he : τ =ᶠ[𝓝 ξ] σ _ hm := convex_measure_eq_lem_2408 sh hU hτ (hσ _ hm) hξ
      (by rw [hp]; exact mem_ball_self (hr _ hm)) (by have := h_step_hyp_32424 _ hm; rw [hp] at this; exact this.symm)
    simp only [D, dite_eq_left hm, hp]
    rw [(he.fun_comp f).fderiv_eq]
  refine ⟨D, fun j => ?_, key⟩
  obtain ⟨a, c, hc, C, hC, hL⟩ := norm_exists_lem_104 sh abelian_heights_eq_lem_3072 hU (F := fun _ : Unit => f) fun _ => hf
  refine polynomial_rings_prop_of_norm_lem_6 (a := a) (C := C) (fun O τ hτ => ?_) fun x hx => ?_
  · have han := (((combinatoricsGraphDef_234.coreArithmeticDef_1122 n O hτ.1).1 _ (hf.1 O τ hτ)).1.fderiv).differentiableOn
    exact (han.clm_apply (differentiableOn_const (Pi.single j 1))).congr fun ξ hξ => (key O τ hτ ξ hξ j).symm
  · have hρ : 0 < artin_galois_eq_lem_56 U.Δ (U.p x) := (mvpoly_poly_norm_iff_lem _ _).2 (hU.2.1 x hx)
    have h_supp_subset_hyp_14 := pow_pos hρ a
    have hs : 0 < min (r x hx) (c * artin_galois_eq_lem_56 U.Δ (U.p x)) := lt_min (hr x hx) (mul_pos hc hρ)
    have hL' := hL _ _ _ (polynomial_rings_prop_lem_960 (hσ x hx) isOpen_ball (ball_subset_ball (min_le_left _ _)))
      (min_le_right _ _) ()
    have hb : ‖fderiv ℂ (f ∘ σ x hx) (U.p x)‖ ≤ C / artin_galois_eq_lem_56 U.Δ (U.p x) ^ a := by
      refine norm_fderiv_le_of_lip' ℂ (by positivity) ?_
      filter_upwards [ball_mem_nhds _ hs] with ζ hζ
      rw [div_mul_eq_mul_div, le_div_iff₀' h_supp_subset_hyp_14]
      exact hL' ζ hζ
    have h1 : ‖D j x‖ ≤ C / artin_galois_eq_lem_56 U.Δ (U.p x) ^ a := by
      simp only [D, dite_eq_left hx]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rwa [Pi.norm_single, norm_one, mul_one]
    rwa [le_div_iff₀' h_supp_subset_hyp_14] at h1

end Arithmetic2.MilnorWood.MatrixLinearNs116

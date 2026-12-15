import Proofs.ConvexMeasure.MatrixLinearNs110WittSubspaceEq

noncomputable section

open Set

namespace Arithmetic2.MilnorWood.MatrixLinearNs110
open Hyperbolic (matrixNormSumDef)

private lemma matrix_linear_eq_lem_8074 {X : Type} [TopologicalSpace X] {n : ℕ} (U : MatrixLinearNs626 X n) : U.AbelianHeightsNs8 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' {x} : Set X) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  exact ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
    { toFun := fun z => (⟨z.1, trivial⟩, ⟨x, rfl⟩)
      invFun := fun p => ⟨p.1.1, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun _ => rfl⟩

private lemma cont_eq_lem_60 {X : Type} [TopologicalSpace X] {n : ℕ} (U : MatrixLinearNs626 X n)
    (hp : ContinuousOn U.p U.Ω) : ContinuousOn U.α U.Ω := by
  have hn : ContinuousOn (fun x => matrixNormSumDef (U.p x)) U.Ω :=
    continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn hp).norm.pow 2
  refine (continuousOn_const.add hn).log fun x _ => ?_
  have : 0 ≤ matrixNormSumDef (U.p x) := Finset.sum_nonneg fun i _ => by positivity
  simp only [Pi.add_apply]
  linarith

private lemma cont_prop_lem_36 {X ι : Type} [TopologicalSpace X] [Fintype ι] {s : ι → X → ℂ} {A : Set X}
    (hs : ∀ i, ContinuousOn (s i) A) : ContinuousOn (cont_measurable_norm_eq_lem s) A :=
  continuousOn_finsetSum _ fun i _ => (hs i).norm.pow 2

theorem matrix_linear_eq_lem_14096 : IsConvexMeasureEqPred90 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 common comb finite combinatoricsGraphDef_72 h_step_hyp_58884 limit n d N c X _ U y κ T σ a hU hy hA
  refine ⟨⟨c, hA.free⟩, finite n d N c X U y κ T σ a hU hy hA, combinatoricsGraphDef_72 n d N c X U y κ T σ a hU hy hA,
    ⟨c * (n + 2), fun v k r s hk hs => ?_⟩⟩
  obtain ⟨C, hC⟩ := h_step_hyp_58884 n d N c X U y κ T σ a hU hy hA v k r s hk hs
  refine ⟨C, fun x₀ hx₀ => ?_⟩
  have deriv_sum_eq_of_analytic_lem := witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X U hU.1
  have dense : U.Ω ⊆ closure {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} :=
    (common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hA.covers.1 γ).1).2.2 X id 1 (matrix_linear_eq_lem_8074 U)
  have core_arithmetic_prop_of_prime_lem_8 : U.ConvexMeasureAlgebraNs fun x => U.polynomial_rings_mem_lem_2 y κ v x + ((c * (n + 2) : ℕ) : ℝ) * U.α x := by
    have h₁ := (comb n d N c X U y κ T σ a hU hy hA v).1
    have h₂ := (comb n d N c X U y κ T σ a hU hy hA (1, 0, 0)).1
    have e : (fun x => U.polynomial_rings_mem_lem_2 y κ v x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) =
        U.polynomial_rings_mem_lem_2 y κ v + ((c * (n + 2) : ℕ) : ℝ) • U.polynomial_rings_mem_lem_2 y κ (1, 0, 0) := by
      funext x
      simp [MatrixLinearNs626.polynomial_rings_mem_lem_2]
    rw [e]
    exact Submodule.add_mem _ h₁ (Submodule.smul_mem _ _ h₂)
  have cont : ContinuousOn (fun x => cont_measurable_norm_eq_lem s x ^ (k : ℝ)⁻¹ * Real.exp (((c * (n + 2) : ℕ) : ℝ) * U.α x)) U.Ω :=
    ((cont_prop_lem_36 fun i => deriv_sum_eq_of_analytic_lem.2.2.2.2.2.1 _ (hs i).1).rpow_const fun _ _ => Or.inr (by positivity)).mul
      ((continuousOn_const.mul (cont_eq_lem_60 U deriv_sum_eq_of_analytic_lem.1)).rexp)
  exact limit n X U _ _ _ C hU.1 core_arithmetic_prop_of_prime_lem_8 cont (fun x hx => hx.1) (fun x hx => hC x hx.1 hx.2) x₀ ⟨hx₀, dense hx₀⟩

end Arithmetic2.MilnorWood.MatrixLinearNs110

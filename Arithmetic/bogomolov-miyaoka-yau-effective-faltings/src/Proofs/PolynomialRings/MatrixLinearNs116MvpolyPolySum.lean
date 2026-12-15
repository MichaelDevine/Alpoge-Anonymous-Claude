import Proofs.ConvexMeasure.MatrixLinearNs116ConvexMeasureEventually
import Proofs.PolynomialRings.MatrixLinearNs116SchemesCurves644

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace PolynomialRingsNs2294

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n}

theorem mvpoly_poly_sum_exists_lem_48 (artin_galois_iff_lem_86 : IsMvpolyPolyProdExistsPred6) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {f : X → ℂ} (hf : U.MatrixLinearNs1264 f) :
    ∃ P : Polynomial (MvPolynomial (Fin n) ℂ), ∀ x ∈ U.Ω, P.eval₂ (MvPolynomial.eval (U.p x)) (f x) = 0 ∧
      ∃ s, P.eval₂ (MvPolynomial.eval (U.p x)) s ≠ 0 := by
  obtain ⟨a, P, hP⟩ := (artin_galois_iff_lem_86 n X U hU).2.2.2 f hf
  refine ⟨P.comp (Polynomial.C (U.Δ ^ a) * Polynomial.X), fun x hx => ?_⟩
  have hΔ := hU.2.1 x hx
  have hfin := hU.2.2.2 (U.p x)
  have key : ∀ s, (P.comp (Polynomial.C (U.Δ ^ a) * Polynomial.X)).eval₂ (MvPolynomial.eval (U.p x)) s =
      ∏ z ∈ hfin.toFinset, MvPolynomial.eval (U.p x) U.Δ ^ a * (s - f z) := fun s => by
    rw [Polynomial.eval₂_comp, hP _ hΔ, finprod_mem_eq_finite_toFinset_prod _ hfin]
    simp [mul_sub, Polynomial.eval₂_pow]
  refine ⟨?_, ?_⟩
  · rw [key]
    exact Finset.prod_eq_zero (i := x) (hfin.mem_toFinset.2 ⟨hx, rfl⟩) (by simp)
  · obtain ⟨s, hs⟩ := (hfin.image f).exists_notMem
    refine ⟨s, ?_⟩
    rw [key]
    refine Finset.prod_ne_zero_iff.2 fun z hz => mul_ne_zero (pow_ne_zero _ hΔ) (sub_ne_zero.2 fun e => hs ?_)
    exact ⟨z, hfin.mem_toFinset.1 hz, e.symm⟩

theorem polynomial_rings_not_of_mvpoly_poly_lem (sh : IsMvpolyPolyDerivNeZeroPred) (artin_galois_iff_lem_86 : IsMvpolyPolyProdExistsPred6) (hU : U.IsMatrixLinearEqPred1430) {h : X → ℂ} (hh : U.MatrixLinearNs1264 h)
    {f : Fin (n + 1) → X → ℂ} (hf : ∀ i, U.MatrixLinearNs1264 (f i)) : ¬ U.Indep f h := by
  intro hind
  obtain ⟨x₀, hx₀, hh₀, -⟩ := hind 1 one_ne_zero
  let M : Subalgebra ℂ ({x // x ∈ U.Ω ∧ h x ≠ 0} → ℂ) :=
    { carrier := {u | ∃ F, U.MatrixLinearNs1264 F ∧ ∀ y, u y = F y.1}
      mul_mem' := fun ⟨F, hF, e⟩ ⟨G, hG, e'⟩ => ⟨_, polynomial_rings_eq_lem_1782 hF hG, fun y => by simp [e, e']⟩
      add_mem' := fun ⟨F, hF, e⟩ ⟨G, hG, e'⟩ => ⟨_, polynomial_rings_eq_lem_1602 hF hG, fun y => by simp [e, e']⟩
      algebraMap_mem' := fun c => ⟨_, polynomial_rings_eq_lem_2060 c, fun y => rfl⟩ }
  have hdom : ∀ u ∈ M, ∀ v ∈ M, u * v = 0 → u = 0 ∨ v = 0 := by
    rintro u ⟨F, hF, e⟩ v ⟨G, hG, e'⟩ huv
    by_contra hc
    obtain ⟨hu, core_arithmetic_eq_lem_15176⟩ := not_or.1 hc
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hu
    obtain ⟨z, hz⟩ := Function.ne_iff.1 core_arithmetic_eq_lem_15176
    obtain ⟨w, hw, h1, h2⟩ :=
      core_arithmetic_exists_lem_340 sh hU hF.1 hG.1 ⟨y.1, y.2.1, e y ▸ hy⟩ ⟨z.1, z.2.1, e' z ▸ hz⟩
    obtain ⟨w', hw', h3, h4⟩ := core_arithmetic_exists_lem_340 sh hU (schemes_curves_prop_of_matrix_lem_10 hF.1 hG.1) hh.1
      ⟨w, hw, mul_ne_zero h1 h2⟩ ⟨x₀, hx₀, hh₀⟩
    have := congrFun huv ⟨w', hw', h4⟩
    rw [Pi.mul_apply, e, e'] at this
    exact h3 this
  obtain ⟨Q, hQ, hQ'⟩ := mvpoly_poly_sum_exists_lem_16 M hdom (fun y => U.p y.1)
    (fun i => ⟨_, mvpoly_poly_eq_lem_316 (MvPolynomial.X i), fun y => by simp⟩)
    (by
      rintro u ⟨F, hF, e⟩
      obtain ⟨P, hP⟩ := mvpoly_poly_sum_exists_lem_48 artin_galois_iff_lem_86 hU.1 hF
      exact ⟨P, fun y => e y ▸ (hP y.1 y.2.1).1, ⟨x₀, hx₀, hh₀⟩, (hP x₀ hx₀).2⟩)
    (f := fun i y => f i y.1) (fun i => ⟨_, hf i, fun _ => rfl⟩) (h := fun y => h y.1) ⟨_, hh, fun _ => rfl⟩
    fun y => y.2.2
  obtain ⟨x, hx, h1, h2⟩ := hind Q hQ
  exact h2 (hQ' ⟨x, hx, h1⟩)

end PolynomialRingsNs2294

end Arithmetic2.MilnorWood.MatrixLinearNs116

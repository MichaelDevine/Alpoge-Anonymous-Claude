import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.Polynomial

namespace Arithmetic2.Hyperbolic.PolynomialRingsNs1936

theorem mvpoly_poly_exists_lem_42 {s : ℕ} {N : MvPolynomial (Fin s) ℂ} (hN : N ≠ 0)
    {c : Fin s → ℂ} {U : Set (Fin s → ℂ)} (hU : U ∈ nhds c) :
    ∃ y ∈ U, MvPolynomial.eval y N ≠ 0 := by
  by_contra! h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine hN (MvPolynomial.funext_set (fun i ↦ Metric.ball (c i) ε)
    (fun i ↦ infinite_of_mem_nhds (c i) (Metric.ball_mem_nhds (c i) hε)) fun x hx ↦ ?_)
  rw [map_zero]
  exact h x (hball (by rwa [ball_pi c hε]))

end Arithmetic2.Hyperbolic.PolynomialRingsNs1936

import Proofs.PolynomialRings.MatrixLinearNs116MvpolyPolySum
import Proofs.PolynomialRings.MatrixLinearNs116PolyEqZero

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace PolynomialRingsNs2294

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n}

private theorem mvpoly_poly_exists_lem_84 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMatrixLinearEqPred1430) {f : Fin n → X → ℂ} {h g : X → ℂ}
    (hf : ∀ i, U.ComplexAnalyticNs154 (f i)) (hh : U.ComplexAnalyticNs154 h) (hg : U.ComplexAnalyticNs154 g) (hg₀ : ∃ x ∈ U.Ω, g x ≠ 0) (hi : U.Indep f h)
    {q : MvPolynomial (Fin n) ℂ} (hq : q ≠ 0) :
    ∃ x ∈ U.Ω, h x ≠ 0 ∧ g x ≠ 0 ∧ MvPolynomial.eval (fun i => f i x / h x) q ≠ 0 := by
  obtain ⟨-, -, -, -, -, hc, hd, -⟩ := sh n X U hU.1
  obtain ⟨x, hx, hhx, h_ideal_hyp_46⟩ := hi q hq
  have h1 : ContinuousWithinAt (fun y => MvPolynomial.eval (fun i => f i y / h y) q) U.Ω x :=
    (mvpoly_poly_eq_lem_712 q).continuous.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_pi.2 fun i => (hc _ (hf i) x hx).div (hc _ hh x hx) hhx)
  have h2 := eventually_nhdsWithin_iff.1 (((hc _ hh x hx).eventually (isOpen_ne.mem_nhds hhx)).and
    (h1.eventually (isOpen_ne.mem_nhds h_ideal_hyp_46)))
  obtain ⟨y, hy, hy'⟩ :=
    ((mem_closure_iff_frequently.1 ((hd hU.2.isPreconnected g hg hg₀).1 hx)).and_eventually h2).exists
  exact ⟨y, hy.1, (hy' hy.1).1, hy.2, (hy' hy.1).2⟩

end PolynomialRingsNs2294

open PolynomialRingsNs2294 in
theorem polynomial_rings_eq_lem_2724 : IsArtinGaloisEqPred292 := by
  intro sh artin_galois_iff_lem_86 n X _ U h hU hh
  refine ⟨fun f hf => polynomial_rings_not_of_mvpoly_poly_lem sh artin_galois_iff_lem_86 hU hh hf, fun f g g' hf hi hg hg' hg₀ => ?_⟩
  have h_lin_indep_not_hyp := polynomial_rings_not_of_mvpoly_poly_lem sh artin_galois_iff_lem_86 hU (polynomial_rings_eq_lem_1782 hh hg')
    (f := Fin.cons (fun x => g x * h x) fun i x => f i x * g' x)
    (Fin.cases (polynomial_rings_eq_lem_1782 hg hh) fun i => polynomial_rings_eq_lem_1782 (hf i) hg')
  simp only [MatrixLinearNs626.Indep, not_forall, not_exists, not_and, not_not] at h_lin_indep_not_hyp
  obtain ⟨Q, hQ, hz⟩ := h_lin_indep_not_hyp
  obtain ⟨P, hP, y, hy⟩ := poly_eq_zero_of_mvpoly_lem_4 (Y := {x // x ∈ U.Ω ∧ h x ≠ 0 ∧ g' x ≠ 0})
    (fun y i => f i y / h y) (fun y => g y / g' y) (fun q hq => by
      obtain ⟨x, hx, h1, h2, h3⟩ := mvpoly_poly_exists_lem_84 sh hU (fun i => (hf i).1) hh.1 hg'.1 hg₀ hi hq
      exact ⟨⟨x, hx, h1, h2⟩, h3⟩) hQ (by
      rintro ⟨x, hx, h1, h2⟩
      refine Eq.trans (congrArg (MvPolynomial.eval · Q) (funext fun i => ?_)) (hz x hx (mul_ne_zero h1 h2))
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        field_simp
      · simp only [Fin.cons_succ]
        field_simp)
  exact ⟨P, fun x hx h1 h2 => hP ⟨x, hx, h1, h2⟩, y, y.2.1, y.2.2.1, y.2.2.2, hy⟩

end Arithmetic2.MilnorWood.MatrixLinearNs116

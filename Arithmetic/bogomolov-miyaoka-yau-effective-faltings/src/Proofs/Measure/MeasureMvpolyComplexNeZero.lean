import Proofs.Measure.MeasureMvpolyPolyNeZero2
import Proofs.Measure.MeasureMvpolyPolyNeZero3

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs6783

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n}

private theorem mvpoly_eval_ne_zero_of_complex_lem_4 (sh : mvpolyComplexDerivDef_4) (hU : U.auxDef_10289) {f : Fin n → X → ℂ} {h g : X → ℂ}
    (hf : ∀ i, U.aux_sym_8435 (f i)) (hh : U.aux_sym_8435 h) (hg : U.aux_sym_8435 g) (hg₀ : ∃ x ∈ U.Ω, g x ≠ 0) (hi : U.Indep f h)
    {q : MvPolynomial (Fin n) ℂ} (hq : q ≠ 0) :
    ∃ x ∈ U.Ω, h x ≠ 0 ∧ g x ≠ 0 ∧ MvPolynomial.eval (fun i => f i x / h x) q ≠ 0 := by
  obtain ⟨-, -, -, -, -, hc, hd, -⟩ := sh n X U hU.1
  obtain ⟨x, hx, hhx, h_step_14307⟩ := hi q hq
  have h1 : ContinuousWithinAt (fun y => MvPolynomial.eval (fun i => f i y / h y) q) U.Ω x :=
    (complex_deriv_of_mvpoly_lem_6 q).continuous.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_pi.2 fun i => (hc _ (hf i) x hx).div (hc _ hh x hx) hhx)
  have h2 := eventually_nhdsWithin_iff.1 (((hc _ hh x hx).eventually (isOpen_ne.mem_nhds hhx)).and
    (h1.eventually (isOpen_ne.mem_nhds h_step_14307)))
  obtain ⟨y, hy, hy'⟩ :=
    ((mem_closure_iff_frequently.1 ((hd hU.2.isPreconnected g hg hg₀).1 hx)).and_eventually h2).exists
  exact ⟨y, hy.1, (hy' hy.1).1, hy.2, (hy' hy.1).2⟩

end AuxNs6783

open AuxNs6783 in
theorem aux_lem_12341 : auxDef_1979 := by
  intro sh aux_sym_1372 n X _ U h hU hh
  refine ⟨fun f hf => of_complex_lem_35 sh aux_sym_1372 hU hh hf, fun f g g' hf hi hg hg' hg₀ => ?_⟩
  have h_step_32633 := of_complex_lem_35 sh aux_sym_1372 hU (aux_lem_8303 hh hg')
    (f := Fin.cons (fun x => g x * h x) fun i x => f i x * g' x)
    (Fin.cases (aux_lem_8303 hg hh) fun i => aux_lem_8303 (hf i) hg')
  simp only [aux_sym_2191.Indep, not_forall, not_exists, not_and, not_not] at h_step_32633
  obtain ⟨Q, hQ, hz⟩ := h_step_32633
  obtain ⟨P, hP, y, hy⟩ := aux_ne_zero_lem_754 (Y := {x // x ∈ U.Ω ∧ h x ≠ 0 ∧ g' x ≠ 0})
    (fun y i => f i y / h y) (fun y => g y / g' y) (fun q hq => by
      obtain ⟨x, hx, h1, h2, h3⟩ := mvpoly_eval_ne_zero_of_complex_lem_4 sh hU (fun i => (hf i).1) hh.1 hg'.1 hg₀ hi hq
      exact ⟨⟨x, hx, h1, h2⟩, h3⟩) hQ (by
      rintro ⟨x, hx, h1, h2⟩
      refine Eq.trans (congrArg (MvPolynomial.eval · Q) (funext fun i => ?_)) (hz x hx (mul_ne_zero h1 h2))
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        field_simp
      · simp only [Fin.cons_succ]
        field_simp)
  exact ⟨P, fun x hx h1 h2 => hP ⟨x, hx, h1, h2⟩, y, y.2.1, y.2.2.1, y.2.2.2, hy⟩

end aux_sym_5167.aux_sym_7962.AuxNs362

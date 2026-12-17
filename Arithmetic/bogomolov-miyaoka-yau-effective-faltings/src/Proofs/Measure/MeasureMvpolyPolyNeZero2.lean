import Proofs.Measure.MeasureComplexDeriv7
import Proofs.Measure.MeasureMvpolyPoly18

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs6783

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n}

theorem aux_lem_28684 (aux_sym_1372 : mvpolyPolyComplexDef_21) (hU : U.mvpolyEvalDef_9) {f : X → ℂ} (hf : U.AuxNs3221 f) :
    ∃ P : Polynomial (MvPolynomial (Fin n) ℂ), ∀ x ∈ U.Ω, P.eval₂ (MvPolynomial.eval (U.p x)) (f x) = 0 ∧
      ∃ s, P.eval₂ (MvPolynomial.eval (U.p x)) s ≠ 0 := by
  obtain ⟨a, P, hP⟩ := (aux_sym_1372 n X U hU).2.2.2 f hf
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

theorem of_complex_lem_35 (sh : mvpolyComplexDerivDef_4) (aux_sym_1372 : mvpolyPolyComplexDef_21) (hU : U.auxDef_10289) {h : X → ℂ} (hh : U.AuxNs3221 h)
    {f : Fin (n + 1) → X → ℂ} (hf : ∀ i, U.AuxNs3221 (f i)) : ¬ U.Indep f h := by
  intro hind
  obtain ⟨x₀, hx₀, hh₀, -⟩ := hind 1 one_ne_zero
  let M : Subalgebra ℂ ({x // x ∈ U.Ω ∧ h x ≠ 0} → ℂ) :=
    { carrier := {u | ∃ F, U.AuxNs3221 F ∧ ∀ y, u y = F y.1}
      mul_mem' := fun ⟨F, hF, e⟩ ⟨G, hG, e'⟩ => ⟨_, aux_lem_8303 hF hG, fun y => by simp [e, e']⟩
      add_mem' := fun ⟨F, hF, e⟩ ⟨G, hG, e'⟩ => ⟨_, aux_lem_7519 hF hG, fun y => by simp [e, e']⟩
      algebraMap_mem' := fun c => ⟨_, of_complex_lem_250 c, fun y => rfl⟩ }
  have hdom : ∀ u ∈ M, ∀ v ∈ M, u * v = 0 → u = 0 ∨ v = 0 := by
    rintro u ⟨F, hF, e⟩ v ⟨G, hG, e'⟩ huv
    by_contra hc
    obtain ⟨hu, aux_sym_6589⟩ := not_or.1 hc
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hu
    obtain ⟨z, hz⟩ := Function.ne_iff.1 aux_sym_6589
    obtain ⟨w, hw, h1, h2⟩ :=
      aux_ne_zero_lem_272 sh hU hF.1 hG.1 ⟨y.1, y.2.1, e y ▸ hy⟩ ⟨z.1, z.2.1, e' z ▸ hz⟩
    obtain ⟨w', hw', h3, h4⟩ := aux_ne_zero_lem_272 sh hU (aux_sym_8660 hF.1 hG.1) hh.1
      ⟨w, hw, mul_ne_zero h1 h2⟩ ⟨x₀, hx₀, hh₀⟩
    have := congrFun huv ⟨w', hw', h4⟩
    rw [Pi.mul_apply, e, e'] at this
    exact h3 this
  obtain ⟨Q, hQ, hQ'⟩ := aux_lem_4896 M hdom (fun y => U.p y.1)
    (fun i => ⟨_, mvpoly_eval_of_complex_lem_5 (MvPolynomial.X i), fun y => by simp⟩)
    (by
      rintro u ⟨F, hF, e⟩
      obtain ⟨P, hP⟩ := aux_lem_28684 aux_sym_1372 hU.1 hF
      exact ⟨P, fun y => e y ▸ (hP y.1 y.2.1).1, ⟨x₀, hx₀, hh₀⟩, (hP x₀ hx₀).2⟩)
    (f := fun i y => f i y.1) (fun i => ⟨_, hf i, fun _ => rfl⟩) (h := fun y => h y.1) ⟨_, hh, fun _ => rfl⟩
    fun y => y.2.2
  obtain ⟨x, hx, h1, h2⟩ := hind Q hQ
  exact h2 (hQ' ⟨x, hx, h1⟩)

end AuxNs6783

end aux_sym_5167.aux_sym_7962.AuxNs362

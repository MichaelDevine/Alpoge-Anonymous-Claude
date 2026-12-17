import Proofs.MvPolynomial.MvpolyPolyComplex22
import Proofs.MvPolynomial.MvpolyPolyComplexLe4
import Proofs.MvPolynomial.MvpolyPolyComplexDefs

noncomputable section

open Set

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661
open AuxNs5459 (AuxStruct22)

open AuxNs672 in
theorem aux_lem_14921 : auxDef_8060 := by
  intro l k d m B _ U u E hk hU hu hE h
  obtain ⟨Q, hQ⟩ := aux_lem_26260 l hU hE
  have hΔ : ∀ ξ : AuxStruct22 2, MvPolynomial.eval ξ (MvPolynomial.rename (fun _ => 0) U.Δ * Q) ≠ 0 ↔
      MvPolynomial.eval (aux_sym_363 ξ) U.Δ ≠ 0 ∧ ∀ x ∈ U.aux_sym_124 (aux_sym_363 ξ), ∑ i, E i x * ξ 1 ^ (i : ℕ) ≠ 0 := fun ξ => by
    rw [map_mul, mvpoly_eval_eq_of_complex_lem_18, mul_ne_zero_iff]
    exact and_congr_right (hQ ξ)
  have hs : mvpolyComplexEvalDef_18 U u (MvPolynomial.rename (fun _ => 0) U.Δ * Q) := fun ξ hξ =>
    ⟨((hΔ ξ).1 hξ).1, fun x hx => (h x hx.1).2 _ (((hΔ ξ).1 hξ).2 x hx)⟩
  have ht : ∀ v : AuxStruct22 1, MvPolynomial.eval v U.Δ ≠ 0 →
      ∃ t, MvPolynomial.eval ![v 0, t] (MvPolynomial.rename (fun _ => 0) U.Δ * Q) ≠ 0 := fun v aux_sym_6589 =>
    (complex_sum_ne_zero_lem hU (fun x hx => (h x hx).1) v).imp fun t ht => (hΔ _).2 (by rw [eq_of_complex_lem_77]; exact ⟨aux_sym_6589, ht⟩)
  have h₀ : MvPolynomial.rename (fun _ => 0) U.Δ * Q ≠ 0 := fun e => by
    obtain ⟨v, aux_sym_6589⟩ := AuxNs362.eval_ne_zero_lem_2 hU.1
    obtain ⟨t, ht⟩ := ht v aux_sym_6589
    exact ht (by rw [e, map_zero])
  have hu' := fun p => (hu p).1
  refine ⟨mvpolyComplexEvalDef_17 U u _, ⟨hU, aux_lem_7686 l hk hU hu' hs h₀, continuous_fst.continuousOn,
    fun z hz => ⟨hz.1, rfl⟩, fun x hx => ?_⟩, fun _ => rfl, of_mvpoly_complex_lem_53 hk (aux_lem_21272 l hk hU hu' hs h₀) fun p =>
      mvpoly_of_complex_lem (hu p) (of_complex_lem_489 l hk hU hu' hs h₀ (hu' p)), fun f hf => of_complex_lem_489 l hk hU hu' hs h₀ hf,
    fun z hz => ((hΔ _).1 hz.2.1).2 z.1 ⟨hz.1, (eq_of_complex_lem_77 _ _).symm⟩, rfl⟩
  obtain ⟨t, ht⟩ := ht _ (hU.2.1 x hx)
  exact aeval_ne_zero_lem_27 ht

end aux_sym_5167.aux_sym_7962.aux_sym_3661

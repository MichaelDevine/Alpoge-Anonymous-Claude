module
public import Proofs.PolynomialRings.PolynomialRingsNs1968MvpolyPoly318

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs1262

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {σ σ' : Type} {f : σ → σ'} (hf : Function.Injective f) {g : ℕ} {H : MvPolynomial σ ℤ}
    (hH : Bounded2 g H) : Bounded2 g (rename f H) := by
  classical
  refine ⟨(totalDegree_rename_le f H).trans hH.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hH.2

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (h : g ≤ g') (hH : Bounded2 g H) :
    Bounded2 g' H :=
  ⟨hH.1.trans h, hH.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

end PolynomialRingsNs1262

open PolynomialRingsNs1262 in
theorem polynomial_rings_eq_lem_6982 : PolynomialRingsNs1262 := by
  intro g g' τ τ' K K' _ _ φ e y y' x he hy hg hx
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_45232⟩ := hx
  refine ⟨rename (Option.map e) H, ?_, witt_subspace_prop_of_mvpoly_poly_lem_190 hg (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (Option.map_injective he) h_step_hyp_60686), ?_⟩
  · exact fun h => h_ne_zero_hyp_280 (rename_injective _ (Option.map_injective he) (h.trans (map_zero _).symm))
  · have h_eq_hyp_9734 : ((fun o : Option τ' => o.elim (φ x) y') ∘ Option.map e) = φ ∘ fun o : Option τ => o.elim x y := by
      funext o
      cases o with
      | none => rfl
      | some t => exact hy t
    rw [aeval_rename, h_eq_hyp_9734]
    have h := AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℤ) (fun o : Option τ => o.elim x y) φ.toIntAlgHom) H
    simp only [AlgHom.comp_apply, h_step_hyp_45232, map_zero] at h
    exact h.symm

end Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968

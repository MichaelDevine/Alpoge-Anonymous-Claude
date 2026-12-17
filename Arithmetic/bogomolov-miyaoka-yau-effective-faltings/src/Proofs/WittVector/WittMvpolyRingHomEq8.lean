module
public import Proofs.WittVector.WittNumberFieldMvpoly18

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243

namespace AuxNs1683

theorem witt_coeff_eq_of_mvpoly_lem_2 {R S σ : Type} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime]
    (f : R →+* WittVector p S) (z : σ → WittVector p S) (P : MvPolynomial σ R) :
    (eval₂ f z P).coeff 0 = eval₂ (WittVector.constantCoeff.comp f) (fun a => (z a).coeff 0) P := by
  have h := hom_eval₂ P f WittVector.constantCoeff z
  simpa [WittVector.constantCoeff_apply] using h

theorem coeff_eval_of_witt_lem_4 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β : Type} (hn : 0 < n)
    (den : MvPolynomial α (WittVector p K)) (y : α ⊕ β → WittVector p K) :
    ev K (fun _ : α ⊕ β => n) y ((wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p _ K (.inl a)) den).coeff 0) =
      (eval (y ∘ Sum.inl) den).coeff 0 := by
  rw [wittMvpolyRingHomDef, coe_eval₂Hom, witt_coeff_eq_of_mvpoly_lem_2, ← AlgHom.coe_toRingHom, hom_eval₂, MvPolynomial.eval,
    coe_eval₂Hom, witt_coeff_eq_of_mvpoly_lem_2]
  congr 1
  · ext c
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]
  · funext a
    simp only [aux_sym_3790, WittVector.coeff_mk, hn, dite_true, ev, Function.comp_apply, AlgHom.coe_toRingHom]
    exact aeval_X _ _

end AuxNs1683

open AuxNs1683 in
theorem aux_lem_30854 : AuxNs1683 := by
  intro p _ K _ n α β den x hn hx h_step_36098
  have key := congrArg (ev K (fun _ : α ⊕ β => n) (Sum.elim x 0)) h_step_36098
  rw [aux_sym_5221, map_pow, coeff_eval_of_witt_lem_4 p K n hn, map_zero] at key
  exact pow_ne_zero _ hx key

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867

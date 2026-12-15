module
public import Proofs.WittSubspace.WittSubspaceNs1034MvpolyPolyEq

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

namespace WittSubspaceNs260

theorem witt_coeff_eq_of_mvpoly_lem_10 {R S σ : Type} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime]
    (f : R →+* WittVector p S) (z : σ → WittVector p S) (P : MvPolynomial σ R) :
    (eval₂ f z P).coeff 0 = eval₂ (WittVector.constantCoeff.comp f) (fun a => (z a).coeff 0) P := by
  have h := hom_eval₂ P f WittVector.constantCoeff z
  simpa [WittVector.constantCoeff_apply] using h

theorem coeff_eq_of_witt_mvpoly_lem_36 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β : Type} (hn : 0 < n)
    (den : MvPolynomial α (WittVector p K)) (y : α ⊕ β → WittVector p K) :
    ev K (fun _ : α ⊕ β => n) y ((wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p _ K (.inl a)) den).coeff 0) =
      (eval (y ∘ Sum.inl) den).coeff 0 := by
  rw [wittMvpolyPolyDef_6, coe_eval₂Hom, witt_coeff_eq_of_mvpoly_lem_10, ← AlgHom.coe_toRingHom, hom_eval₂, MvPolynomial.eval,
    coe_eval₂Hom, witt_coeff_eq_of_mvpoly_lem_10]
  congr 1
  · ext c
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]
  · funext a
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, hn, dite_true, ev, Function.comp_apply, AlgHom.coe_toRingHom]
    exact aeval_X _ _

end WittSubspaceNs260

open WittSubspaceNs260 in
theorem witt_subspace_eq_lem_3316 : WittSubspaceNs260 := by
  intro p _ K _ n α β den x hn hx h_step_hyp_40868
  have key := congrArg (ev K (fun _ : α ⊕ β => n) (Sum.elim x 0)) h_step_hyp_40868
  rw [coeffDef_64, map_pow, coeff_eq_of_witt_mvpoly_lem_36 p K n hn, map_zero] at key
  exact pow_ne_zero _ hx key

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034

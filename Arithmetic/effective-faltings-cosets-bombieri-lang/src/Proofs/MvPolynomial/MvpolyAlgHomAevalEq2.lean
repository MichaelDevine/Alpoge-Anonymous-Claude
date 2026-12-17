module
public import Proofs.MvPolynomial.Mvpoly

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open MvPolynomial

variable {F : Type} [Field F]

private theorem alg_hom_aeval_eq_of_mvpoly_lem_25 (x : Fin 2 → F) (p : MvPolynomial (Fin 2) F) :
    aeval (algebraMap F (AlgebraicClosure F) ∘ x) p = algebraMap F (AlgebraicClosure F) (eval x p) := by
  rw [aeval_algebraMap_apply, ← coe_aeval_eq_eval]
  rfl

private theorem AuxNs2124.aux_eq_zero_lem_1027 {δ : ℕ} (f : AuxNs2124 F δ) (x : Fin 2 → F)
    (hx : f.lift x = 0) : x = 0 := by
  have aux_sym_6647 := f.coprime (algebraMap F (AlgebraicClosure F) ∘ x) fun e => by
    rw [alg_hom_aeval_eq_of_mvpoly_lem_25]
    have he : f.lift x e = 0 := by rw [hx]; rfl
    simp only [AuxNs2124.lift] at he
    rw [he, map_zero]
  funext e
  have he := congrFun aux_sym_6647 e
  simpa using he

theorem aux_lem_6535 : auxDef_8208 := fun _ _ _ f x hx hlift => hx (f.aux_eq_zero_lem_1027 x hlift)

end aux_sym_5167.AuxNs1607

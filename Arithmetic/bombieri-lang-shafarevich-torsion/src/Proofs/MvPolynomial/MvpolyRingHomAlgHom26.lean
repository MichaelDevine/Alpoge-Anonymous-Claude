import Proofs.MvPolynomial.MvpolyDetCard

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 AuxNs3991
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)

namespace AuxNs4781

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

abbrev aux_sym_195 : (γ ⊕ Fin s) ⊕ Fin r → γ ⊕ aux_sym_758 s r φ :=
  Sum.elim (Sum.elim Sum.inl fun a => .inr (.inl (.inl a))) fun b => .inr (.inl (.inr b))

theorem eq_of_mvpoly_lem (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p + q) = subst c p + subst c q :=
  map_add _ p q

theorem eq_of_mvpoly_lem_2 (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p * q) = subst c p * subst c q :=
  map_mul _ p q

theorem eval_lem_30 (c : γ → R) (x : aux_sym_758 s r φ → R) (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => aux_sym_636 c x (aux_sym_271 l)) (subst c P) =
      aux_sym_636 c x (rename aux_sym_195 (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst, aux_sym_636]
  | add p q hp hq => simp only [eq_of_mvpoly_lem, map_add, hp, hq]
  | mul_X p v hp =>
    simp only [eq_of_mvpoly_lem_2, map_mul, hp]
    congr 1
    rcases v with g | l | l <;> simp [subst, aux_sym_636, aux_sym_271, aux_sym_195]

theorem mvpoly_eval_lem_24 (c : γ → R) (x : aux_sym_758 s r φ → R) (j : Fin r)
    (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => aux_sym_636 c x (aux_sym_271 l)) (pderiv (Sum.inr j) (subst c P)) =
      aux_sym_636 c x (rename aux_sym_195 (pderiv (Sum.inr j)
        (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P))) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [eq_of_mvpoly_lem, map_add, hp, hq]
  | mul_X p v hp =>
    have hX : eval (fun l => aux_sym_636 c x (aux_sym_271 l)) (pderiv (Sum.inr j) (subst c (X v))) =
        aux_sym_636 c x (rename aux_sym_195 (pderiv (Sum.inr j)
          (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm (X v)))) := by
      rcases v with g | l | l <;> simp [subst, aux_sym_636, aux_sym_271, aux_sym_195, pderiv_X, Pi.single_apply]
    simp only [eq_of_mvpoly_lem_2, map_mul, pderiv_mul, map_add, hp, hX, eval_lem_30]

end AuxNs4781

open AuxNs4781 in
theorem aux_lem_17756 : AuxNs4781 := by
  intro s r φ R _ 𝓛 c x
  simp only [aux_sym_343, auxDef_3176]
  rw [RingHom.map_det, AlgHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  exact mvpoly_eval_lem_24 c x j (𝓛.ρ i)

end aux_sym_5167.AuxNs1036

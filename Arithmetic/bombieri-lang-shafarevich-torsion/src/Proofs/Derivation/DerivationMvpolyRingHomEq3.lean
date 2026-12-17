import Proofs.MvPolynomial.MvpolyDetCard

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 AuxNs3991
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)

namespace AuxNs649

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

theorem eval_lem_30 (c : γ → R) (x : aux_sym_758 s r φ → R) (w : Fin s ⊕ Fin r → R)
    (hw : ∀ l, w l = aux_sym_636 c x (aux_sym_271 (γ := γ) (φ := φ) l))
    (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval w (subst c Q) = aux_sym_636 c x (rename (Sum.map id Sum.inl) Q) := by
  have h : (eval w).comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom =
      (aux_sym_636 c x).comp (rename (R := ℤ) (Sum.map id (Sum.inl : Fin s ⊕ Fin r → aux_sym_758 s r φ))).toRingHom :=
    MvPolynomial.ringHom_ext (fun a => by simp [aux_sym_636]) fun i => by
      rcases i with g | l
      · simp [aux_sym_636]
      · simp [hw l, aux_sym_271, aux_sym_636]
  exact RingHom.congr_fun h Q

theorem mvpoly_lem_166 [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (i : γ ⊕ (Fin s ⊕ Fin r)) :
    pderiv l (subst c (X i : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ)) =
      subst c (pderiv (Sum.inr l) (X i)) := by
  rcases i with g | m
  · simp [subst, pderiv_X]
  · by_cases h : m = l
    · subst h; simp [subst, pderiv_X]
    · simp [subst, pderiv_X, h]

theorem mvpoly_lem_10 [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    pderiv l (subst c Q) = subst c (pderiv (Sum.inr l) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq =>
    simp only [subst] at hp hq ⊢
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX := mvpoly_lem_166 c l i
    simp only [subst] at hp hX ⊢
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, hp, hX]

end AuxNs649

open AuxNs649 in
theorem aux_lem_5807 : AuxNs649 := by
  intro s r φ R _ 𝓛 c x z hx hν i
  classical
  rcases i with ⟨i, _ | a⟩
  · exact eval_lem_30 c x z.x hx (𝓛.ρ i)
  · simp only [aux_decl_31, mvpolyDef_61, Option.elim, map_sum, map_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hx, hν, mvpoly_lem_10, eval_lem_30 c x z.x hx]

end aux_sym_5167.AuxNs1036

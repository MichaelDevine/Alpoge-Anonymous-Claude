import Proofs.Polynomial.PolyRingHomComplex2
import Proofs.MvPolynomial.MvpolyPolyComplexLe10
import Proofs.MvPolynomial.MvpolyPolyFinsetLe2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.K.AuxNs6209
open MvPolynomial aux_sym_4729.AuxNs924

theorem aux_sym_638 (K : Type) [Field K] : aux_sym_7508 K fun α β _ _ R => ∀ (a : α) (b : β), auxDef_6426 K R a → aux_sym_9152 K R a b → auxDef_6426 K (A 1 R) b := by
  intro α β _ _ R g n _ a b h r j
  obtain ⟨P, s, e, t, e'⟩ := r j
  have l : R + 2 ≤ aux_sym_9569 R := (Nat.le_mul_self _).trans (aux_le_lem_4 R)
  have q := of_mvpoly_card_lem_2 (σ := Unit) (τ := AuxNs165.ι K α ⊕ Unit) (R := aux_sym_9569 R) (f := Sum.elim (fun i => C (AuxNs165.e (K := K) a i)) X) (T := P)
    (by simp; omega) (by unfold aux_decl_368 at n; simp; omega) (by omega)
    (Sum.forall.2 ⟨fun i => mvpoly_lem_295 (aux_sym_8505 (h i) (aux_le_lem_10351 R)), aux_sym_10128 (by omega)⟩) (aux_sym_2248 s (aux_le_lem_10351 R))
  obtain ⟨p, p1, p2, aux_sym_838⟩ := aux_sym_3790 (bind₁ (Sum.elim (fun i => C (AuxNs165.e (K := K) a i)) X) (P : MvPolynomial (AuxNs165.ι K α ⊕ Unit) K))
  have v : ∀ u : K, p.eval u = ev (a, u) P := fun u => (aux_sym_838 u).trans ((eval₂Hom_bind₁ _ _ _ _).trans
    (congrArg (eval₂Hom _ · P) (funext (Sum.forall.2 ⟨fun i => eval₂Hom_C _ _ _, fun i => eval₂Hom_X' _ _ _⟩))))
  have := aux_sym_1293 ((show 2 ≤ aux_sym_9569 R by omega).trans (aux_sym_2349 28 _)) (fun z => e' (by rw [← v, z, Polynomial.eval_zero])) (p1.trans q.1)
    (fun i => p2 i ▸ q.2 _) ((v _).trans e)
  rw [← Function.iterate_add_apply, ← Function.iterate_succ_apply] at this
  exact aux_sym_8505 this (aux_le_lem_5047 g)
theorem aux_sym_152 {R : ℕ} {z : ℂ} (l : 2 ≤ R) (h : aux_sym_1701 R z) : aux_sym_1701 (aux_sym_9569^[4] (aux_sym_9569^[4] R)) z.re :=
  aux_sym_7484 Complex.ofRealHom ((complex_eq_lem_451 z).symm.subst (motive := aux_sym_1701 _) (aux_lem_24486 (aux_lem_16060 h (aux_sym_2284 _ h) l)
    (aux_sym_8505 (aux_lem_4805 (aux_lem_17504 (by simpa using Int.ofNat_le.2 l) (by omega))) (aux_sym_2349 4 R)) (l.trans (aux_sym_2349 4 R))))
theorem aux_sym_8548 : complexDef_149 := ⟨aux_sym_638 ℂ, aux_sym_638 ℝ, fun R z g => by
  have l : 2 ≤ R := by unfold aux_sym_6058 at g; omega
  have i : aux_sym_1701 R Complex.I := aux_lem_185 l
  refine ⟨fun h => Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun h => ?_⟩
  · have := aux_sym_152 l h
    rw [← Function.iterate_add_apply] at this
    exact aux_sym_8505 this (aux_le_lem_5047 g)
  · have := aux_sym_152 (l.trans (aux_sym_2349 4 R)) (aux_lem_24486 h (aux_sym_2284 (starRingEnd ℂ) i) l)
    rw [← aux_eq_lem_11928, ← Function.iterate_add_apply, ← Function.iterate_add_apply] at this
    exact aux_sym_8505 this (aux_le_lem_5047 g)
  · have := aux_lem_16060 (aux_sym_8505 (aux_sym_2284 Complex.ofRealHom (h (0 : Fin 2))) (aux_sym_2349 4 R))
      (aux_lem_24486 (aux_sym_2284 Complex.ofRealHom (h (1 : Fin 2))) i l) (l.trans (aux_sym_2349 4 R))
    rw [← Function.iterate_add_apply] at this
    exact aux_sym_8505 ((Complex.re_add_im z).subst (motive := aux_sym_1701 _) this) (aux_le_lem_5047 g)⟩

end aux_sym_4729.K.AuxNs6209

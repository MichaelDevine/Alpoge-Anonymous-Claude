import Proofs.MvPolynomial.MvpolyPolyMatrixIff8
import Proofs.MvPolynomial.MvpolyPolyMatrix115

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace AuxNs5875.aux_sym_8996
open MvPolynomial Set aux_sym_4729.K.AuxNs3201
variable {Ω m : Type} [Fintype m] (x : Ω → m → ℂ)
theorem aux_sym_23 (he : ∀ R, ∃ h, AuxNs106 ℂ R h) (N : ℕ) : ∃ c, ∀ φ (P : Ideal (MvPolynomial (Option m) ℂ)), P.IsPrime → zeroLocus ℂ P = range (aux_decl_598 x φ) →
    AuxNs297 x φ N → ∀ z, (∀ R : MvPolynomial (Option m) ℂ, R.totalDegree ≤ c → (∀ v, aeval (aux_decl_598 x φ v) R = 0) → aeval z R = 0) →
      z ∈ range (aux_decl_598 x φ) := by
  obtain ⟨T, t⟩ := IsNoetherian.noetherian (vanishingIdeal ℂ {z : Option m → ℂ | z ∘ some ∈ range x})
  obtain ⟨e, e1, e2⟩ : ∃ e, N + 3 ≤ e ∧ ∀ f ∈ T, f.totalDegree ≤ e := ⟨_, le_self_add, fun f u => le_add_left (Finset.le_sup u)⟩
  generalize hr : Fintype.card (Option m) = r
  obtain ⟨k, K⟩ := he (r + e ^ 8 ^ r * (e ^ 8 ^ r + e ^ 8 ^ r + e ^ 8 ^ r))
  refine ⟨k + e ^ 8 ^ r, fun φ P p z ⟨R, d, aux_sym_6612, s, v, n⟩ y h => ?_⟩
  have mp : ∀ f, f ∈ P ↔ ∀ v, aeval (aux_decl_598 x φ v) f = 0 := fun f => by
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P, z, mem_vanishingIdeal_iff, forall_mem_range]
  obtain ⟨Q, q, le⟩ := Ideal.exists_minimalPrimes_le (I := .span (insert R T) ⊔ ⊥) (J := P) (sup_le (Ideal.span_le.2 (insert_subset
    ((mp R).2 aux_sym_6612) fun f u => (mp f).2 fun v => mem_vanishingIdeal_iff.1 (t.le (Ideal.subset_span u)) _ ⟨v, rfl⟩)) bot_le)
  have := q.1.1
  obtain ⟨r', r1, aux_sym_10535⟩ := (aux_decl_49 (mvpoly_ideal_lem_11.mono (show 1 ≤ e by omega)) (forall_mem_insert.2 ⟨by omega, e2⟩) (by omega)).2 Q q
  rw [hr] at r1 aux_sym_10535
  have l := le_sup_left.trans q.1.2
  have aux_sym_1009 : ∀ a v, aeval (aux_decl_598 x φ v) (rename some a) = eval (x v) a := fun a v => by rw [aeval_rename]; rfl
  obtain ⟨i, u⟩ : ∃ i, eval (x v) ((optionEquivLeft ℂ m R).coeff i) ≠ 0 := by_contra fun u => n (by
    change eval (fun o => Option.elim o s (x v)) R = 0
    rw [optionEquivLeft_elim_eval, show Polynomial.map (eval (x v)) (optionEquivLeft ℂ m R) = 0 from Polynomial.ext fun i =>
      (Polynomial.coeff_map _ i).trans (not_not.1 fun w => u ⟨i, w⟩), Polynomial.eval_zero])
  have l' : P ≤ Q := aux_lem_22144 le (fun a w => l (Ideal.span_mono (subset_insert _ _) (t.ge (mem_vanishingIdeal_iff.2 fun y ⟨v, w'⟩ => by
    rw [aeval_rename, ← w', ← (mp _).1 w v, aux_sym_1009]; rfl)))) (l (Ideal.subset_span (mem_insert _ _)))
      fun w => u ((aux_sym_1009 _ v).symm.trans ((mp _).1 (le w) v))
  rw [← z]
  refine zeroLocus_anti_mono (l'.trans (aux_sym_8372 K aux_sym_10535 (le_add_right r1) le_add_self).le) ?_
  rw [aux_sym_9554, zeroLocus_span]
  exact fun f w => h f w.2 ((mp f).1 (le w.1))
end AuxNs5875.aux_sym_8996

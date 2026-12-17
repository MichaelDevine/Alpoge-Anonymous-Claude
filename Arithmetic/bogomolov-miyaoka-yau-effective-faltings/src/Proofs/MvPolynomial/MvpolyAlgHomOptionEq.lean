module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly94

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open MvPolynomial

theorem aeval_eq_of_mvpoly_alg_hom_lem_7 {k : Type} [Field k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) {L : Type} [CommRing L] [Algebra k L]
    (y : Option (Fin (r + 1)) → L) (hy : y none = algebraMap k L θ) :
    aeval y q = aeval (y ∘ some) (aux_sym_9076 θ q) := by
  unfold aux_sym_9076
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, hp, aeval_X]
    congr 1
    cases n with
    | none => simp [hy]
    | some l => simp

theorem aeval_of_mvpoly_lem_96 {k : Type} [Field k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) {L : Type} [CommRing L] [Algebra k L]
    (x : Fin (r + 1) → L) :
    aeval x (aux_sym_9076 θ q) =
      aeval (fun o : Option (Fin (r + 1)) => o.elim (algebraMap k L θ) x) q := by
  have h : ((fun o : Option (Fin (r + 1)) => o.elim (algebraMap k L θ) x) ∘ some) = x := rfl
  rw [aeval_eq_of_mvpoly_alg_hom_lem_7 θ q (fun o => o.elim (algebraMap k L θ) x) rfl, h]

end AuxNs3019.AuxNs4389

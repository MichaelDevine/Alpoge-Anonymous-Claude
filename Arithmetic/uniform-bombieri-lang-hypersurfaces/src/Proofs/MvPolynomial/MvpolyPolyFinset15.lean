import Proofs.General.AuxModule88
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly107
import Proofs.IntermediateField.IntermediateFieldMvpolyCard
import Proofs.MvPolynomial.MvpolyFinsetCard23
set_option autoImplicit false
open AuxNs AuxNs5292 AuxNs3136 aux_sym_1217.aux_sym_7037
open Fintype (card)
open MvPolynomial (aeval optionEquivLeft)
open scoped Classical
noncomputable section
namespace AuxNs6474.AuxNs4765

variable {τ : Type}
theorem aux_sym_5987 {c : ℕ} {H : MvPolynomial (Option τ) ℤ} (b : aux_sym_388 c H) : AuxNs4315 c (optionEquivLeft ℤ τ H) :=
  (AuxNs3482.aux_sym_3452 τ τ c c 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 H b
section
variable {R : Type} [CommRing R]
theorem ev (x : R) (y : τ → R) (H : MvPolynomial (Option τ) ℤ) :
    ((optionEquivLeft ℤ τ H).map (aeval y).toRingHom).eval x = aeval (fun o : Option τ => o.elim x y) H := by
  induction H using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.optionEquivLeft_C, Polynomial.map_C, Polynomial.eval_C]; simp
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp => rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, map_mul]; cases i <;> simp
theorem nz {c : ℕ} {y : τ → R} (n : ¬ aux_sym_6190 c y) {H : MvPolynomial (Option τ) ℤ} (h : H ≠ 0) (b : aux_sym_388 c H) :
    (optionEquivLeft ℤ τ H).map (aeval y).toRingHom ≠ 0 := fun o =>
  n ⟨_, Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (optionEquivLeft ℤ τ).injective).2 h), (aux_sym_5987 b).2 _,
    (Polynomial.coeff_map (aeval y).toRingHom _).symm.trans (by rw [o, Polynomial.coeff_zero])⟩
end
variable {Ω : Type} [Field Ω] [Fintype τ]
theorem aux_sym_4293 {c : ℕ} {y : τ → Ω} (n : ¬ aux_sym_6190 c y) :
    ∃ U : Finset Ω, U.card ≤ AuxNs3482.T 8 (c + card (Option τ)) * c ∧ ∀ u, aux_sym_9536 c y u → u ∈ U := by
  have k := AuxNs3482.B.AuxNs3579.aux_sym_1184 (Option τ) c
  have f := Set.finite_of_encard_le_coe k
  refine ⟨f.toFinset.biUnion fun H => ((optionEquivLeft ℤ τ H).map (aeval y).toRingHom).roots.toFinset,
    (Finset.card_biUnion_le_card_mul _ _ c fun H h => ?_).trans (Nat.mul_le_mul_right _ ?_), fun u ⟨H, a, b, z⟩ => ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (Polynomial.natDegree_map_le.trans (aux_sym_5987 (f.mem_toFinset.1 h)).1))
  · rw [f.encard_eq_coe_toFinset_card] at k; exact_mod_cast k
  · exact Finset.mem_biUnion.2 ⟨H, f.mem_toFinset.2 b,
      Multiset.mem_toFinset.2 ((Polynomial.mem_roots (nz n a b)).2 ((ev u y H).trans z))⟩
section
end
end AuxNs4765
open AuxNs4765
end AuxNs6474

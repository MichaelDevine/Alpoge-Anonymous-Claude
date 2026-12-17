import Proofs.NumberField.NumberFieldMvpolyPoly29
import Proofs.NumberField.NumberFieldDerivationMvpolyEq3

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
open MvPolynomial NumberField aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_5167.V.AuxNs1934.AuxNs47.AuxNs1589 (coeff_aeval_eq_of_mvpoly_lem coeff_of_mvpoly_lem_15)

namespace AuxNs6174

theorem aux_sym_9093 {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : aux_sym_636 (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [aux_sym_636, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [aux_sym_636, subst] at hp ⊢ <;> rw [hp]

theorem coeff_sum_le_of_number_field_lem_4 {F γ ι : Type} [Field F] [NumberField F] [Fintype γ] {G : ℕ → ℕ} (hQ : numberFieldSumDef_3 G)
    (c : γ → F) {q : MvPolynomial (γ ⊕ ι) ℤ} {N : ℕ} (hq : aux_sym_388 N q) (α : ι →₀ ℕ) :
    ht ((subst c q).coeff α) ≤ G N * (1 + ∑ k, ht (c k)) := by
  rw [coeff_aeval_eq_of_mvpoly_lem]
  refine hQ N F γ c _ ⟨_, 1, coeff_of_mvpoly_lem_15 hq α, ?_, by simp, by simp⟩
  exact ⟨by simp, by simp; exact Nat.one_le_two_pow⟩

end AuxNs6174

open AuxNs6174 in
theorem aux_lem_23735 (G : ℕ → ℕ) (hQ : numberFieldSumDef_3 G) : AuxNs6174 G := by
  intro F γ K _ _ _ _ _ s N c T q t hq hgen hz
  refine ⟨subst c q, fun h => hgen ?_,
    (aux_sym_5167.V.AuxNs391.NumberFieldDerivationNs2.mvpoly_le_lem_333 c q).trans hq.1, coeff_sum_le_of_number_field_lem_4 hQ c hq, ?_⟩
  · rw [aux_sym_9093, h, map_zero]
  · have := aux_sym_9093 (S := F) c t q
    rw [Algebra.algebraMap_self, RingHom.coe_id, Function.id_comp] at this
    rw [← MvPolynomial.coe_aeval_eq_eval]
    exact this.symm.trans hz

end aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676

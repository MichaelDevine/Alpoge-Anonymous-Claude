import Proofs.General.AuxModule88
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly107
import Proofs.MvPolynomial.MvpolyCardCoeff3
set_option autoImplicit false
open IntermediateField AuxNs AuxNs5292 AuxNs3136 aux_sym_1217.aux_sym_7037 MvPolynomial
open Fintype (card)
open scoped Classical
noncomputable section
namespace AuxNs6474
namespace aux_sym_6047
variable {σ κ ι : Type} {e g : ℕ}
theorem aux_lem_16526 {P : MvPolynomial σ ℤ} (l : e ≤ g) (h : aux_sym_388 e P) : aux_sym_388 g P := AuxNs3482.B.Z.aux_lem_8377 h l
theorem aux_sym_2836 {s : Finset ι} {f : ι → MvPolynomial σ ℤ} (h : ∀ a ∈ s, aux_sym_388 e (f a)) : aux_sym_388 (e + s.card) (∑ a ∈ s, f a) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s m ih =>
    rw [Finset.sum_cons, Finset.card_cons, ← add_assoc]
    exact (AuxNs3482.aux_sym_3452 σ σ (e + s.card) (e + s.card) _ _).2.2.2.2.2.1 (aux_lem_16526 le_self_add (h a (by simp))) (ih fun b k => h b (by simp [k]))
theorem aux_decl_429 [Fintype σ] {Q : MvPolynomial σ aux_sym_4014} (h : Q.totalDegree ≤ e) : Q.support.card ≤ (e + 1) ^ card σ :=
  (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (e + 1)) (fun m : σ →₀ ℕ => (m : σ → ℕ))
    (fun m k => Finset.mem_coe.2 <| Fintype.mem_piFinset.2 fun i =>
    Finset.mem_range.2 (Nat.lt_succ_of_le ((monomial_le_degreeOf i k).trans ((degreeOf_le_totalDegree Q i).trans h))))
    DFunLike.coe_injective.injOn).trans_eq (by simp)
theorem aux_sym_2756 (m : σ →₀ ℕ) (h : (m.sum fun _ e => e) ≤ e) (v : σ → κ) (c : κ) : aux_sym_388 (e + 1) (rename v (monomial m 1) * X c) :=
  AuxNs3482.B.Z.aux_sym_1517 (AuxNs3482.B.Z.aux_lem_31030 ⟨(totalDegree_monomial m one_ne_zero).trans_le h, by simp [support_monomial, Nat.one_le_two_pow]⟩ v) (AuxNs3482.B.Z.aux_sym_768 c)
end aux_sym_6047
open aux_sym_6047
end AuxNs6474

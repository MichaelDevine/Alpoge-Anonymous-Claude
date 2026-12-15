import Proofs.CoreArithmetic.Grp
import Proofs.ArtinGalois.ArtinGaloisNs2964ArtinGaloisLe
import Proofs.PolynomialRings.BMvpolyPolyEqPart3
set_option autoImplicit false
open IntermediateField PolynomialRingsNs ArtinGaloisNs2408 TensorLiouvilleNs102 MatrixLinearNs360.EffectiveForm MvPolynomial
open Fintype (card)
open scoped Classical
noncomputable section
namespace ArtinGaloisNs2964
namespace CoreArithmeticNs2252
variable {σ κ ι : Type} {e g : ℕ}
theorem mvpoly_poly_card_mem_lem_8 {P : MvPolynomial σ ℤ} (l : e ≤ g) (h : Bounded2 e P) : Bounded2 g P := PolynomialRingsNs1172.B.Z.mvpoly_poly_eq_lem_672 h l
theorem zmodDef_96 {s : Finset ι} {f : ι → MvPolynomial σ ℤ} (h : ∀ a ∈ s, Bounded2 e (f a)) : Bounded2 (e + s.card) (∑ a ∈ s, f a) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s m ih =>
    rw [Finset.sum_cons, Finset.card_cons, ← add_assoc]
    exact (PolynomialRingsNs1172.matrixLinearDef_486 σ σ (e + s.card) (e + s.card) _ _).2.2.2.2.2.1 (mvpoly_poly_card_mem_lem_8 le_self_add (h a (by simp))) (ih fun b k => h b (by simp [k]))
theorem coreArithmeticDef_100 [Fintype σ] {Q : MvPolynomial σ AlgebraicNumbers} (h : Q.totalDegree ≤ e) : Q.support.card ≤ (e + 1) ^ card σ :=
  (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (e + 1)) (fun m : σ →₀ ℕ => (m : σ → ℕ))
    (fun m k => Finset.mem_coe.2 <| Fintype.mem_piFinset.2 fun i =>
    Finset.mem_range.2 (Nat.lt_succ_of_le ((monomial_le_degreeOf i k).trans ((degreeOf_le_totalDegree Q i).trans h))))
    DFunLike.coe_injective.injOn).trans_eq (by simp)
theorem mvpoly_poly_le_lem_86 (m : σ →₀ ℕ) (h : (m.sum fun _ e => e) ≤ e) (v : σ → κ) (c : κ) : Bounded2 (e + 1) (rename v (monomial m 1) * X c) :=
  PolynomialRingsNs1172.B.Z.deriv_eq_lem_116 (PolynomialRingsNs1172.B.Z.witt_subspace_le_lem_1258 ⟨(totalDegree_monomial m one_ne_zero).trans_le h, by simp [support_monomial, Nat.one_le_two_pow]⟩ v) (PolynomialRingsNs1172.B.Z.mvpoly_poly_eq_lem_126 c)
end CoreArithmeticNs2252
open CoreArithmeticNs2252
end ArtinGaloisNs2964

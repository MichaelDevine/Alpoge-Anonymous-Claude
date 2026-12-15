module
public import Proofs.PolynomialRings.PolynomialRingsNs14ArtinGalois40

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm.PolynomialRingsNs14
open MvPolynomial
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

namespace PolynomialRingsNs372

variable {σ υ : Type}

theorem polynomial_rings_eq_of_inj_lem_4 (β : υ →₀ ℕ) : Function.Injective fun a : σ →₀ ℕ => a.sumElim β := by
  intro a a' h
  have := congrArg (fun s => (Finsupp.sumFinsuppEquivProdFinsupp s).1) h
  simpa [← Finsupp.sumFinsuppEquivProdFinsupp_symm_apply] using this

theorem mvpoly_poly_iff_lem_78 (a a' : σ →₀ ℕ) (b b' : υ →₀ ℕ) : a.sumElim b = a'.sumElim b' ↔ a = a' ∧ b = b' := by
  rw [← Finsupp.sumFinsuppEquivProdFinsupp_symm_apply (a, b), ← Finsupp.sumFinsuppEquivProdFinsupp_symm_apply (a', b'),
    Finsupp.sumFinsuppEquivProdFinsupp.symm.injective.eq_iff, Prod.mk.injEq]

def poly_tot_deg_mem_of_mvpoly_lem (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) : MvPolynomial σ ℤ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.comapDomain (fun a : σ →₀ ℕ => a.sumElim β) H.coeff
    (polynomial_rings_eq_of_inj_lem_4 β).injOn)

theorem coeff_eq_of_mvpoly_poly_lem_204 (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) (a : σ →₀ ℕ) :
    (poly_tot_deg_mem_of_mvpoly_lem β H).coeff a = H.coeff (a.sumElim β) := by
  rfl

theorem core_arithmetic_le_lem_2008 (β : υ →₀ ℕ) (H₁ H₂ : MvPolynomial (σ ⊕ υ) ℤ) : poly_tot_deg_mem_of_mvpoly_lem β (H₁ + H₂) = poly_tot_deg_mem_of_mvpoly_lem β H₁ + poly_tot_deg_mem_of_mvpoly_lem β H₂ := by
  ext a
  simp [coeff_eq_of_mvpoly_poly_lem_204]

theorem polynomial_rings_eq_lem_1210 [DecidableEq σ] [DecidableEq υ] (β b : υ →₀ ℕ) (a : σ →₀ ℕ) (c : ℤ) :
    poly_tot_deg_mem_of_mvpoly_lem β (monomial (a.sumElim b) c) = if b = β then monomial a c else 0 := by
  ext x
  rw [coeff_eq_of_mvpoly_poly_lem_204, coeff_monomial]
  by_cases hb : b = β <;> by_cases ha : a = x <;> simp [hb, ha, coeff_monomial, mvpoly_poly_iff_lem_78]

theorem coeff_eq_of_mvpoly_poly_lem_12 (p : σ → ℚ) (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) :
    (subst p H).coeff β = aeval p (poly_tot_deg_mem_of_mvpoly_lem β H) := by
  classical
  induction H using MvPolynomial.induction_on' with
  | monomial s c =>
    obtain ⟨⟨a, b⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective s
    rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, polynomial_rings_eq_lem_1210]
    have hX : (b.prod fun i k => (X i : MvPolynomial υ ℚ) ^ k) = monomial b 1 := by
      rw [monomial_eq, C_1, one_mul]
    have hC : (a.prod fun i k => (C (p i) : MvPolynomial υ ℚ) ^ k) = C (a.prod fun i k => p i ^ k) := by
      simp [map_finsuppProd]
    simp only [subst, aeval_monomial, Finsupp.prod_sumElim, Function.comp_def, Sum.elim_inl, Sum.elim_inr, hX, hC,
      C_mul_monomial, mul_one]
    rw [eq_intCast, ← map_intCast (C : ℚ →+* MvPolynomial υ ℚ), C_mul_monomial, coeff_monomial]
    by_cases hb : b = β <;> simp [hb, aeval_monomial]
  | add H₁ H₂ h₁ h₂ =>
    rw [subst, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← subst, ← subst, h₁, h₂, core_arithmetic_le_lem_2008, map_add]

theorem tot_deg_le_of_mvpoly_poly_lem_110 (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) :
    (poly_tot_deg_mem_of_mvpoly_lem β H).totalDegree ≤ H.totalDegree := by
  refine Finset.sup_le fun a ha => ?_
  have hs : a.sumElim β ∈ H.support := by
    rw [mem_support_iff, ← coeff_eq_of_mvpoly_poly_lem_204]; exact mem_support_iff.mp ha
  refine le_trans ?_ (le_totalDegree hs)
  rw [Finsupp.sum_sumElim]
  exact Nat.le_add_right _ _

end PolynomialRingsNs372

open PolynomialRingsNs372 in
theorem polynomial_rings_eq_lem_4778 : PolynomialRingsNs372 := by
  intro σ υ p H hH hsub
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp hH
  obtain ⟨⟨a, β⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective s
  rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply] at hs
  refine ⟨poly_tot_deg_mem_of_mvpoly_lem β H, ?_, tot_deg_le_of_mvpoly_poly_lem_110 β H, fun b => ⟨b.sumElim β, coeff_eq_of_mvpoly_poly_lem_204 β H b⟩, ?_⟩
  · exact MvPolynomial.ne_zero_iff.mpr ⟨a, by rwa [coeff_eq_of_mvpoly_poly_lem_204]⟩
  · rw [← coeff_eq_of_mvpoly_poly_lem_12, hsub]
    rfl

end Arithmetic2.V.SharpForm.PolynomialRingsNs14

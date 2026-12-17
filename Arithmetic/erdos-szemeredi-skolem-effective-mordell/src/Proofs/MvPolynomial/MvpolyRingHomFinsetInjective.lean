module
public import Proofs.MvPolynomial.MvpolyExpLog

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs47
open MvPolynomial
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)

namespace AuxNs1195

variable {σ υ : Type}

theorem aux_injective_lem_96 (β : υ →₀ ℕ) : Function.Injective fun a : σ →₀ ℕ => a.sumElim β := by
  intro a a' h
  have := congrArg (fun s => (Finsupp.sumFinsuppEquivProdFinsupp s).1) h
  simpa [← Finsupp.sumFinsuppEquivProdFinsupp_symm_apply] using this

theorem aux_iff_lem_882 (a a' : σ →₀ ℕ) (b b' : υ →₀ ℕ) : a.sumElim b = a'.sumElim b' ↔ a = a' ∧ b = b' := by
  rw [← Finsupp.sumFinsuppEquivProdFinsupp_symm_apply (a, b), ← Finsupp.sumFinsuppEquivProdFinsupp_symm_apply (a', b'),
    Finsupp.sumFinsuppEquivProdFinsupp.symm.injective.eq_iff, Prod.mk.injEq]

def aux_decl_365 (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) : MvPolynomial σ ℤ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.comapDomain (fun a : σ →₀ ℕ => a.sumElim β) H.coeff
    (aux_injective_lem_96 β).injOn)

theorem coeff_eq_of_mvpoly_lem_43 (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) (a : σ →₀ ℕ) :
    (aux_decl_365 β H).coeff a = H.coeff (a.sumElim β) := by
  rfl

theorem aux_lem_9594 (β : υ →₀ ℕ) (H₁ H₂ : MvPolynomial (σ ⊕ υ) ℤ) : aux_decl_365 β (H₁ + H₂) = aux_decl_365 β H₁ + aux_decl_365 β H₂ := by
  ext a
  simp [coeff_eq_of_mvpoly_lem_43]

theorem aux_eq_lem_3003 [DecidableEq σ] [DecidableEq υ] (β b : υ →₀ ℕ) (a : σ →₀ ℕ) (c : ℤ) :
    aux_decl_365 β (monomial (a.sumElim b) c) = if b = β then monomial a c else 0 := by
  ext x
  rw [coeff_eq_of_mvpoly_lem_43, coeff_monomial]
  by_cases hb : b = β <;> by_cases ha : a = x <;> simp [hb, ha, coeff_monomial, aux_iff_lem_882]

theorem coeff_aeval_eq_of_mvpoly_lem (p : σ → ℚ) (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) :
    (subst p H).coeff β = aeval p (aux_decl_365 β H) := by
  classical
  induction H using MvPolynomial.induction_on' with
  | monomial s c =>
    obtain ⟨⟨a, b⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective s
    rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, aux_eq_lem_3003]
    have hX : (b.prod fun i k => (X i : MvPolynomial υ ℚ) ^ k) = monomial b 1 := by
      rw [monomial_eq, C_1, one_mul]
    have hC : (a.prod fun i k => (C (p i) : MvPolynomial υ ℚ) ^ k) = C (a.prod fun i k => p i ^ k) := by
      simp [map_finsuppProd]
    simp only [subst, aeval_monomial, Finsupp.prod_sumElim, Function.comp_def, Sum.elim_inl, Sum.elim_inr, hX, hC,
      C_mul_monomial, mul_one]
    rw [eq_intCast, ← map_intCast (C : ℚ →+* MvPolynomial υ ℚ), C_mul_monomial, coeff_monomial]
    by_cases hb : b = β <;> simp [hb, aeval_monomial]
  | add H₁ H₂ h₁ h₂ =>
    rw [subst, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← subst, ← subst, h₁, h₂, aux_lem_9594, map_add]

theorem mvpoly_le_lem_107 (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) :
    (aux_decl_365 β H).totalDegree ≤ H.totalDegree := by
  refine Finset.sup_le fun a ha => ?_
  have hs : a.sumElim β ∈ H.support := by
    rw [mem_support_iff, ← coeff_eq_of_mvpoly_lem_43]; exact mem_support_iff.mp ha
  refine le_trans ?_ (le_totalDegree hs)
  rw [Finsupp.sum_sumElim]
  exact Nat.le_add_right _ _

end AuxNs1195

open AuxNs1195 in
theorem aux_lem_21577 : AuxNs1195 := by
  intro σ υ p H hH hsub
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp hH
  obtain ⟨⟨a, β⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective s
  rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply] at hs
  refine ⟨aux_decl_365 β H, ?_, mvpoly_le_lem_107 β H, fun b => ⟨b.sumElim β, coeff_eq_of_mvpoly_lem_43 β H b⟩, ?_⟩
  · exact MvPolynomial.ne_zero_iff.mpr ⟨a, by rwa [coeff_eq_of_mvpoly_lem_43]⟩
  · rw [← coeff_aeval_eq_of_mvpoly_lem, hsub]
    rfl

end aux_sym_5167.V.AuxNs1303.AuxNs47

module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation28

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxNs57
open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace MvpolyMatrixNs23

private theorem aux_eq_zero_lem_2073 {σ ν F : Type} [Fintype σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (w : σ ⊕ ν → F)
    (aux_sym_6395 : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0)
    (hl : ∀ t, w (.inl t) = 0) (hs : ∀ i, ∑ l, w l * aeval x (pderiv l (ρ i)) = 0) (j : ν) :
    w (.inr j) = 0 := by
  have hmul : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).mulVec (w ∘ .inr) = 0 := by
    funext i
    have := hs i
    rw [Fintype.sum_sum_type] at this
    simp only [hl, zero_mul, Finset.sum_const_zero, zero_add] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero aux_sym_6395 hmul) j

end MvpolyMatrixNs23

theorem aux_lem_6580 : mvpolyDef_174 := by
  intro σ ν F _ _ _ _ _ ρ x v v' aux_sym_6589 hv'
  funext s l
  rw [← sub_eq_zero]
  have hl : ∀ t, (v s - v' s) (.inl t) = 0 := fun t => by
    simp [Pi.sub_apply, aux_sym_6589.2.2.1 s t, hv'.2.2.1 s t]
  have hs : ∀ i, ∑ l, (v s - v' s) l * aeval x (pderiv l (ρ i)) = 0 := fun i => by
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, aux_sym_6589.2.2.2 s i, hv'.2.2.2 s i, sub_zero]
  rcases l with t | j
  · exact hl t
  · exact MvpolyMatrixNs23.aux_eq_zero_lem_2073 ρ x _ aux_sym_6589.2.1 hl hs j

end aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxNs57

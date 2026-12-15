module
public import Proofs.PolynomialRings.PolynomialRingsNs1968MvpolyPoly318

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14

open Classical in
private theorem polynomial_rings_mem_lem_204 (X : ComplexAnalyticNs64) {τ : Type} [Fintype τ] (S : MatrixLinearStateNs (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ)
    (j : S.U) (h : ¬∃ k, a k = j.1) : (Sum.inl j.1 : S.γ ⊕ τ) ∈ mvpolyPolyDef_1170 X S a := by
  push Not at h
  simp [mvpolyPolyDef_1170, Finset.mem_disjSum, Finset.mem_filter, j.2, h]

private theorem polynomial_rings_mem_lem_180 (X : ComplexAnalyticNs64) {τ : Type} [Fintype τ] (S : MatrixLinearStateNs (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ)
    (t : τ) (h : (Sum.inr t : Fin X.s ⊕ τ) ∈ S.T) : (Sum.inr t : S.γ ⊕ τ) ∈ mvpolyPolyDef_1170 X S a := by
  simp [mvpolyPolyDef_1170, Finset.mem_disjSum, Finset.mem_filter, h]

open Classical in
private def injDef_110 (X : ComplexAnalyticNs64) {τ : Type} [Fintype τ] (S : MatrixLinearStateNs (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ) :
    S.U ⊕ S.T → mvpolyPolyDef_1170 X S a ⊕ (Fin X.m ⊕ Fin X.s)
  | .inl j => if h : ∃ k, a k = j.1 then .inr (.inl h.choose) else .inl ⟨.inl j.1, polynomial_rings_mem_lem_204 X S a j h⟩
  | .inr ⟨.inl i, _⟩ => .inr (.inr i)
  | .inr ⟨.inr t, ht⟩ => .inl ⟨.inr t, polynomial_rings_mem_lem_180 X S a t ht⟩

private theorem inj_abs_ne_lem (X : ComplexAnalyticNs64) {τ : Type} [Fintype τ] (S : MatrixLinearStateNs (Fin X.s ⊕ τ))
    (a : Fin X.m → S.γ) : Function.Injective (injDef_110 X S a) := by
  rintro (j | ⟨i | t, hi⟩) (j' | ⟨i' | t', hi'⟩) he <;> simp only [injDef_110] at he
  · by_cases h : ∃ k, a k = j.1 <;> by_cases h' : ∃ k, a k = j'.1 <;> simp only [h, h', dite_true, dite_false,
      reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq, Subtype.mk.injEq] at he
    · exact congrArg Sum.inl (Subtype.ext (h.choose_spec.symm.trans (he ▸ h'.choose_spec)))
    · exact congrArg Sum.inl (Subtype.ext he)
  · by_cases h : ∃ k, a k = j.1 <;> simp [h] at he
  · by_cases h : ∃ k, a k = j.1 <;> simp [h] at he
  · by_cases h' : ∃ k, a k = j'.1 <;> simp [h'] at he
  · simp only [Sum.inr.injEq] at he
    subst he; rfl
  · simp at he
  · by_cases h' : ∃ k, a k = j'.1 <;> simp [h'] at he
  · simp at he
  · simp only [Sum.inl.injEq, Subtype.mk.injEq, Sum.inr.injEq] at he
    subst he; rfl

theorem polynomial_rings_eq_lem_6978 : IsPolynomialRingsEqZeroPred2 := by
  intro X g τ _ S a K' _ _ _ x' hX _ _ heq hind
  have hy : AlgebraicIndependent ℚ X.y := hX.indep
  have hsum := AlgebraicIndependent.sumElim_comp hy hind
  have hcomp := hsum.comp (injDef_110 X S a) (inj_abs_ne_lem X S a)
  convert hcomp using 1
  funext l
  rcases l with j | ⟨i | t, hi⟩
  · by_cases h : ∃ k, a k = j.1
    · have hnot : Sum.inl j.1 ∉ mvpolyPolyDef_1170 X S a := by
        intro hm
        simp only [mvpolyPolyDef_1170, Finset.inl_mem_disjSum, Finset.mem_filter] at hm
        obtain ⟨k, hk⟩ := h
        exact hm.2 k hk
      have h0 := heq _ hnot
      simp only [mvpolyPolyDef_318, Sum.elim_inl, Sum.elim_inr, h, dite_true, map_sub, aeval_X,
        Function.comp_apply, ComplexAnalyticNs64.y, sub_eq_zero] at h0
      simpa [polynomialRingsDef_368, polynomialRingsDef_938, injDef_110, h, ComplexAnalyticNs64.y] using h0
    · simp [polynomialRingsDef_368, polynomialRingsDef_938, injDef_110, h]
  · simp [polynomialRingsDef_368, polynomialRingsDef_384, injDef_110, ComplexAnalyticNs64.y]
  · simp [polynomialRingsDef_368, polynomialRingsDef_384, injDef_110]

end Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968

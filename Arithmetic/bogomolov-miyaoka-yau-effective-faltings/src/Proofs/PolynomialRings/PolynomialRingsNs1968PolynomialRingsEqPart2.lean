module
public import Proofs.PolynomialRings.PolynomialRingsNs1968MvpolyPoly318
public import Proofs.PolynomialRings.PolynomialRingsNs44DerivSumEq
public import Proofs.PolynomialRings.PolynomialRingsNs44WittSubspaceMvpoly

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14
open Arithmetic2.Variants.PolynomialRingsNs966.Field.PolynomialRingsNs44 Arithmetic2.Variants.PolynomialRingsNs966.Field.PolynomialRingsNs44.PolynomialRingsNs956
open Fintype (card)

private theorem polynomial_rings_eq_lem_4206 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ :=
  dif_pos h

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_264 {ι K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) (w : ι → K)
    (hw : ∀ i, w i ∈ z.A) (f : MvPolynomial ι ℤ) :
    aeval w f ∈ z.A ∧ z.val (aeval w f) = aeval (z.val ∘ w) f := by
  let w₀ : ι → z.A := fun i => ⟨w i, hw i⟩
  have key : ((aeval w₀ f : z.A) : K) = aeval w f := comp_aeval_apply w₀ z.A.subtype.toIntAlgHom f
  rw [← key]
  refine ⟨(aeval w₀ f).2, ?_⟩
  rw [polynomial_rings_eq_lem_4206 z (aeval w₀ f).2]
  have hφ := comp_aeval_apply w₀ z.φ.toIntAlgHom f
  have core_arithmetic_eq_lem_15176 : (fun i => z.φ.toIntAlgHom (w₀ i)) = z.val ∘ w := funext fun i => (polynomial_rings_eq_lem_4206 z (hw i)).symm
  rw [core_arithmetic_eq_lem_15176] at hφ
  exact hφ

private theorem polynomial_rings_prop_lem_1606 {ι K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) (w : ι → K) (t : ι → F)
    (h : ∀ i, w i ∈ z.A ∧ z.val (w i) = t i) : Specialises w t := by
  intro f hf
  have hz := (polynomial_rings_mem_of_mvpoly_poly_lem_264 z w (fun i => (h i).1) f).2
  have h0 : z.val (0 : K) = 0 := by
    rw [polynomial_rings_eq_lem_4206 z z.A.zero_mem]
    exact map_zero z.φ
  have ht : z.val ∘ w = t := funext fun i => (h i).2
  rw [hf, h0, ht] at hz
  exact hz.symm

theorem polynomial_rings_eq_lem_1808 : IsPolynomialRingsLePred170 := by
  classical
  intro etale G hG X g τ _ ω S c a K' _ _ _ x' z' hcard hS h_le_hyp_8720 hT ha zmodDef_48 hx' heq
  let W : S.γ ⊕ ((Fin X.s ⊕ τ) ⊕ Empty) → K' :=
    Sum.elim (x' ∘ .inl) (Sum.elim (Sum.elim (algebraMap X.K K' ∘ X.T) (x' ∘ .inr)) Empty.elim)
  let t : (Fin X.s ⊕ τ) ⊕ Empty → ℚ := Sum.elim (Sum.elim (X.z.val ∘ X.T) ω) Empty.elim
  have h_prod_eq_hyp_8 : ∀ i, W i ∈ z'.A ∧ z'.val (W i) = Sum.elim c t i := by
    rintro (j | ((i | s) | k))
    · exact hx' (.inl j)
    · exact zmodDef_48 _ (X.mem.2.2 i)
    · exact hx' (.inr s)
    · exact k.elim
  have hH : ∀ j ∉ S.U, aeval (x' ∘ .inl) (S.H j) = 0 := by
    intro j hj
    have h_supp_mem_hyp_54 : (Sum.inl j : S.γ ⊕ τ) ∉ mvpolyPolyDef_1170 X S a := by simp [mvpolyPolyDef_1170, hj]
    have hna : ¬ ∃ k, a k = j := fun ⟨k, hk⟩ => hj (hk ▸ (ha k).1)
    have h := heq _ h_supp_mem_hyp_54
    simp only [mvpolyPolyDef_318, Sum.elim_inl, dif_neg hna, if_neg hj, aeval_rename] at h
    exact h
  have hR : ∀ i ∉ S.T,
      aeval (Sum.elim (x' ∘ .inl) (Sum.elim (algebraMap X.K K' ∘ X.T) (x' ∘ .inr))) (S.R i) = 0 := by
    rintro (i | s) hi
    · exact absurd (hT i) hi
    · have h_supp_mem_hyp_54 : (Sum.inr s : S.γ ⊕ τ) ∉ mvpolyPolyDef_1170 X S a := by simp [mvpolyPolyDef_1170, hi]
      have h := heq _ h_supp_mem_hyp_54
      simp only [mvpolyPolyDef_318, Sum.elim_inr, if_neg hi, aeval_rename]  at h
      convert h using 3
      funext l
      rcases l with l | i | s <;> rfl
  have hE : IsMvpolyPolyPropPred238 S.U S.H (x' ∘ .inl) :=
    etale S.γ K' ℚ S.U S.H (x' ∘ .inl) c (polynomial_rings_prop_lem_1606 z' _ _ fun j => hx' (.inl j)) hH h_le_hyp_8720.1
  have matrix_eq_zero_lem_168 : IsMvpolyPolyPropPred238 (mvpolyPolyDef_944 Empty S) (mvpolyPolyMvpolyDef_418 (fun k : Empty => k.elim) S) (Sum.elim c t) :=
    polynomial_rings_iff_lem_374 (Fin X.s ⊕ τ) Empty ℚ (fun k => k.elim) S t c (fun k => k.elim) (by simp) h_le_hyp_8720
  have witt_subspace_eq_zero_lem_174 : ∀ i ∉ mvpolyPolyDef_944 Empty S, aeval W (mvpolyPolyMvpolyDef_418 (fun k : Empty => k.elim) S i) = 0 := by
    rintro (j | i | k) hi
    · simp only [mvpolyPolyMvpolyDef_418, Sum.elim_inl, aeval_rename]
      exact hH j fun h => hi (by simp [mvpolyPolyDef_944, h])
    · simp only [mvpolyPolyMvpolyDef_418, Sum.elim_inr, Sum.elim_inl, aeval_rename]
      convert hR i (fun h => hi (by simp [mvpolyPolyDef_944, h])) using 3
      funext l
      rcases l with l | l <;> rfl
    · exact k.elim
  have h_step_hyp_36184 := etale _ K' ℚ (mvpolyPolyDef_944 Empty S) (mvpolyPolyMvpolyDef_418 (fun k : Empty => k.elim) S) W (Sum.elim c t)
    (polynomial_rings_prop_lem_1606 z' W _ h_prod_eq_hyp_8) witt_subspace_eq_zero_lem_174 matrix_eq_zero_lem_168
  have hsize : ∀ i, AlgOfSize (G (3 * g)) (polynomialRingsDef_368 X S x') (W i) := fun i =>
    polynomial_rings_prop_lem_50 (Equiv.ofBijective _ (inj_bij_eq_lem Empty S)) (by rintro (p | p) <;> rfl)
      (hG (3 * g) _ K' (mvpolyPolyDef_944 Empty S) (mvpolyPolyMvpolyDef_418 (fun k : Empty => k.elim) S) W
        (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty]; have := hS.1; omega)
        (fun i _ => witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_1036 (fun k => k.elim) hS i)) h_step_hyp_36184 i)
  refine ⟨fun j => hG (3 * g) S.γ K' S.U S.H (x' ∘ .inl) (by have := hS.1; omega)
    (fun j _ => witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (hS.2.1 j)) hE j, ?_⟩
  rintro (j | s)
  · exact hsize (.inl j)
  · exact hsize (.inr (.inl (.inr s)))

end Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968

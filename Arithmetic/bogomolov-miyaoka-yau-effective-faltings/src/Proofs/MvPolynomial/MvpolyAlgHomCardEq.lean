module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation42
public import Proofs.MvPolynomial.MvpolyMatrixFinsetEq4
public import Proofs.MvPolynomial.MvpolyFinsetCard18

@[expose] public section

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs5880
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs47
open aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxStruct16 aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxStruct16.MvpolyFinsetNs7
open Fintype (card)

private theorem aux_sym_6400 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ :=
  dif_pos h

private theorem aeval_eq_lem_158 {ι K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) (w : ι → K)
    (hw : ∀ i, w i ∈ z.A) (f : MvPolynomial ι ℤ) :
    aeval w f ∈ z.A ∧ z.val (aeval w f) = aeval (z.val ∘ w) f := by
  let w₀ : ι → z.A := fun i => ⟨w i, hw i⟩
  have key : ((aeval w₀ f : z.A) : K) = aeval w f := comp_aeval_apply w₀ z.A.subtype.toIntAlgHom f
  rw [← key]
  refine ⟨(aeval w₀ f).2, ?_⟩
  rw [aux_sym_6400 z (aeval w₀ f).2]
  have hφ := comp_aeval_apply w₀ z.φ.toIntAlgHom f
  have aux_sym_6589 : (fun i => z.φ.toIntAlgHom (w₀ i)) = z.val ∘ w := funext fun i => (aux_sym_6400 z (hw i)).symm
  rw [aux_sym_6589] at hφ
  exact hφ

private theorem aux_lem_26513 {ι K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) (w : ι → K) (t : ι → F)
    (h : ∀ i, w i ∈ z.A ∧ z.val (w i) = t i) : AuxNs3351 w t := by
  intro f hf
  have hz := (aeval_eq_lem_158 z w (fun i => (h i).1) f).2
  have h0 : z.val (0 : K) = 0 := by
    rw [aux_sym_6400 z z.A.zero_mem]
    exact map_zero z.φ
  have ht : z.val ∘ w = t := funext fun i => (h i).2
  rw [hf, h0, ht] at hz
  exact hz.symm

theorem aux_lem_8394 : algHomCardAevalDef := by
  classical
  intro etale G hG X g τ _ ω S c a K' _ _ _ x' z' hcard hS h_step_31185 hT ha aux_sym_1515 hx' heq
  let W : S.γ ⊕ ((Fin X.s ⊕ τ) ⊕ Empty) → K' :=
    Sum.elim (x' ∘ .inl) (Sum.elim (Sum.elim (algebraMap X.K K' ∘ X.T) (x' ∘ .inr)) Empty.elim)
  let t : (Fin X.s ⊕ τ) ⊕ Empty → ℚ := Sum.elim (Sum.elim (X.z.val ∘ X.T) ω) Empty.elim
  have h_step_25290 : ∀ i, W i ∈ z'.A ∧ z'.val (W i) = Sum.elim c t i := by
    rintro (j | ((i | s) | k))
    · exact hx' (.inl j)
    · exact aux_sym_1515 _ (X.mem.2.2 i)
    · exact hx' (.inr s)
    · exact k.elim
  have hH : ∀ j ∉ S.U, aeval (x' ∘ .inl) (S.H j) = 0 := by
    intro j hj
    have h_step_31574 : (Sum.inl j : S.γ ⊕ τ) ∉ aux_sym_8958 X S a := by simp [aux_sym_8958, hj]
    have hna : ¬ ∃ k, a k = j := fun ⟨k, hk⟩ => hj (hk ▸ (ha k).1)
    have h := heq _ h_step_31574
    simp only [mvpolyDef_71, Sum.elim_inl, dif_neg hna, if_neg hj, aeval_rename] at h
    exact h
  have hR : ∀ i ∉ S.T,
      aeval (Sum.elim (x' ∘ .inl) (Sum.elim (algebraMap X.K K' ∘ X.T) (x' ∘ .inr))) (S.R i) = 0 := by
    rintro (i | s) hi
    · exact absurd (hT i) hi
    · have h_step_31574 : (Sum.inr s : S.γ ⊕ τ) ∉ aux_sym_8958 X S a := by simp [aux_sym_8958, hi]
      have h := heq _ h_step_31574
      simp only [mvpolyDef_71, Sum.elim_inr, if_neg hi, aeval_rename]  at h
      convert h using 3
      funext l
      rcases l with l | i | s <;> rfl
  have hE : mvpolyFinsetAevalDef_14 S.U S.H (x' ∘ .inl) :=
    etale S.γ K' ℚ S.U S.H (x' ∘ .inl) c (aux_lem_26513 z' _ _ fun j => hx' (.inl j)) hH h_step_31185.1
  have aux_sym_5952 : mvpolyFinsetAevalDef_14 (finsetDef_289 Empty S) (mvpolyDef_331 (fun k : Empty => k.elim) S) (Sum.elim c t) :=
    aux_lem_22789 (Fin X.s ⊕ τ) Empty ℚ (fun k => k.elim) S t c (fun k => k.elim) (by simp) h_step_31185
  have aux_sym_6647 : ∀ i ∉ finsetDef_289 Empty S, aeval W (mvpolyDef_331 (fun k : Empty => k.elim) S i) = 0 := by
    rintro (j | i | k) hi
    · simp only [mvpolyDef_331, Sum.elim_inl, aeval_rename]
      exact hH j fun h => hi (by simp [finsetDef_289, h])
    · simp only [mvpolyDef_331, Sum.elim_inr, Sum.elim_inl, aeval_rename]
      convert hR i (fun h => hi (by simp [finsetDef_289, h])) using 3
      funext l
      rcases l with l | l <;> rfl
    · exact k.elim
  have h_step_31911 := etale _ K' ℚ (finsetDef_289 Empty S) (mvpolyDef_331 (fun k : Empty => k.elim) S) W (Sum.elim c t)
    (aux_lem_26513 z' W _ h_step_25290) aux_sym_6647 aux_sym_5952
  have hsize : ∀ i, aux_sym_9536 (G (3 * g)) (auxDef_4060 X S x') (W i) := fun i =>
    aux_lem_1031 (Equiv.ofBijective _ (aux_bijective_lem_28 Empty S)) (by rintro (p | p) <;> rfl)
      (hG (3 * g) _ K' (finsetDef_289 Empty S) (mvpolyDef_331 (fun k : Empty => k.elim) S) W
        (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty]; have := hS.1; omega)
        (fun i _ => aux_sym_6714 (by omega) (of_mvpoly_lem_414 (fun k => k.elim) hS i)) h_step_31911 i)
  refine ⟨fun j => hG (3 * g) S.γ K' S.U S.H (x' ∘ .inl) (by have := hS.1; omega)
    (fun j _ => aux_sym_6714 (by omega) (hS.2.1 j)) hE j, ?_⟩
  rintro (j | s)
  · exact hsize (.inl j)
  · exact hsize (.inr (.inl (.inr s)))

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs5880

import Proofs.IntermediateField.IntermediateFieldMvpolyPoly34

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs752
open MvPolynomial IntermediateField Set
open aux_sym_10583 (aux_sym_407)
theorem aux_sym_425 {α : Type} [Nonempty α] {S : Set α} {c : ℕ} (h : ∀ W : Fin (c + 1) → α, (∀ i, W i ∈ S) → ∃ i j, i ≠ j ∧ W i = W j) : S.encard ≤ c := by
  by_contra n
  obtain ⟨W, a, b⟩ := (finite_univ (α := Fin (c + 1))).exists_injOn_of_encard_le (t := S) (by
    rw [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_succ]
    exact Order.add_one_le_of_lt (not_le.1 n))
  obtain ⟨i, j, u, e⟩ := h W fun i => a (mem_univ i)
  exact u (b (mem_univ i) (mem_univ j) e)
theorem aux_decl_215 {α ι : Type} {c : ℕ} (T : ι → Set α) (s : Finset ι) (h : ∀ i ∈ s, (T i).encard ≤ c) : (⋃ i ∈ s, T i).encard ≤ (s.card * c : ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s n ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem n, add_one_mul, add_comm, Nat.cast_add]
    exact (encard_union_le _ _).trans (add_le_add (h i (Finset.mem_insert_self i s)) (ih fun j m => h j (Finset.mem_insert_of_mem m)))
variable {k W V L ι : Type} [Field k] [Field W] [Field V] [Field L] [Algebra k W] [Algebra k V] [Algebra k L]
theorem aux_sym_4391 (j : W →ₐ[k] L) : ∃ (V : IntermediateField k L) (e : W ≃ₐ[k] V), V.val.comp (e : W →ₐ[k] V) = j :=
  ⟨j.fieldRange, AlgEquiv.ofInjectiveField j, AlgHom.ext fun _ => rfl⟩
theorem aux_eq_lem_12931 (e : W ≃ₐ[k] V) (η : ι → W) : aux_sym_407 k (e ∘ η) = aux_sym_407 k η := Ideal.ext fun P =>
  ((comp_aeval_apply η (e : W →ₐ[k] V) P).symm.congr_left).trans (map_eq_zero_iff _ e.injective)
theorem ext {η : ι → W} (h : adjoin k (range η) = ⊤) {j j' : W →ₐ[k] L} (e : ∀ o, j (η o) = j' (η o)) : j = j' := AlgHom.ext fun a =>
  (h.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 e)) : ⊤ ≤ ((j : W →+* L).eqLocusField j').toIntermediateField fun c => (j.commutes c).trans (j'.commutes c).symm) mem_top
theorem aux_sym_5 {V : IntermediateField k L} (h : (⊤ : IntermediateField k V) = ⊥) : V = ⊥ := by
  rw [← V.fieldRange_val, AlgHom.fieldRange_eq_map, h, IntermediateField.map_bot]
theorem gen (e : W ≃ₐ[k] V) {η : ι → W} (h : adjoin k (range η) = ⊤) : adjoin k (range (e ∘ η)) = ⊤ := by
  rw [range_comp]
  exact (adjoin_map k _ (e : W →ₐ[k] V)).symm.trans (by rw [h, ← AlgHom.fieldRange_eq_map, AlgEquiv.fieldRange_eq_top])
theorem aux_sym_294 (e : W ≃ₐ[k] V) {f : Option ι → W} (h : AlgebraicIndependent k fun i => f (some i) / f none) : AlgebraicIndependent k fun i => (e ∘ f) (some i) / (e ∘ f) none := by
  simpa [Function.comp_def] using h.map' (f := (e : W →ₐ[k] V)) e.injective
theorem aux_decl_19 (e : W ≃ₐ[k] V) {η : ι → W} (h : IsTranscendenceBasis k η) : IsTranscendenceBasis k (e ∘ η) := e.isTranscendenceBasis h
theorem aux_sym_53 (e : W ≃ₐ[k] V) : adjoin k (range (e.symm : V →ₐ[k] W)) = ⊤ ∧ Algebra.trdeg k W = Algebra.trdeg k V :=
  ⟨(congrArg _ (range_eq_univ.2 e.symm.surjective)).trans (adjoin_univ k W), e.trdeg_eq⟩
theorem aux_sym_6869 (e : W ≃ₐ[k] V) {P : (ι → W) → W → Prop} {u : ι → W} {f : W} (h : P ((e.symm : V →ₐ[k] W) ∘ e ∘ u) ((e.symm : V →ₐ[k] W) (e f))) : P u f := by
  simpa [Function.comp_def] using h
end AuxNs2186.AuxNs752

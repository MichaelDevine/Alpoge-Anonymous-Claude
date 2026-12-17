import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs2661.W
open IntermediateField Set AuxNs2186.W
open aux_sym_9017 (AuxStruct153 aux_sym_2744 AuxNs5301)
open aux_sym_10583 (Over)
section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
def aux_sym_4527 (A : Finset K) : Subalgebra k K where
  carrier := {a | AuxStruct101 k A a}
  mul_mem' := fun a b O o m => O.mul_mem _ _ (a O o m) (b O o m)
  add_mem' := fun a b O o m => O.add_mem _ _ (a O o m) (b O o m)
  algebraMap_mem' := fun c _ o _ => o c
variable {k}
theorem of_finset_lem_39 {A : Finset K} {b : K} (h : b ∈ A) : AuxStruct101 k A b := fun _ _ m => m b h
theorem aux_lem_29562 {A : Finset K} {x : K} (h : IsIntegral (aux_sym_4527 k A) x) : AuxStruct101 k A x := fun O o m => by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O)
    (h.map_of_comp_eq ((algebraMap (aux_sym_4527 k A) K).codRestrict O fun r => r.2 O o m) (RingHom.id K) rfl)
  exact y.2
theorem eq_of_finset_lem_409 {σ : Type} {A : Finset K} {h : σ → K} (tb : IsTranscendenceBasis k h) (m : ∀ i, h i ∈ A) : adjoin k (aux_sym_4527 k A : Set K) = ⊤ := eq_top_iff.2 fun x _ => by
  obtain ⟨b, aux_sym_3389, hb⟩ := ((tb.isAlgebraic.isAlgebraic x).tower_top_of_subalgebra_le (B := aux_sym_4527 k A)
    (Algebra.adjoin_le (range_subset_iff.2 fun i => of_finset_lem_39 (m i)))).exists_integral_multiple
  have aux_sym_8407 : (b : K) ≠ 0 := fun e => aux_sym_3389 (Subtype.ext e)
  have := div_mem (subset_adjoin k (aux_sym_4527 k A : Set K) (aux_lem_29562 hb)) (subset_adjoin k (aux_sym_4527 k A : Set K) b.2)
  rwa [Subalgebra.smul_def, smul_eq_mul, mul_div_cancel_left₀ _ aux_sym_8407] at this
theorem aux_lem_5791 {σ : Type} [Fintype σ] [DecidableEq σ] {O : ValuationSubring K} {u : σ → K} {i : σ} (h : aux_sym_2744 k O u i) : Over k O := fun c => by
  rcases eq_or_ne c 0 with rfl | c0
  · rw [map_zero]; exact O.zero_mem
  · have := h.2.2 (MvPolynomial.C c) (MvPolynomial.C_ne_zero.2 c0) (by simp [MvPolynomial.vars_C])
    rw [MvPolynomial.aeval_C] at this
    exact (O.valuation_le_one_iff _).1 this.le
end

theorem aux_sym_8515 (aux_sym_4050 : AuxNs2186.W.finsetDef_265) (aux_sym_5353 : AuxNs2186.W.auxDef_4493) (aux_sym_7649 : aux_sym_9017.auxDef_12162) : AuxNs2186.W.auxDef_4557 := by
  intro k K _ _ _ _ fg σ _ _ h D aux_sym_4243 T A β ⟨⟨m1, aux_sym_1112, aux_sym_9946⟩, un, D', h_step_34112, de⟩
  obtain rfl : D = D' := (aux_sym_7649 k K fg σ h aux_sym_4243.tb).1.unique aux_sym_4243 h_step_34112
  have aux_sym_7136 : ∀ O, aux_sym_6463 k σ A O → Over k O := fun O ⟨_, _, _, d, _⟩ => aux_lem_5791 d
  have aux_sym_4428 : ∀ O, aux_sym_6463 k σ A O → ∀ i, ∀ a ∈ O, h i * D i a ∈ O := fun O pa i a ha =>
    (aux_sym_5353 k K fg σ A O (h i • D i) pa).1 (aux_sym_4527 k A) (fun b => of_finset_lem_39) (eq_of_finset_lem_409 aux_sym_4243.tb aux_sym_9946) (fun a ha => ⟨ha O (aux_sym_7136 O pa) pa.1, (de i).2 a ha⟩) a trivial ha
  have aux_sym_6360 : ∀ O, aux_sym_6463 k σ A O → O.valuation β < 1 → ∀ i c, O.valuation (h i * D i c) ≤ O.valuation c := fun O pa l i =>
    (aux_sym_5353 k K fg σ A O (h i • D i) pa).2 β aux_sym_1112 l (fun b hb => aux_sym_4428 O pa i b (pa.1 b hb)) ((de i).1 O (aux_sym_7136 O pa) pa.1)
  refine ⟨fun i τ hτ => aux_sym_4050 k K fg σ h D aux_sym_4243 A ⟨fun x => (aux_sym_4243.tb.isAlgebraic.isAlgebraic x).tower_top_of_subalgebra_le (B := (adjoin k (A : Set K)).toSubalgebra)
    (Algebra.adjoin_le (range_subset_iff.2 fun i => subset_adjoin k (A : Set K) (aux_sym_9946 i)))⟩ _ fun O pa => ?_,
    fun O pa => ⟨fun e => ⟨fun i => pa.1 _ (aux_sym_9946 i), D, aux_sym_4243, fun i a _ ha => ?_⟩, aux_sym_6360 O pa⟩⟩
  · rw [← O.valuation_le_one_iff, map_div₀]
    refine div_le_one_of_le₀ ?_ zero_le'
    rcases ((O.valuation_le_one_iff _).2 (pa.1 β m1)).eq_or_lt with e | l
    · have u := un O (aux_sym_7136 O pa) pa.1 e τ (.inl hτ)
      rw [u]
      exact (O.valuation_le_one_iff _).2 (aux_sym_4428 O pa i τ ((O.valuation_le_one_iff _).1 u.le))
    · exact aux_sym_6360 O pa l i τ
  · have := (O.valuation_le_one_iff _).2 (aux_sym_4428 O pa i a ha)
    rwa [map_mul, un O (aux_sym_7136 O pa) pa.1 e _ (.inr ⟨i, rfl⟩), one_mul, O.valuation_le_one_iff] at this
end AuxNs2186.AuxNs2661.W

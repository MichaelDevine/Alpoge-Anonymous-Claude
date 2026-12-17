module
public import Proofs.MvPolynomial.MvpolyPolySubmoduleEq18
public import Proofs.MvPolynomial.MvpolyPolyFinrank18
public import Proofs.MvPolynomial.MvpolySubmoduleIdealMem6
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4202
open MvPolynomial

theorem ideal_card_le_of_mvpoly_lem {F ι κ : Type} [Field F] [CharZero F] [Fintype ι] [Fintype κ]
    (f : κ → MvPolynomial ι F) {m : ℕ} (hm : 1 ≤ m) (hf : ∀ k, (f k).IsHomogeneous m)
    (h0 : ∀ x : ι → AlgebraicClosure F, (∀ k, aeval x (f k) = 0) → x = 0) (b : ι) :
    ∃ N, 1 ≤ N ∧ N ≤ (Fintype.card ι * m + 1) ^ Fintype.card ι ∧ X b ^ N ∈ Ideal.span (Set.range f) := by
  classical
  have h_step_3470 : ∀ i, X i ∈ (Ideal.span (Set.range f)).radical := by
    intro i
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure F), mem_vanishingIdeal_iff]
    intro x hx
    have hx0 : x = 0 := h0 x fun k => (mem_zeroLocus_iff.1 hx) _ (Ideal.subset_span ⟨k, rfl⟩)
    simp [hx0]
  choose N hN using h_step_3470
  have aux_sym_5406 : ∀ i, X i ^ (∑ j, N j) ∈ Ideal.span (Set.range f) := by
    intro i
    rw [← Nat.sub_add_cancel (Finset.single_le_sum (fun j _ => Nat.zero_le (N j))
      (Finset.mem_univ i)), pow_add]
    exact Ideal.mul_mem_left _ _ (hN i)
  have hint := aux_sym_5167.V.aux_sym_7037.aux_sym_8946.AuxNs4891.mvpoly_of_ideal_lem f hm hf aux_sym_5406
  haveI : Infinite F := Infinite.of_injective _ (Nat.cast_injective (R := F))
  obtain ⟨y, hy, hind, h_step_6147⟩ := mvpoly_submodule_mem_lem f hm hf hint
  obtain ⟨N', h1, hN', hmem⟩ := ideal_card_le_of_mvpoly_lem_2 y hm (fun l => (hy l).1) hind b (h_step_6147 b)
  refine ⟨N', h1, hN', ?_⟩
  refine Ideal.span_le.2 ?_ hmem
  rintro _ ⟨l, rfl⟩
  exact (Submodule.span_le (p := (Ideal.span (Set.range f)).restrictScalars F)).2
    (fun z hz => Ideal.subset_span hz) (hy l).2

end AuxNs3019.AuxNs3294.AuxNs4202

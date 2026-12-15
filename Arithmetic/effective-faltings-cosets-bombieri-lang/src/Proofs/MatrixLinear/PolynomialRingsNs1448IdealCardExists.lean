module
public import Proofs.PolynomialRings.PolynomialRingsNs1448CoeffSumMem
public import Proofs.PolynomialRings.PolynomialRingsNs1448MatrixLinearLe
public import Proofs.MatrixLinear.MatrixLinearNs1978SubmoduleAbsProd
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1448
open MvPolynomial

theorem ideal_card_exists_of_mvpoly_poly_lem {F ι κ : Type} [Field F] [CharZero F] [Fintype ι] [Fintype κ]
    (f : κ → MvPolynomial ι F) {m : ℕ} (hm : 1 ≤ m) (hf : ∀ k, (f k).IsHomogeneous m)
    (h0 : ∀ x : ι → AlgebraicClosure F, (∀ k, aeval x (f k) = 0) → x = 0) (b : ι) :
    ∃ N, 1 ≤ N ∧ N ≤ (Fintype.card ι * m + 1) ^ Fintype.card ι ∧ X b ^ N ∈ Ideal.span (Set.range f) := by
  classical
  have h_integral_hyp_2 : ∀ i, X i ∈ (Ideal.span (Set.range f)).radical := by
    intro i
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure F), mem_vanishingIdeal_iff]
    intro x hx
    have hx0 : x = 0 := h0 x fun k => (mem_zeroLocus_iff.1 hx) _ (Ideal.subset_span ⟨k, rfl⟩)
    simp [hx0]
  choose N hN using h_integral_hyp_2
  have deriv_coeff_nat_deg_le_lem_6 : ∀ i, X i ^ (∑ j, N j) ∈ Ideal.span (Set.range f) := by
    intro i
    rw [← Nat.sub_add_cancel (Finset.single_le_sum (fun j _ => Nat.zero_le (N j))
      (Finset.mem_univ i)), pow_add]
    exact Ideal.mul_mem_left _ _ (hN i)
  have hint := Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.MatrixLinearNs1978.mvpoly_poly_prop_lem_170 f hm hf deriv_coeff_nat_deg_le_lem_6
  haveI : Infinite F := Infinite.of_injective _ (Nat.cast_injective (R := F))
  obtain ⟨y, hy, hind, h_step_hyp_7018⟩ := mvpoly_poly_submodule_mem_lem f hm hf hint
  obtain ⟨N', h1, hN', hmem⟩ := ideal_card_exists_of_mvpoly_poly_lem_4 y hm (fun l => (hy l).1) hind b (h_step_hyp_7018 b)
  refine ⟨N', h1, hN', ?_⟩
  refine Ideal.span_le.2 ?_ hmem
  rintro _ ⟨l, rfl⟩
  exact (Submodule.span_le (p := (Ideal.span (Set.range f)).restrictScalars F)).2
    (fun z hz => Ideal.subset_span hz) (hy l).2

end Corollaries.LogCotangent.PolynomialRingsNs1448

module
public import Proofs.MatrixLinear.MatrixLinearNs1930MvpolyPolyEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1182

private theorem sum_mem_lem_2000 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type}
    (t : Finset ι) (f : ι → Derivation R A A) (x : A) : (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

theorem sum_exists_lem_44 {E C K : Type} [Field E] [Field C] [Field K] [Algebra E C] [Algebra E K]
    [Algebra C K] [IsScalarTower E C K] [CharZero E] {m : ℕ} {y : Fin m → C} (hy : IsTranscendenceBasis E y)
    (D : Derivation E K K) :
    ∃ (Dc : Fin m → Derivation E C C) (PolynomialRingsNs280 : Fin m → Derivation E K K) (v : Derivation C K K),
      (∀ i f, PolynomialRingsNs280 i (algebraMap C K f) = algebraMap C K (Dc i f)) ∧
        ∀ x, D x = ∑ i, D (algebraMap C K (y i)) * PolynomialRingsNs280 i x + v x := by
  classical
  choose Dc h_step_hyp_3686 using fun i : Fin m => MatrixLinearNs1930.matrix_linear_eq_lem_168 (K := C) hy.1
    fun j => if i = j then (1 : C) else 0
  choose PolynomialRingsNs280 h_step_hyp_24056 using fun i => MatrixLinearNs1930.matrix_linear_eq_lem_13060 (K := K) (Dc i)
  set CoreArithmeticNs646 : Derivation E K K := D - ∑ i, D (algebraMap C K (y i)) • PolynomialRingsNs280 i with hD0
  have h_step_hyp_44076 : ∀ j, CoreArithmeticNs646.compAlgebraMap C (y j) = 0 := by
    intro j
    simp [hD0, Derivation.compAlgebraMap_apply, sum_mem_lem_2000, h_step_hyp_24056, h_step_hyp_3686]
  have h_step_hyp_18020 : ∀ f, CoreArithmeticNs646 (algebraMap C K f) = 0 := fun f => by
    have := MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 (CoreArithmeticNs646.compAlgebraMap C) (S := Set.range y)
      (by rintro _ ⟨j, rfl⟩; exact h_step_hyp_44076 j) (hy.isAlgebraic_field.isAlgebraic f)
    simpa [Derivation.compAlgebraMap_apply] using this
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := MatrixLinearNs1930.prime_spectrum_ideal_prop_lem CoreArithmeticNs646 h_step_hyp_18020
  refine ⟨Dc, PolynomialRingsNs280, v, h_step_hyp_24056, fun x => ?_⟩
  rw [core_arithmetic_eq_lem_15176, hD0]
  simp [Derivation.coe_sub, sum_mem_lem_2000, smul_eq_mul]

end Corollaries.LogCotangent.PolynomialRingsNs1182

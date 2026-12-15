import Proofs.CoreArithmetic.DCoreArithmeticStruct316

set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties.D

theorem ArtinGaloisNs1838.artin_galois_iff_of_mvpoly_poly_lem_72 {E ι : Type} [Field E] [CharZero E] {t : ℕ} (x : ι → E) (ψ : Fin t → MvPolynomial ι ℚ) :
    ∃ 𝒯 : Set (Set E), 𝒯.Finite ∧ ∀ O : ValuationSubring E, Over ℚ O → ((∃ T ∈ 𝒯, T ⊆ O) ↔ CoreArithmeticNs3170 ψ O x) := by
  refine ⟨(fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) '' {l | aeval x (ψ l) ≠ 0}, (Set.toFinite _).image _,
    fun O matrix_linear_eventually_lem_124 => ⟨?_, fun ⟨h, l, e⟩ => ⟨_, ⟨l, fun z => ?_, rfl⟩, Set.insert_subset ?_ (Set.range_subset_iff.2 h)⟩⟩⟩
  · rintro ⟨_, ⟨l, n, rfl⟩, h⟩
    have m : ∀ i, x i ∈ O := fun i => h (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    have a : ∀ P : MvPolynomial ι ℚ, aeval x P ∈ O := fun P => by
      induction P using MvPolynomial.induction_on with
      | C c => rw [aeval_C]; exact matrix_linear_eventually_lem_124 c
      | add p q hp hq => rw [map_add]; exact O.add_mem _ _ hp hq
      | mul_X p i hp => rw [map_mul, aeval_X]; exact O.mul_mem _ _ hp (m i)
    have b := (O.valuation_le_one_iff _).2 (h (Set.mem_insert _ _))
    rw [map_inv₀, inv_le_one₀ (O.valuation.pos_iff.2 n)] at b
    exact ⟨m, l, le_antisymm ((O.valuation_le_one_iff _).2 (a _)) b⟩
  · rw [z, map_zero] at e
    exact zero_ne_one e
  · exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀, e, inv_one])

theorem ArtinGaloisNs1838.artin_galois_prop_lem_26 {L : Type} [Field L] (i i' : Algebra ℚ L) (S : Set L) (x : L)
    (h : letI := i; IsAlgebraic (IntermediateField.adjoin ℚ S) x) :
    letI := i'; IsAlgebraic (IntermediateField.adjoin ℚ S) x := by
  obtain rfl : i = i' := Subsingleton.elim _ _
  exact h

attribute [local irreducible] IsMatrixSumEqPred matrixSumMatrixDef_20 sumDef_518

theorem artin_galois_lt_lem_136 : CoreArithmeticStruct316 → (∀ a, 0 < a → MatrixLinearNs206 a 0) → IsTensorLiouvilleEventuallyPred6 → ProjectiveVarieties.PolynomialRingsNs368 → IsPolynomialRingsEqPred1536 → ∀ a, 0 < a → IsMvpolyPolyCoeffExistsPred2 a 0 := by
  intro o hm cl fib sum_le_lem_864 a ha s N n d t E _ _ x ψ top polynomial_rings_eq_lem_2166 tac_step_4
  obtain ⟨𝒯, fin, hT⟩ := ArtinGaloisNs1838.artin_galois_iff_of_mvpoly_poly_lem_72 x ψ
  obtain ⟨c', θ, polynomial_rings_mem_lem_312, tor⟩ := hm a ha N n d (CoreArithmeticNs30 s N d)
  obtain ⟨𝒞, hC⟩ := cl _ _ _ _ _ _ θ tor
  obtain ⟨p, m, τ, f, g, polynomial_rings_eq_lem_3548, linear_recurrence_eq_lem_96, ga, fr⟩ := fib _ _ _ _ _ _ c' θ 𝒞 polynomial_rings_mem_lem_312 ℚ E (sumDef_518 x) 𝒯 ((hC E _).2 polynomial_rings_eq_lem_2166) fin
    fun T q O matrix_linear_eventually_lem_124 l => ⟨_, 1, tac_step_4 O ((hT O matrix_linear_eventually_lem_124).1 ⟨T, q, l⟩), (o.matrixSumMatrixDef_20 _ _ _ _).1.symm⟩
  exact ⟨p, τ, g, sum_le_lem_864 E _ t p m x ψ τ f top polynomial_rings_eq_lem_3548 linear_recurrence_eq_lem_96 fun O matrix_linear_eventually_lem_124 => by simpa only [hT O matrix_linear_eventually_lem_124] using fr O matrix_linear_eventually_lem_124,
    fun α => ArtinGaloisNs1838.artin_galois_prop_lem_26 _ _ _ _ (ga α)⟩

end ProjectiveVarieties.D

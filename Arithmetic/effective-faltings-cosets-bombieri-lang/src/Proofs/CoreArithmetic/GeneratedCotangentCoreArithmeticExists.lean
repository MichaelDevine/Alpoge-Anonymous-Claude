module
public import Proofs.PolynomialRings.GeneratedCotangentMvpolyPolyPrime
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRingsMvpolyPart3
public import Proofs.PolynomialRings.GeneratedCotangentHelpersPolynomialRingsEq
public import Proofs.CoreArithmetic.GeneratedCotangentCoreArithmeticNe

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent

theorem core_arithmetic_exists_lem_1266 {K : Type} [Field K] [CharZero K]
    (A : Subalgebra ℚ K) (hA : A.FG) (hK : ∀ x : K, ∃ p ∈ A, ∃ q ∈ A, x = p / q) {s : K}
    (h : ¬ IsIntegral A s⁻¹) :
    ∃ (O : ValuationSubring K) (δ : Derivation ℚ K K),
      (∀ a ∈ A, a ∈ O) ∧ (∀ a ∈ A, δ a ∈ O) ∧ δ s / s ∉ O := by
  obtain ⟨n, T, q, v, R, B, e, hT, hq, hvs, h_le_hyp_120, hR, hB, hBe, h_step_hyp_54058, hunit, hAB⟩ :=
    mvpoly_poly_prime_exists_lem_12 A hA hK h
  have h_le_hyp_8554 : R ≤ B := fun r hr =>
    (hB r).mpr (isIntegral_algebraMap (R := R) (A := K) (x := ⟨r, hr⟩))
  obtain ⟨d, hdR, h_le_hyp_7720, h_diff_hyp_96⟩ :=
    polynomial_rings_prop_of_mvpoly_poly_lem_738 _ T hT q hq v R B e hR h_le_hyp_8554 hBe h_step_hyp_54058
  obtain ⟨h1, h2⟩ :=
    polynomial_rings_ne_zero_lem_90 v R B h_le_hyp_8554 h_step_hyp_54058 (fun b hb => (hB b).mp hb) hunit d hdR h_le_hyp_7720
      h_le_hyp_120 h_diff_hyp_96
  obtain ⟨δ, h_step_hyp_56482, h_step_hyp_14206⟩ := core_arithmetic_ne_zero_lem_194 v (B : Set K) d _ h1 h2
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hvs
  have hvs' : v s < 1 := by
    rw [map_inv₀] at hvs
    exact (one_lt_inv₀ ((Valuation.pos_iff v).mpr hs0)).mp hvs
  refine ⟨v.valuationSubring, δ,
    fun a ha => (v.mem_valuationSubring_iff a).mpr (h_step_hyp_54058 a (hAB a ha)),
    fun a ha => (v.mem_valuationSubring_iff _).mpr (h_step_hyp_56482 a (hAB a ha)), ?_⟩
  rw [v.mem_valuationSubring_iff]
  exact not_le.mpr (h_step_hyp_14206 s hs0 hvs')

end Corollaries.GeneratedCotangent

import Proofs.PolynomialRings.PolynomialRingsNs1992CoreArithmeticValuesPart2

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992

variable {σ A : Type} [CommRing A]

private theorem coeff_eq_of_mvpoly_poly_lem_258 (w : σ → ℝ) (F G : MvPolynomial σ A) (m n : ℝ)
    (hF : ∀ x ∈ F.support, m ≤ weight w x) (hG : ∀ y ∈ G.support, n ≤ weight w y) (c : σ →₀ ℕ)
    (hc : weight w c = m + n) :
    (F * G).coeff c = (weightedHomogeneousComponent w m F * weightedHomogeneousComponent w n G).coeff c := by
  classical
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun idealDef_14 hxy => ?_
  have hsum : weight w idealDef_14.1 + weight w idealDef_14.2 = m + n := by
    rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hxy, hc]
  rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
  by_cases hx : F.coeff idealDef_14.1 = 0
  · simp [hx]
  by_cases hy : G.coeff idealDef_14.2 = 0
  · simp [hy]
  have h1 := hF _ (MvPolynomial.mem_support_iff.mpr hx)
  have h2 := hG _ (MvPolynomial.mem_support_iff.mpr hy)
  simp [show weight w idealDef_14.1 = m by linarith, show weight w idealDef_14.2 = n by linarith]

private theorem matrix_linear_exists_of_mvpoly_poly_lem_12 [IsDomain A] (w : σ → ℝ) (F G : MvPolynomial σ A) (a : σ →₀ ℕ)
    (ha : a ∈ F.support) (b : σ →₀ ℕ) (hb : b ∈ G.support) :
    ∃ c ∈ (F * G).support, weight w c ≤ weight w a + weight w b := by
  classical
  obtain ⟨a₀, ha₀, artin_galois_exists_of_submodule_matrix_lem⟩ := F.support.exists_min_image (weight w) ⟨a, ha⟩
  obtain ⟨b₀, hb₀, h_step_hyp_23352⟩ := G.support.exists_min_image (weight w) ⟨b, hb⟩
  set F₀ := weightedHomogeneousComponent w (weight w a₀) F
  set G₀ := weightedHomogeneousComponent w (weight w b₀) G
  have hF₀ : F₀ ≠ 0 := fun h => by
    have := congrArg (fun P : MvPolynomial σ A => P.coeff a₀) h
    rw [coeff_weightedHomogeneousComponent] at this
    simp at this
    exact MvPolynomial.mem_support_iff.mp ha₀ this
  have hG₀ : G₀ ≠ 0 := fun h => by
    have := congrArg (fun P : MvPolynomial σ A => P.coeff b₀) h
    rw [coeff_weightedHomogeneousComponent] at this
    simp at this
    exact MvPolynomial.mem_support_iff.mp hb₀ this
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp (mul_ne_zero hF₀ hG₀))
  have hwc : weight w c = weight w a₀ + weight w b₀ :=
    ((weightedHomogeneousComponent_isWeightedHomogeneous _ F).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous _ G)) (MvPolynomial.mem_support_iff.mp hc)
  refine ⟨c, ?_, ?_⟩
  · rw [MvPolynomial.mem_support_iff, coeff_eq_of_mvpoly_poly_lem_258 w F G _ _ artin_galois_exists_of_submodule_matrix_lem h_step_hyp_23352 c hwc]
    exact MvPolynomial.mem_support_iff.mp hc
  · rw [hwc]
    exact add_le_add (artin_galois_exists_of_submodule_matrix_lem a ha) (h_step_hyp_23352 b hb)

private theorem polynomial_rings_eq_lem_5906 (w : σ → ℝ) (c : σ →₀ ℕ) : weight (-w) c = -weight w c := by
  simp [weight_apply, Finsupp.sum]

theorem polynomial_rings_eq_lem_838 : MvpolyPolySuppStruct := by
  intro σ A _ _ w F G a ha b hb
  refine ⟨matrix_linear_exists_of_mvpoly_poly_lem_12 w F G a ha b hb, ?_⟩
  obtain ⟨c, hc, hle⟩ := matrix_linear_exists_of_mvpoly_poly_lem_12 (-w) F G a ha b hb
  refine ⟨c, hc, ?_⟩
  simp only [polynomial_rings_eq_lem_5906] at hle
  linarith

end Arithmetic2.PolynomialRingsNs1992

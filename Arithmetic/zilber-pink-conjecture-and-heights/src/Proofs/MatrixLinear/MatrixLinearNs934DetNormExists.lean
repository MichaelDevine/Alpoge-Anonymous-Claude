import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372DiffOnDiff

set_option autoImplicit false
noncomputable section
open Matrix Complex

namespace MatrixLinearNs2372.MatrixLinearNs934
variable {g : ℕ}

theorem det_norm_exists_lem_4 {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (hB : Base g M c 𝒯)
    {T : Finset (MatrixLinearNs1568 g M)} (hT : T ∈ 𝒯) (γ : IsMultiplicativeSpectrumPoint g) : ∃ T' ∈ 𝒯, ∀ σ ∈ absDef_314 g,
      ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (arithmeticAction γ.1 σ)‖ ^ 2 = ‖(den γ.1 σ).det‖ ^ (4 ^ g) * ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T' σ‖ ^ 2 := by
  classical
  obtain ⟨π, ζ, hζ, hπ, hs⟩ := hB.mono γ
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · refine ⟨T, hT, fun σ _ => ?_⟩
    have h1 : arithmeticAction γ.1 σ = σ := Subsingleton.elim _ _
    simp [h1, Matrix.det_isEmpty]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exfalso
    have hc := hB.card T hT
    have : IsEmpty (MatrixLinearNs1568 g 0) := ⟨fun f => (f (Sum.inl ⟨0, hg⟩)).elim0⟩
    rw [Finset.eq_empty_of_isEmpty T, Finset.card_empty] at hc
    exact (pow_ne_zero g (by norm_num : (4 : ℕ) ≠ 0)) hc.symm
  obtain ⟨U, hU, rfl⟩ : ∃ U ∈ 𝒯, T = U.map π.toEmbedding := by
    obtain ⟨U, hU, h⟩ := Finset.surj_on_of_inj_on_of_card_le (s := 𝒯) (t := 𝒯)
      (fun U _ => U.map π.toEmbedding) (fun U hU => hπ U hU)
      (fun U₁ U₂ _ _ h => Finset.map_injective _ h) le_rfl T hT
    exact ⟨U, hU, h⟩
  refine ⟨U, hU, fun σ hσ => ?_⟩
  obtain ⟨s, artin_galois_eq_lem_3870, hsi⟩ := hs σ hσ
  have hN : 8 * M ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  have hζ1 : ∀ i, ‖ζ i‖ = 1 := fun i => by
    have h := congrArg (‖·‖) (hζ i)
    simp only [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN).1 h
  have det_eq_lem_132 : ‖s‖ ^ 2 = ‖(den γ.1 σ).det‖ := by
    have h := congrArg (‖·‖) artin_galois_eq_lem_3870
    simp only [norm_pow] at h
    have h' : (‖s‖ ^ 2) ^ (8 * M ^ 2) = ‖(den γ.1 σ).det‖ ^ (8 * M ^ 2) := by
      rw [← pow_mul, ← h]; ring_nf
    exact (pow_left_inj₀ (by positivity) (norm_nonneg _) hN).1 h'
  have h_norm_hyp_100 : polynomial_rings_prop_of_mvpoly_poly_lem_412 M (U.map π.toEmbedding) (arithmeticAction γ.1 σ) = ∏ i ∈ U, (s * ζ i * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M σ i) := by
    simp only [polynomial_rings_prop_of_mvpoly_poly_lem_412, Finset.prod_map, Equiv.coe_toEmbedding, hsi]
  have hcard := hB.card U hU
  rw [h_norm_hyp_100, norm_prod]
  simp only [norm_mul, hζ1, mul_one]
  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, polynomial_rings_prop_of_mvpoly_poly_lem_412, norm_prod, mul_pow, ← pow_mul,
    mul_comm (4 ^ g) 2, pow_mul, det_eq_lem_132]

theorem matrix_linear_iff_of_matrix_lem_64 (σ : ArtinGaloisNs1088 g) {B : Matrix (Fin g) (Fin g) ℤ} (hB : B.IsSymm) :
    σ + B.map (Int.cast : ℤ → ℂ) ∈ absDef_314 g ↔ σ ∈ absDef_314 g := by
  have core_arithmetic_eq_of_has_deriv_lem : (σ + B.map (Int.cast : ℤ → ℂ)).map im = σ.map im := by
    ext i j; simp
  have hBs : (B.map (Int.cast : ℤ → ℂ)).IsSymm := hB.map _
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by rwa [core_arithmetic_eq_of_has_deriv_lem] at h2⟩
    simpa using h1.sub hBs
  · rintro ⟨h1, h2⟩
    exact ⟨h1.add hBs, by rwa [core_arithmetic_eq_of_has_deriv_lem]⟩

theorem matrix_linear_prop_lem_16 (h_step_hyp_7288 : PolynomialRingsNs1328) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (hB : Base g M c 𝒯)
    (h7 : ∀ γ : IsMultiplicativeSpectrumPoint g, ∀ τ ∈ absDef_314 g,
      ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ)‖ ^ 2 = ‖(den γ.1 τ).det‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ 2)
    {B : Matrix (Fin g) (Fin g) ℤ} (hBs : B.IsSymm) {T : Finset (MatrixLinearNs1568 g M)} (hT : T ∈ 𝒯) :
    ∃ T' ∈ 𝒯, ∀ σ ∈ absDef_314 g, ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T σ‖ = ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T' (σ + B.map (Int.cast : ℤ → ℂ))‖ ∧
      ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M σ‖ = ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (σ + B.map (Int.cast : ℤ → ℂ))‖ := by
  obtain ⟨γ, hγ⟩ := (h_step_hyp_7288 g).1 (-B) (by simpa using hBs.neg)
  obtain ⟨T', hT', h⟩ := det_norm_exists_lem_4 hB hT γ
  refine ⟨T', hT', fun σ hσ => ?_⟩
  have hσ' : σ + B.map (Int.cast : ℤ → ℂ) ∈ absDef_314 g := (matrix_linear_iff_of_matrix_lem_64 σ hBs).2 hσ
  have hact : arithmeticAction γ.1 (σ + B.map (Int.cast : ℤ → ℂ)) = σ := by
    rw [(hγ _).1]
    ext i j
    simp
  have hden : (den γ.1 (σ + B.map (Int.cast : ℤ → ℂ))).det = 1 := by
    rw [(hγ _).2, Matrix.det_one]
  have h1 := h _ hσ'
  have h2 := h7 γ _ hσ'
  rw [hact, hden] at h1 h2
  simp only [norm_one, one_pow, one_mul] at h1 h2
  exact ⟨(pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1,
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2⟩

end MatrixLinearNs2372.MatrixLinearNs934

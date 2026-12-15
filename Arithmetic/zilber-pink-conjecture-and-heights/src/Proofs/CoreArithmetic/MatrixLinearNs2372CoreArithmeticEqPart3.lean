import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372DiffOnDiff
import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmetic472
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearMatrix
import Proofs.CombinatoricsGraph.MatrixLinearNs2372BaseMvpolyPolyEq

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex

variable {g : ℕ}

private theorem core_arithmetic_eq_lem_24950 (γ δ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction (γ * δ).1 τ = arithmeticAction γ.1 (arithmeticAction δ.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := abelian_heights_eq_lem_1568 g
  have hmul : combinatoricsGraphDef_32 (γ * δ).1 = combinatoricsGraphDef_32 γ.1 * combinatoricsGraphDef_32 δ.1 := by
    exact Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [h1, h1, h1, hmul, ((h4 _ (h2 δ).1).2 τ hτ).2.2 _ (h2 γ).1]

private theorem core_arithmetic_eq_lem_248 (τ : ArtinGaloisNs1088 g) : arithmeticAction (1 : IsMultiplicativeSpectrumPoint g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := abelian_heights_eq_lem_1568 g
  have matrix_linear_le_lem_796 : combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint g).1 = 1 := by simp [combinatoricsGraphDef_32]
  rw [h1, matrix_linear_le_lem_796, (h3 τ).1]

private theorem polynomial_rings_mem_lem_578 (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) : arithmeticAction γ.1 τ ∈ absDef_314 g := by
  obtain ⟨h1, h2, -, h4⟩ := abelian_heights_eq_lem_1568 g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private theorem cont_eq_lem_52 (γ : IsMultiplicativeSpectrumPoint g) : ContinuousOn (arithmeticAction γ.1) (absDef_314 g) := by
  obtain ⟨h1, h2, -, h4⟩ := abelian_heights_eq_lem_1568 g
  have : arithmeticAction γ.1 = artinGaloisDef_1512 (combinatoricsGraphDef_32 γ.1) := funext fun τ => h1 γ.1 τ
  rw [this]
  exact (h4 _ (h2 γ).1).1

private theorem card_norm_le_lem_26 {M : ℕ} {σ τ : ArtinGaloisNs1088 g} (π : MatrixLinearNs1568 g M ≃ MatrixLinearNs1568 g M) (ζ : MatrixLinearNs1568 g M → ℂ)
    (hζ : ∀ i, ‖ζ i‖ = 1) (s : ℂ) (h : ∀ i, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M σ (π i) = s * ζ i * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i)
    (T : Finset (MatrixLinearNs1568 g M)) :
    ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M σ‖ ≤ ‖s‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ∧
      ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M (T.map π.toEmbedding) σ‖ = ‖s‖ ^ T.card * ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ‖ := by
  constructor
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    rw [← π.apply_symm_apply j, h, norm_mul, norm_mul, hζ, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
  · simp only [polynomial_rings_prop_of_mvpoly_poly_lem_412, Finset.prod_map, Equiv.coe_toEmbedding, h, norm_prod, norm_mul, hζ,
      Finset.prod_mul_distrib, Finset.prod_const, norm_pow, one_pow, mul_one]

theorem core_arithmetic_eq_lem_2144 : IsCompactNormExistsPred := by
  intro g M 𝒯 hL ε hε
  obtain ⟨-, hnormal, hfin, -⟩ := core_arithmetic_le_lem_1154 g M 𝒯 hL
  obtain ⟨hM, -, c, c', -, hc', hcc, -, h_step_hyp_26672, -, hB⟩ := hL
  obtain ⟨-, h_step_hyp_8128, h_step_hyp_22892, -, -⟩ := matrix_linear_eq_lem_7884 g
  obtain ⟨C, δ, hδ, h_exists_hyp_268⟩ := hB.decay
  set R : ℝ := -Real.log (ε * δ ^ 4 ^ g / C) / δ with hR
  set K₀ : Set (ArtinGaloisNs1088 g) := {σ | CombinatoricsGraphNs10 c' σ ∧ sumDef_590 σ ≤ R}
  have h_subset_hyp_60 : K₀ ⊆ absDef_314 g := fun σ hσ => hσ.1.1
  set reps : Set (IsMultiplicativeSpectrumPoint g) := Set.range fun q : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M => q.out
  have h_finite_hyp_160 : reps.Finite := Set.finite_range _
  refine ⟨⋃ r ∈ reps, arithmeticAction r.1 '' K₀, ?_, ?_, ?_⟩
  · exact Set.iUnion₂_subset fun r _ => Set.image_subset_iff.2 fun σ hσ => polynomial_rings_mem_lem_578 r (h_subset_hyp_60 hσ)
  · exact h_finite_hyp_160.isCompact_biUnion fun r _ =>
      (h_step_hyp_22892 c' R hc').image_of_continuousOn ((cont_eq_lem_52 r).mono h_subset_hyp_60)
  intro T hT τ hτ hineq
  obtain ⟨γ, hγ⟩ := h_step_hyp_26672 τ hτ
  have hσ : CombinatoricsGraphNs10 c' (arithmeticAction γ.1 τ) := h_step_hyp_8128 c c' _ hc' hcc hγ
  obtain ⟨π, ζ, hζ, h_step_hyp_41560, hs⟩ := hB.mono γ
  obtain ⟨s, -, hsi⟩ := hs τ hτ
  have h_norm_hyp_56 : ∀ i, ‖ζ i‖ = 1 := fun i =>
    norm_eq_one_of_pow_eq_one (hζ i) (mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne'))
  obtain ⟨hnorm, h_norm_hyp_100⟩ := card_norm_le_lem_26 π ζ h_norm_hyp_56 s hsi T
  rw [hB.card T hT] at h_norm_hyp_100
  have h_eq_hyp_4880 : ε * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ)‖ ^ 4 ^ g ≤ ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M (T.map π.toEmbedding) (arithmeticAction γ.1 τ)‖ := by
    rw [h_norm_hyp_100]
    calc ε * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ)‖ ^ 4 ^ g ≤ ε * (‖s‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖) ^ 4 ^ g := by gcongr
      _ = ‖s‖ ^ 4 ^ g * (ε * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ 4 ^ g) := by ring
      _ ≤ ‖s‖ ^ 4 ^ g * ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ‖ := by gcongr
  obtain ⟨⟨i, hi⟩, -, h_step_hyp_7058⟩ := h_exists_hyp_268 _ hσ
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ε * δ ^ 4 ^ g ≤ C * Real.exp (-(δ * sumDef_590 (arithmeticAction γ.1 τ))) := by
    calc ε * δ ^ 4 ^ g ≤ ε * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ)‖ ^ 4 ^ g := by
          gcongr
          exact hi.trans (norm_le_pi_norm _ i)
      _ ≤ _ := h_eq_hyp_4880
      _ ≤ _ := h_step_hyp_7058 _ (h_step_hyp_41560 T hT)
  have hpos : 0 < ε * δ ^ 4 ^ g := by positivity
  have hC : 0 < C := by
    by_contra hC
    have : C * Real.exp (-(δ * sumDef_590 (arithmeticAction γ.1 τ))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hC) (Real.exp_pos _).le
    linarith
  have matrix_linear_mem_lem_1702 : sumDef_590 (arithmeticAction γ.1 τ) ≤ R := by
    have h1 : ε * δ ^ 4 ^ g / C ≤ Real.exp (-(δ * sumDef_590 (arithmeticAction γ.1 τ))) := by
      rw [div_le_iff₀ hC]; linarith
    have h2 := Real.log_le_log (div_pos hpos hC) h1
    rw [Real.log_exp] at h2
    rw [hR, le_div_iff₀ hδ]
    linarith
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (artin_galois_exists_of_submodule_lem g M) γ⁻¹
  set r : IsMultiplicativeSpectrumPoint g := (QuotientGroup.mk γ⁻¹ : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M).out
  refine ⟨r * h⁻¹ * r⁻¹, hnormal.conj_mem _ (inv_mem h.2) r, arithmeticAction r.1 (arithmeticAction γ.1 τ),
    Set.mem_biUnion ⟨_, rfl⟩ ⟨_, ⟨hσ, matrix_linear_mem_lem_1702⟩, rfl⟩, ?_⟩
  have h_ne_zero_hyp_1246 : arithmeticAction γ.1 τ ∈ absDef_314 g := hσ.1
  rw [← core_arithmetic_eq_lem_24950 _ _ h_ne_zero_hyp_1246, ← core_arithmetic_eq_lem_24950 _ _ hτ]
  have : r * h⁻¹ * r⁻¹ * r * γ = 1 := by rw [hh, Subgroup.coe_inv]; group
  rw [this, core_arithmetic_eq_lem_248]

end MatrixLinearNs2372

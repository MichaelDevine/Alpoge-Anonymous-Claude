import Mathlib
import Proofs.Convex.ConvexMvpolyMatrix3
import Proofs.Matrix.MatrixDetRingHom14
import Proofs.Matrix.MatrixComplexContinuous3
import Proofs.MvPolynomial.MvpolyPolyMatrixEq41

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix Complex

variable {g : ℕ}

private theorem aux_sym_10662 (γ δ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 (γ * δ).1 τ = aux_sym_47 γ.1 (aux_sym_47 δ.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := aux_lem_15994 g
  have hmul : aux_sym_345 (γ * δ).1 = aux_sym_345 γ.1 * aux_sym_345 δ.1 := by
    exact Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [h1, h1, h1, hmul, ((h4 _ (h2 δ).1).2 τ hτ).2.2 _ (h2 γ).1]

private theorem aux_sym_324 (τ : aux_sym_3628 g) : aux_sym_47 (1 : aux_sym_5458 g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := aux_lem_15994 g
  have aux_sym_3753 : aux_sym_345 (1 : aux_sym_5458 g).1 = 1 := by simp [aux_sym_345]
  rw [h1, aux_sym_3753, (h3 τ).1]

private theorem aux_sym_9938 (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) : aux_sym_47 γ.1 τ ∈ aux_sym_5808 g := by
  obtain ⟨h1, h2, -, h4⟩ := aux_lem_15994 g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private theorem continuous_lem_25 (γ : aux_sym_5458 g) : ContinuousOn (aux_sym_47 γ.1) (aux_sym_5808 g) := by
  obtain ⟨h1, h2, -, h4⟩ := aux_lem_15994 g
  have : aux_sym_47 γ.1 = complexDef_601 (aux_sym_345 γ.1) := funext fun τ => h1 γ.1 τ
  rw [this]
  exact (h4 _ (h2 γ).1).1

private theorem norm_card_le_of_complex_lem_19 {M : ℕ} {σ τ : aux_sym_3628 g} (π : aux_sym_6119 g M ≃ aux_sym_6119 g M) (ζ : aux_sym_6119 g M → ℂ)
    (hζ : ∀ i, ‖ζ i‖ = 1) (s : ℂ) (h : ∀ i, aux_sym_9136 M σ (π i) = s * ζ i * aux_sym_9136 M τ i)
    (T : Finset (aux_sym_6119 g M)) :
    ‖aux_sym_9136 M σ‖ ≤ ‖s‖ * ‖aux_sym_9136 M τ‖ ∧
      ‖aux_sym_4076 M (T.map π.toEmbedding) σ‖ = ‖s‖ ^ T.card * ‖aux_sym_4076 M T τ‖ := by
  constructor
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    rw [← π.apply_symm_apply j, h, norm_mul, norm_mul, hζ, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
  · simp only [aux_sym_4076, Finset.prod_map, Equiv.coe_toEmbedding, h, norm_prod, norm_mul, hζ,
      Finset.prod_mul_distrib, Finset.prod_const, norm_pow, one_pow, mul_one]

theorem aux_lem_2930 : aux_sym_672 := by
  intro g M 𝒯 hL ε hε
  obtain ⟨-, hnormal, hfin, -⟩ := aux_lem_5356 g M 𝒯 hL
  obtain ⟨hM, -, c, c', -, hc', hcc, -, h_step_23599, -, hB⟩ := hL
  obtain ⟨-, h_step_7145, h_step_20265, -, -⟩ := aux_lem_18559 g
  obtain ⟨C, δ, hδ, h_step_31253⟩ := hB.decay
  set R : ℝ := -Real.log (ε * δ ^ 4 ^ g / C) / δ with hR
  set K₀ : Set (aux_sym_3628 g) := {σ | AuxNs143 c' σ ∧ sumDef_219 σ ≤ R}
  have h_step_9580 : K₀ ⊆ aux_sym_5808 g := fun σ hσ => hσ.1.1
  set reps : Set (aux_sym_5458 g) := Set.range fun q : aux_sym_5458 g ⧸ aux_sym_472 g M => q.out
  have h_step_38571 : reps.Finite := Set.finite_range _
  refine ⟨⋃ r ∈ reps, aux_sym_47 r.1 '' K₀, ?_, ?_, ?_⟩
  · exact Set.iUnion₂_subset fun r _ => Set.image_subset_iff.2 fun σ hσ => aux_sym_9938 r (h_step_9580 hσ)
  · exact h_step_38571.isCompact_biUnion fun r _ =>
      (h_step_20265 c' R hc').image_of_continuousOn ((continuous_lem_25 r).mono h_step_9580)
  intro T hT τ hτ hineq
  obtain ⟨γ, hγ⟩ := h_step_23599 τ hτ
  have hσ : AuxNs143 c' (aux_sym_47 γ.1 τ) := h_step_7145 c c' _ hc' hcc hγ
  obtain ⟨π, ζ, hζ, h_step_36673, hs⟩ := hB.mono γ
  obtain ⟨s, -, hsi⟩ := hs τ hτ
  have h_step_20110 : ∀ i, ‖ζ i‖ = 1 := fun i =>
    norm_eq_one_of_pow_eq_one (hζ i) (mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne'))
  obtain ⟨hnorm, h_step_34581⟩ := norm_card_le_of_complex_lem_19 π ζ h_step_20110 s hsi T
  rw [hB.card T hT] at h_step_34581
  have h_step_28292 : ε * ‖aux_sym_9136 M (aux_sym_47 γ.1 τ)‖ ^ 4 ^ g ≤ ‖aux_sym_4076 M (T.map π.toEmbedding) (aux_sym_47 γ.1 τ)‖ := by
    rw [h_step_34581]
    calc ε * ‖aux_sym_9136 M (aux_sym_47 γ.1 τ)‖ ^ 4 ^ g ≤ ε * (‖s‖ * ‖aux_sym_9136 M τ‖) ^ 4 ^ g := by gcongr
      _ = ‖s‖ ^ 4 ^ g * (ε * ‖aux_sym_9136 M τ‖ ^ 4 ^ g) := by ring
      _ ≤ ‖s‖ ^ 4 ^ g * ‖aux_sym_4076 M T τ‖ := by gcongr
  obtain ⟨⟨i, hi⟩, -, h_step_6181⟩ := h_step_31253 _ hσ
  have aux_sym_8976 : ε * δ ^ 4 ^ g ≤ C * Real.exp (-(δ * sumDef_219 (aux_sym_47 γ.1 τ))) := by
    calc ε * δ ^ 4 ^ g ≤ ε * ‖aux_sym_9136 M (aux_sym_47 γ.1 τ)‖ ^ 4 ^ g := by
          gcongr
          exact hi.trans (norm_le_pi_norm _ i)
      _ ≤ _ := h_step_28292
      _ ≤ _ := h_step_6181 _ (h_step_36673 T hT)
  have hpos : 0 < ε * δ ^ 4 ^ g := by positivity
  have hC : 0 < C := by
    by_contra hC
    have : C * Real.exp (-(δ * sumDef_219 (aux_sym_47 γ.1 τ))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hC) (Real.exp_pos _).le
    linarith
  have aux_sym_6778 : sumDef_219 (aux_sym_47 γ.1 τ) ≤ R := by
    have h1 : ε * δ ^ 4 ^ g / C ≤ Real.exp (-(δ * sumDef_219 (aux_sym_47 γ.1 τ))) := by
      rw [div_le_iff₀ hC]; linarith
    have h2 := Real.log_le_log (div_pos hpos hC) h1
    rw [Real.log_exp] at h2
    rw [hR, le_div_iff₀ hδ]
    linarith
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (aux_sym_472 g M) γ⁻¹
  set r : aux_sym_5458 g := (QuotientGroup.mk γ⁻¹ : aux_sym_5458 g ⧸ aux_sym_472 g M).out
  refine ⟨r * h⁻¹ * r⁻¹, hnormal.conj_mem _ (inv_mem h.2) r, aux_sym_47 r.1 (aux_sym_47 γ.1 τ),
    Set.mem_biUnion ⟨_, rfl⟩ ⟨_, ⟨hσ, aux_sym_6778⟩, rfl⟩, ?_⟩
  have h_step_34880 : aux_sym_47 γ.1 τ ∈ aux_sym_5808 g := hσ.1
  rw [← aux_sym_10662 _ _ h_step_34880, ← aux_sym_10662 _ _ hτ]
  have : r * h⁻¹ * r⁻¹ * r * γ = 1 := by rw [hh, Subgroup.coe_inv]; group
  rw [this, aux_sym_324]

end aux_sym_9078

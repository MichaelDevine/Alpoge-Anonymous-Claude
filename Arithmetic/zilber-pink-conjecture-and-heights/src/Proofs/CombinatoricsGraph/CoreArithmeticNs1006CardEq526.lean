import Mathlib
import Proofs.CoreArithmetic.CoreArithmeticNs1006CoreArithmeticEqPart2
import Proofs.CombinatoricsGraph.MatrixLinearNs2372BaseMvpolyPolyEq
import Proofs.MatrixLinear.MatrixLinearNs2372DiffProdMem
import Proofs.ConvexMeasure.MatrixLinearNs2372MatrixLinearEq
import Proofs.CombinatoricsGraph.MatrixLinearNs2372NormEq428
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearMem

set_option autoImplicit false

namespace CoreArithmeticNs192.CoreArithmeticNs1006
open Matrix Complex Filter Topology MatrixLinearNs2372

variable {g : ℕ} {Δ : Subgroup (IsMultiplicativeSpectrumPoint g)}

private lemma card_eq_lem_526 {M : ℕ} {τ τ' : ArtinGaloisNs1088 g} {t : ℂ} (T : Finset (MatrixLinearNs1568 g M))
    (h : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ' = t • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) : polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ' = t ^ T.card * polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ := by
  simp only [polynomial_rings_prop_of_mvpoly_poly_lem_412, h, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]

private lemma card_norm_le_lem_46 {M : ℕ} (T : Finset (MatrixLinearNs1568 g M)) (τ : ArtinGaloisNs1088 g) :
    ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ‖ ≤ ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ T.card := by
  rw [polynomial_rings_prop_of_mvpoly_poly_lem_412, norm_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_le_pi_norm (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) i

private lemma matrix_linear_prop_lem_698 {M : ℕ} (hθ : ∀ i, IsDiffOnDiffMatrixMemPred fun τ : ArtinGaloisNs1088 g => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i)
    (T : Finset (MatrixLinearNs1568 g M)) : IsDiffOnDiffMatrixMemPred (polynomial_rings_prop_of_mvpoly_poly_lem_412 M T) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [IsDiffOnDiffMatrixMemPred, polynomial_rings_prop_of_mvpoly_poly_lem_412, differentiableOn_const]
  | insert i T hi ih =>
    simp only [IsDiffOnDiffMatrixMemPred, polynomial_rings_prop_of_mvpoly_poly_lem_412, Finset.prod_insert hi] at ih ⊢
    exact (hθ i).mul ih

theorem matrix_linear_eq_of_mvpoly_poly_lem_8 {M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (hL : ConvexMeasureCellNs8 g M 𝒯) {𝔩 : Lie g} {τ₀ : ArtinGaloisNs1088 g} (hN : ArtinGaloisNs1668 𝔩 τ₀)
    (hΔ : MatrixLinearNs1254 M (submoduleAbsDef 𝔩 τ₀) Δ) : ∃ C : ℕ, ∀ k : ℕ, ∃ E : Finset (ArtinGaloisNs1088 g), ↑E ⊆ submoduleAbsDef 𝔩 τ₀ ∧ E.card ≤ C * (k + 1) ^ finrankDef_12 𝔩 τ₀ ∧
      ∀ u, NormStruct26 (submoduleAbsDef 𝔩 τ₀) Δ M k u → (∀ τ ∈ E, u τ = 0) → ∀ τ ∈ submoduleAbsDef 𝔩 τ₀, u τ = 0 := by
  classical
  have h2 := core_arithmetic_le_lem_1154
  have h3 := matrix_linear_eq_lem_1338
  have h4 := convex_measure_eq_zero_lem_822
  have core_arithmetic_eq_lem_23628 := combinatorics_graph_eq_lem_1618
  have h_dvd_hyp_98 := matrix_linear_eq_lem_8398
  obtain ⟨-, -, -, c', -, -, -, -, -, -, hB⟩ := id hL
  have h_step_hyp_15398 : τ₀ ∈ absDef_314 g := hN.1
  have hws : submoduleAbsDef 𝔩 τ₀ ⊆ absDef_314 g := fun τ hτ => hτ.1
  obtain ⟨T, hT, h_ne_zero_hyp_318⟩ := hB.polynomial_rings_prop_of_mvpoly_poly_lem_412 τ₀ h_step_hyp_15398
  have hcard : T.card = 4 ^ g := hB.card T hT
  obtain ⟨K, h_step_hyp_29708, hKc, hK⟩ := matrix_linear_le_of_mvpoly_poly_lem_2 hL hN hΔ hT
  obtain ⟨D, Φ, hΦ⟩ := h3 g 𝔩 τ₀ hN
  obtain ⟨Ψ, h_step_hyp_22054, h_eq_hyp_8610⟩ := hΦ.inv
  have h_mem_hyp_1606 : ∀ x ∈ D, Φ x ∈ submoduleAbsDef 𝔩 τ₀ := fun x hx => hΦ.IsAbsExistsPred156 ▸ Set.mem_image_of_mem Φ hx
  obtain ⟨hstab, -, -, hnz, -⟩ := h2 g M 𝒯 hL
  have h_eq_hyp_4418 := (h_dvd_hyp_98 g M 𝒯 hL (submoduleAbsDef 𝔩 τ₀) τ₀ _ D Φ hws hΦ).1
  have hθ : ∀ i, IsDiffOnDiffMatrixMemPred fun τ : ArtinGaloisNs1088 g => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i := hB.artin_galois_prop_lem_1672
  have hwc : ContinuousOn (fun x => ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (Φ x)‖) D :=
    (continuousOn_pi.2 fun i => (h_eq_hyp_4418 _ (hθ i)).continuousOn).norm
  have h_lt_hyp_888 : ∀ x ∈ D, 0 < ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (Φ x)‖ := fun x hx =>
    norm_pos_iff.2 (hnz _ (hws (h_mem_hyp_1606 x hx)))
  have h_subset_hyp_166 : Ψ '' K ⊆ D := by
    rintro _ ⟨τ, hτ, rfl⟩
    have hτ' : τ ∈ Φ '' D := by rw [hΦ.IsAbsExistsPred156]; exact h_step_hyp_29708 hτ
    obtain ⟨x, hx, rfl⟩ := hτ'
    rw [h_eq_hyp_8610 x hx]
    exact hx
  have h_compact_hyp_18 : IsCompact (Ψ '' K) := hKc.image_of_continuousOn (h_step_hyp_22054.mono (h_step_hyp_29708.trans hws))
  obtain ⟨C₆, h_le_hyp_10510⟩ := core_arithmetic_eq_lem_23628 _ D (Ψ '' K) _ hΦ.op h_compact_hyp_18 h_subset_hyp_166 hwc h_lt_hyp_888
  refine ⟨C₆ * (4 ^ g + 1) ^ finrankDef_12 𝔩 τ₀, fun k => ?_⟩
  obtain ⟨E₀, h_step_hyp_46070, h_step_hyp_9286, h_step_hyp_40588⟩ := h_le_hyp_10510 (4 ^ g * (k + 1) + k)
  refine ⟨E₀.image Φ, ?_, ?_, ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨x, hx, rfl⟩
    exact h_mem_hyp_1606 x (h_step_hyp_46070 hx)
  · refine Finset.card_image_le.trans (h_step_hyp_9286.trans (le_of_eq ?_))
    rw [show 4 ^ g * (k + 1) + k + 1 = (4 ^ g + 1) * (k + 1) by ring, mul_pow, mul_assoc]
  intro u hu hE
  have hf1 := h_eq_hyp_4418 _ ((matrix_linear_prop_lem_698 hθ T).pow (k + 1))
  have hf2 := diff_on_diff_eq_lem_20 hΦ hu.artin_galois_prop_lem_1672
  have witt_subspace_eq_zero_lem_174 : ∀ x ∈ E₀, polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (Φ x) ^ (k + 1) * u (Φ x) = 0 := fun x hx => by
    rw [hE (Φ x) (Finset.mem_image_of_mem Φ hx), mul_zero]
  have core_arithmetic_le_of_inj_lem_6 : ∀ s : ℝ, 0 ≤ s → (∀ τ ∈ submoduleAbsDef 𝔩 τ₀,
      ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ ^ (k + 1) * u τ‖ ≤ s * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ (4 ^ g * (k + 1) + k)) →
      ∀ τ ∈ submoduleAbsDef 𝔩 τ₀, ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ ^ (k + 1) * u τ‖ ≤ s / 2 * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro s hs hPs τ hτ
    rcases hK k u s hu hs hPs τ hτ with ⟨γ, hγ, τ', hτ', rfl⟩ | h
    · have h_step_hyp_51768 : τ' ∈ Φ '' D := by rw [hΦ.IsAbsExistsPred156]; exact h_step_hyp_29708 hτ'
      obtain ⟨x, hx, rfl⟩ := h_step_hyp_51768
      have hxs : Φ x ∈ absDef_314 g := hws (h_mem_hyp_1606 x hx)
      have key : ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (Φ x) ^ (k + 1) * u (Φ x)‖ ≤
          s / 2 * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (Φ x)‖ ^ (4 ^ g * (k + 1) + k) :=
        h_step_hyp_40588 (fun y => polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (Φ y) ^ (k + 1) * u (Φ y)) s (hf1.mul hf2) witt_subspace_eq_zero_lem_174
          (fun y hy => hPs (Φ y) (h_mem_hyp_1606 y hy)) x ⟨Φ x, hτ', h_eq_hyp_8610 x hx⟩
      obtain ⟨t, -, ht⟩ := (hstab γ).1  (hΔ.le hγ) (Φ x) hxs
      have e1 : polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (arithmeticAction γ.1 (Φ x)) ^ (k + 1) * u (arithmeticAction γ.1 (Φ x)) =
          t ^ (4 ^ g * (k + 1) + k) *   (polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (Φ x) ^ (k + 1) * u (Φ x)) := by
        rw [card_eq_lem_526 T ht,               hu.inv _ (h_mem_hyp_1606 x hx) _ hτ t ⟨⟨γ, hγ, rfl⟩, ht⟩, hcard]
        generalize 4 ^ g = N
        ring
      rw [e1, ht, norm_mul, norm_smul,  norm_pow, mul_pow]
      calc ‖t‖ ^ (4 ^ g * (k + 1) + k)  * ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (Φ x) ^ (k + 1) * u (Φ x)‖
          ≤ ‖t‖ ^ (4 ^ g * (k + 1) +    k) * (s / 2 * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (Φ x)‖ ^ (4 ^ g * (k + 1) + k)) :=
            mul_le_mul_of_nonneg_left   key (by positivity)
        _ = _ := by ring
    · exact h
  obtain ⟨MatrixLinearNs2538, h_eq_hyp_7768⟩ := hu.bdd
  have hP0 : ∀ τ ∈ submoduleAbsDef 𝔩 τ₀,
      ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ ^ (k + 1) * u τ‖ ≤ max MatrixLinearNs2538 0 * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro τ hτ
    have h1 : ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ‖ ≤ ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ (4 ^ g) := hcard ▸ card_norm_le_lem_46 T τ
    rw [norm_mul, norm_pow]
    calc ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ‖ ^ (k + 1) * ‖u τ‖
        ≤ (‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ (4 ^ g)) ^ (k + 1) * (max MatrixLinearNs2538 0 * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ k) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _)
            ((h_eq_hyp_7768 τ hτ).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = max MatrixLinearNs2538 0 * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ (4 ^ g * (k + 1) + k) := by
          rw [← pow_mul, pow_add]
          ring
  have h_step_hyp_54458 : ∀ j : ℕ, ∀ τ ∈ submoduleAbsDef 𝔩 τ₀,
      ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ ^ (k + 1) * u τ‖ ≤ max MatrixLinearNs2538 0 / 2 ^ j * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro j
    induction j with
    | zero => simpa using hP0
    | succ j ih =>
      have := core_arithmetic_le_of_inj_lem_6 _ (by positivity) ih
      simpa [pow_succ, div_div] using this
  have hF0 : ∀ τ ∈ submoduleAbsDef 𝔩 τ₀, polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ ^ (k + 1) * u τ = 0 := by
    intro τ hτ
    have hlim : Tendsto (fun j : ℕ => max MatrixLinearNs2538 0 / 2 ^ j * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ (4 ^ g * (k + 1) + k))
        atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := max MatrixLinearNs2538 0)).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))).mul_const
        (‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ (4 ^ g * (k + 1) + k))
      rwa [zero_mul] at this
    exact norm_le_zero_iff.1 (ge_of_tendsto' hlim fun j => h_step_hyp_54458 j τ hτ)
  intro τ hτ
  have hτ' : τ ∈ Φ '' D := by rw [hΦ.IsAbsExistsPred156]; exact hτ
  obtain ⟨x, hx, rfl⟩ := hτ'
  rcases (h4 _ D _ hΦ.op hΦ.conv hf1).2 _ hf2 (fun y hy => hF0 _ (h_mem_hyp_1606 y hy)) with h | h
  · exact absurd (h 0 hΦ.zero) (by rw [hΦ.val]; exact pow_ne_zero _ h_ne_zero_hyp_318)
  · exact h x hx

end CoreArithmeticNs192.CoreArithmeticNs1006

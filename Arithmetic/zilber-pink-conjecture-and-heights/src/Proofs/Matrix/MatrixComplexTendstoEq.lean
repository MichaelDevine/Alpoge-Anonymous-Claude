import Mathlib
import Proofs.Convex.ConvexMvpolyMatrix3
import Proofs.MvPolynomial.MvpolyPolyMatrixEq41
import Proofs.Matrix.MatrixDetLinearMapMem
import Proofs.Convex.ConvexComplexDerivEqZero
import Proofs.Matrix.MatrixDetTraceEq9
import Proofs.Calculus.ComplexDerivContinuousEq
import Proofs.Matrix.MatrixComplexDerivMem

set_option autoImplicit false

namespace aux_sym_9078
open Matrix Complex Filter Topology

variable {g : ℕ}

private lemma card_eq_of_complex_finset_lem_2 {M : ℕ} {τ τ' : aux_sym_3628 g} {t : ℂ} (T : Finset (aux_sym_6119 g M))
    (h : aux_sym_9136 M τ' = t • aux_sym_9136 M τ) : aux_sym_4076 M T τ' = t ^ T.card * aux_sym_4076 M T τ := by
  simp only [aux_sym_4076, h, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]

private lemma norm_card_le_of_finset_lem_2 {M : ℕ} (T : Finset (aux_sym_6119 g M)) (τ : aux_sym_3628 g) :
    ‖aux_sym_4076 M T τ‖ ≤ ‖aux_sym_9136 M τ‖ ^ T.card := by
  rw [aux_sym_4076, norm_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_le_pi_norm (aux_sym_9136 M τ) i

private lemma of_finset_lem_114 {M : ℕ} (hθ : ∀ i, matrixComplexDerivDef_4 fun τ : aux_sym_3628 g => aux_sym_9136 M τ i)
    (T : Finset (aux_sym_6119 g M)) : matrixComplexDerivDef_4 (aux_sym_4076 M T) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [matrixComplexDerivDef_4, aux_sym_4076, differentiableOn_const]
  | insert i T hi ih =>
    simp only [matrixComplexDerivDef_4, aux_sym_4076, Finset.prod_insert hi] at ih ⊢
    exact (hθ i).mul ih

private theorem aux_lem_27754 (h2 : aux_sym_10) (h3 : aux_sym_8971) (h4 : aux_sym_705) (h5 : aux_sym_8648) (aux_sym_10106 : aux_sym_5345) (h_step_21241 : AuxNs6134) : auxDef_10271 := by
  classical
  intro g M 𝒯 hL 𝔩 τ₀ hN
  obtain ⟨-, -, -, c', -, -, -, -, -, -, hB⟩ := id hL
  have h_step_13602 : τ₀ ∈ aux_sym_5808 g := hN.1
  have hws : aux_sym_179 𝔩 τ₀ ⊆ aux_sym_5808 g := fun τ hτ => hτ.1
  obtain ⟨T, hT, h_step_9666⟩ := hB.aux_sym_4076 τ₀ h_step_13602
  have hcard : T.card = 4 ^ g := hB.card T hT
  obtain ⟨K, h_step_26256, hKc, hK⟩ := h5 g M 𝒯 hL 𝔩 τ₀ hN T hT
  obtain ⟨D, Φ, hΦ⟩ := h3 g 𝔩 τ₀ hN
  obtain ⟨Ψ, h_step_19498, h_step_49213⟩ := hΦ.inv
  have h_step_20037 : ∀ x ∈ D, Φ x ∈ aux_sym_179 𝔩 τ₀ := fun x hx => hΦ.aux_sym_4418 ▸ Set.mem_image_of_mem Φ hx
  obtain ⟨hstab, -, -, hnz, -⟩ := h2 g M 𝒯 hL
  have h_step_25205 := (h_step_21241 g M 𝒯 hL (aux_sym_179 𝔩 τ₀) τ₀ _ D Φ hws hΦ).1
  have hθ : ∀ i, matrixComplexDerivDef_4 fun τ : aux_sym_3628 g => aux_sym_9136 M τ i := hB.aux_sym_5811
  have hwc : ContinuousOn (fun x => ‖aux_sym_9136 M (Φ x)‖) D :=
    (continuousOn_pi.2 fun i => (h_step_25205 _ (hθ i)).continuousOn).norm
  have h_step_22472 : ∀ x ∈ D, 0 < ‖aux_sym_9136 M (Φ x)‖ := fun x hx =>
    norm_pos_iff.2 (hnz _ (hws (h_step_20037 x hx)))
  have h_step_34676 : Ψ '' K ⊆ D := by
    rintro _ ⟨τ, hτ, rfl⟩
    have hτ' : τ ∈ Φ '' D := by rw [hΦ.aux_sym_4418]; exact h_step_26256 hτ
    obtain ⟨x, hx, rfl⟩ := hτ'
    rw [h_step_49213 x hx]
    exact hx
  have h_step_40701 : IsCompact (Ψ '' K) := hKc.image_of_continuousOn (h_step_19498.mono (h_step_26256.trans hws))
  obtain ⟨C₆, h_step_37439⟩ := aux_sym_10106 _ D (Ψ '' K) _ hΦ.op h_step_40701 h_step_34676 hwc h_step_22472
  refine ⟨C₆ * (4 ^ g + 1) ^ aux_sym_5355 𝔩 τ₀, fun k => ?_⟩
  obtain ⟨E₀, h_step_40663, h_step_8164, h_step_35869⟩ := h_step_37439 (4 ^ g * (k + 1) + k)
  refine ⟨E₀.image Φ, ?_, ?_, ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨x, hx, rfl⟩
    exact h_step_20037 x (h_step_40663 hx)
  · refine Finset.card_image_le.trans (h_step_8164.trans (le_of_eq ?_))
    rw [show 4 ^ g * (k + 1) + k + 1 = (4 ^ g + 1) * (k + 1) by ring, mul_pow, mul_assoc]
  intro u hu hE
  have hf1 := h_step_25205 _ ((of_finset_lem_114 hθ T).pow (k + 1))
  have hf2 := h_step_25205 _ hu.aux_sym_5811
  have aux_sym_6647 : ∀ x ∈ E₀, aux_sym_4076 M T (Φ x) ^ (k + 1) * u (Φ x) = 0 := fun x hx => by
    rw [hE (Φ x) (Finset.mem_image_of_mem Φ hx), mul_zero]
  have aux_sym_4168 : ∀ s : ℝ, 0 ≤ s → (∀ τ ∈ aux_sym_179 𝔩 τ₀,
      ‖aux_sym_4076 M T τ ^ (k + 1) * u τ‖ ≤ s * ‖aux_sym_9136 M τ‖ ^ (4 ^ g * (k + 1) + k)) →
      ∀ τ ∈ aux_sym_179 𝔩 τ₀, ‖aux_sym_4076 M T τ ^ (k + 1) * u τ‖ ≤ s / 2 * ‖aux_sym_9136 M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro s hs hPs τ hτ
    rcases hK k u s hu hs hPs τ hτ with ⟨γ, hγ, τ', hτ', rfl⟩ | h
    · have h_step_45830 : τ' ∈ Φ '' D := by rw [hΦ.aux_sym_4418]; exact h_step_26256 hτ'
      obtain ⟨x, hx, rfl⟩ := h_step_45830
      have hxs : Φ x ∈ aux_sym_5808 g := hws (h_step_20037 x hx)
      have key : ‖aux_sym_4076 M T (Φ x) ^ (k + 1) * u (Φ x)‖ ≤
          s / 2 * ‖aux_sym_9136 M (Φ x)‖ ^ (4 ^ g * (k + 1) + k) :=
        h_step_35869 (fun y => aux_sym_4076 M T (Φ y) ^ (k + 1) * u (Φ y)) s (hf1.mul hf2) aux_sym_6647
          (fun y hy => hPs (Φ y) (h_step_20037 y hy)) x ⟨Φ x, hτ', h_step_49213 x hx⟩
      obtain ⟨t, -, ht⟩ := (hstab γ).1  hγ (Φ x) hxs
      have e1 : aux_sym_4076 M T (aux_sym_47 γ.1 (Φ x)) ^ (k + 1) * u (aux_sym_47 γ.1 (Φ x)) =
          t ^ (4 ^ g * (k + 1) + k) *   (aux_sym_4076 M T (Φ x) ^ (k + 1) * u (Φ x)) := by
        rw [card_eq_of_complex_finset_lem_2 T ht,               hu.inv _ hxs _ (hws hτ) t ht, hcard]
        generalize 4 ^ g = N
        ring
      rw [e1, ht, norm_mul, norm_smul,  norm_pow, mul_pow]
      calc ‖t‖ ^ (4 ^ g * (k + 1) + k)  * ‖aux_sym_4076 M T (Φ x) ^ (k + 1) * u (Φ x)‖
          ≤ ‖t‖ ^ (4 ^ g * (k + 1) +    k) * (s / 2 * ‖aux_sym_9136 M (Φ x)‖ ^ (4 ^ g * (k + 1) + k)) :=
            mul_le_mul_of_nonneg_left   key (by positivity)
        _ = _ := by ring
    · exact h
  obtain ⟨aux_sym_9538, h_step_44638⟩ := hu.bdd
  have hP0 : ∀ τ ∈ aux_sym_179 𝔩 τ₀,
      ‖aux_sym_4076 M T τ ^ (k + 1) * u τ‖ ≤ max aux_sym_9538 0 * ‖aux_sym_9136 M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro τ hτ
    have h1 : ‖aux_sym_4076 M T τ‖ ≤ ‖aux_sym_9136 M τ‖ ^ (4 ^ g) := hcard ▸ norm_card_le_of_finset_lem_2 T τ
    rw [norm_mul, norm_pow]
    calc ‖aux_sym_4076 M T τ‖ ^ (k + 1) * ‖u τ‖
        ≤ (‖aux_sym_9136 M τ‖ ^ (4 ^ g)) ^ (k + 1) * (max aux_sym_9538 0 * ‖aux_sym_9136 M τ‖ ^ k) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _)
            ((h_step_44638 τ (hws hτ)).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = max aux_sym_9538 0 * ‖aux_sym_9136 M τ‖ ^ (4 ^ g * (k + 1) + k) := by
          rw [← pow_mul, pow_add]
          ring
  have h_step_48230 : ∀ j : ℕ, ∀ τ ∈ aux_sym_179 𝔩 τ₀,
      ‖aux_sym_4076 M T τ ^ (k + 1) * u τ‖ ≤ max aux_sym_9538 0 / 2 ^ j * ‖aux_sym_9136 M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro j
    induction j with
    | zero => simpa using hP0
    | succ j ih =>
      have := aux_sym_4168 _ (by positivity) ih
      simpa [pow_succ, div_div] using this
  have hF0 : ∀ τ ∈ aux_sym_179 𝔩 τ₀, aux_sym_4076 M T τ ^ (k + 1) * u τ = 0 := by
    intro τ hτ
    have hlim : Tendsto (fun j : ℕ => max aux_sym_9538 0 / 2 ^ j * ‖aux_sym_9136 M τ‖ ^ (4 ^ g * (k + 1) + k))
        atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := max aux_sym_9538 0)).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))).mul_const
        (‖aux_sym_9136 M τ‖ ^ (4 ^ g * (k + 1) + k))
      rwa [zero_mul] at this
    exact norm_le_zero_iff.1 (ge_of_tendsto' hlim fun j => h_step_48230 j τ hτ)
  intro τ hτ
  have hτ' : τ ∈ Φ '' D := by rw [hΦ.aux_sym_4418]; exact hτ
  obtain ⟨x, hx, rfl⟩ := hτ'
  rcases (h4 _ D _ hΦ.op hΦ.conv hf1).2 _ hf2 (fun y hy => hF0 _ (h_step_20037 y hy)) with h | h
  · exact absurd (h 0 hΦ.zero) (by rw [hΦ.val]; exact pow_ne_zero _ h_step_9666)
  · exact h x hx

theorem aux_lem_31317 : auxDef_10271 :=
  aux_lem_27754 aux_lem_5356 aux_lem_3222 aux_sym_7925 aux_lem_31797 aux_lem_9121 aux_lem_19792

end aux_sym_9078

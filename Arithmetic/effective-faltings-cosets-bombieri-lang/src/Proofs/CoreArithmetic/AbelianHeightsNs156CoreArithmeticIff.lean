module
public import Proofs.AbelianHeights.AbelianHeightsNs156CoreArithmeticNs3112

@[expose] public section

namespace Corollaries.AbelianHeightsNs156

open AbcStatement Arithmetic2.V.EffectiveForm MatrixLinearNs1572

private theorem core_arithmetic_iff_lem_184 {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) {O U : ℂ}
    (hO : O ∈ absDef_524 a b c) (hU : U ∈ absDef_524 a b c) (h_eq_hyp_5208 : O ≠ U) (z : ℂ) :
    z ∈ absDef_524 a b c ↔ ((z - O) / (U - O)).im = 0 := by
  have hd : U - O ≠ 0 := sub_ne_zero.2 h_eq_hyp_5208.symm
  simp only [absDef_524, Set.mem_ofPred_eq] at hO hU ⊢
  rw [Complex.div_im, ← sub_div, div_eq_zero_iff, or_iff_left (Complex.normSq_pos.2 hd).ne']
  simp only [Complex.sub_re, Complex.sub_im]
  constructor
  · intro hz
    rcases hab with ha | hb
    · refine mul_left_cancel₀ ha ?_
      linear_combination (z.im - O.im) * (hU - hO) - (U.im - O.im) * (hz - hO)
    · refine mul_left_cancel₀ hb ?_
      linear_combination (U.re - O.re) * (hz - hO) - (z.re - O.re) * (hU - hO)
  · intro h
    have core_arithmetic_eq_of_has_deriv_lem_2 : U.re - O.re ≠ 0 ∨ U.im - O.im ≠ 0 := by
      by_contra! h'
      exact hd (Complex.ext (by simpa using h'.1) (by simpa using h'.2))
    rcases core_arithmetic_eq_of_has_deriv_lem_2 with core_arithmetic_eq_of_has_deriv_lem_2 | core_arithmetic_eq_of_has_deriv_lem
    · refine mul_left_cancel₀ core_arithmetic_eq_of_has_deriv_lem_2 ?_
      linear_combination (z.re - O.re) * (hU - hO) + b * h + (U.re - O.re) * hO
    · refine mul_left_cancel₀ core_arithmetic_eq_of_has_deriv_lem ?_
      linear_combination (z.im - O.im) * (hU - hO) - a * h + (U.im - O.im) * hO

private theorem core_arithmetic_eq_lem_1320 (O U z w : ℂ) :
    dist ((z - O) / (U - O)) ((w - O) / (U - O)) = dist z w / dist U O := by
  rw [Complex.dist_eq, Complex.dist_eq, Complex.dist_eq, div_sub_div_same,
    sub_sub_sub_cancel_right, norm_div]

private theorem core_arithmetic_prop_lem_1396 {S : Set ℂ} (hS : IsNormExistsPred32 S)
    {O U : ℂ} (hO : O ∈ S) (hU : U ∈ S) :
    IsNormExistsPred32 ((fun z ↦ (z - O) / (U - O)) '' S) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  obtain ⟨q, hq⟩ := hS z hz w hw
  obtain ⟨r, hr⟩ := hS U hU O hO
  exact ⟨q / r, by rw [div_sub_div_same, sub_sub_sub_cancel_right, norm_div, hq, hr, Rat.cast_div]⟩

private theorem core_arithmetic_prop_lem_976 {g g' : ℕ} {O U z w : ℂ} (hzw : AbelianHeightsFieldNs g z w)
    (h_eq_hyp_5208 : AbelianHeightsFieldNs g' O U) :
    AbelianHeightsFieldNs (g * g') ((z - O) / (U - O)) ((w - O) / (U - O)) := by
  obtain ⟨s, hs, hs'⟩ := hzw
  obtain ⟨r, hr, hr'⟩ := h_eq_hyp_5208
  exact ⟨s / r, hs.core_arithmetic_eq_lem_300 hr, by rw [core_arithmetic_eq_lem_1320, hs', dist_comm, hr', Rat.cast_div]⟩

private theorem core_arithmetic_prop_lem_1520 {b g' : ℕ} {O U z w : ℂ} (h_eq_hyp_5208 : O ≠ U)
    (h : AbelianHeightsFieldNs b ((z - O) / (U - O)) ((w - O) / (U - O))) (hr : AbelianHeightsFieldNs g' O U) :
    AbelianHeightsFieldNs (g' * b) z w := by
  obtain ⟨s, hs, hs'⟩ := h
  obtain ⟨r, hr, hr'⟩ := hr
  have hr0 : (r : ℝ) ≠ 0 := hr' ▸ dist_ne_zero.2 h_eq_hyp_5208
  rw [core_arithmetic_eq_lem_1320, dist_comm U O, hr'] at hs'
  refine ⟨r * s, hr.mul hs, ?_⟩
  rw [Rat.cast_mul, ← hs', mul_div_cancel₀ _ hr0]

theorem core_arithmetic_eq_lem_21748 : IsAbelianHeightsEqPred184 := by
  intro G G' hGG' h_step_hyp_20848 g S hS a b c hab u w hu hw h_step_hyp_60128 hwu
  rintro z ⟨h_step_hyp_3496, h_mem_hyp_3538⟩ i
  obtain ⟨hinj, h_step_hyp_39884, hud⟩ := hu
  have h_eq_hyp_5208 : u 0 ≠ u 1 := fun h ↦ absurd (hinj h) (by decide)
  have hd : u 1 - u 0 ≠ 0 := sub_ne_zero.2 h_eq_hyp_5208.symm
  set φ : ℂ → ℂ := fun z ↦ (z - u 0) / (u 1 - u 0) with hφ
  have h_inj_hyp_330 : Function.Injective φ := fun z w h ↦ by
    simpa [hφ, div_left_inj' hd] using h
  have hL := core_arithmetic_iff_lem_184 hab (h_step_hyp_39884 0).2 (h_step_hyp_39884 1).2 h_eq_hyp_5208
  have hr : AbelianHeightsFieldNs g (u 0) (u 1) := hud 0 1
  have h0 : φ (u 0) = 0 := by simp [hφ]
  have h1 : φ (u 1) = 1 := div_self hd
  have h_eq_hyp_1886 (j : Fin 5) (k : Fin 2) : AbelianHeightsFieldNs (g * g) (φ (w j)) (φ (u k)) :=
    core_arithmetic_prop_lem_976 (hwu _ ⟨j, rfl⟩ k) hr
  have key := h_step_hyp_20848 (g * g) (φ '' S)
    (core_arithmetic_prop_lem_1396 hS (h_step_hyp_39884 0).1 (h_step_hyp_39884 1).1) ⟨u 0, (h_step_hyp_39884 0).1, h0⟩
    ⟨u 1, (h_step_hyp_39884 1).1, h1⟩ (φ ∘ w) (h_inj_hyp_330.comp hw)
    (fun j ↦ ⟨⟨w j, (h_step_hyp_60128 j).1, rfl⟩, fun h ↦ (h_step_hyp_60128 j).2 ((hL _).2 h), h0 ▸ h_eq_hyp_1886 j 0, h1 ▸ h_eq_hyp_1886 j 1⟩)
    (φ z) ⟨z, h_step_hyp_3496, rfl⟩ ((hL z).1 h_mem_hyp_3538)
  have hb : g * G (g * g) ≤ G' g := by
    have h := hGG'.1
    refine hGG'.le (i := 3) ?_ (by norm_num)
    exact h.tensor_liouville_le_lem_8 (h.core_arithmetic_le_lem_262 2 g)
      (h.abelian_heights_le_lem_2 (h.up (h.tensor_liouville_le_lem_8 (h.core_arithmetic_le_lem_262 0 g) (h.core_arithmetic_le_lem_262 0 g)) (by norm_num)))
  fin_cases i
  · exact (core_arithmetic_prop_lem_1520 h_eq_hyp_5208 (h0 ▸ key.1 : AbelianHeightsFieldNs _ (φ z) (φ (u 0))) hr).mono hb
  · exact (core_arithmetic_prop_lem_1520 h_eq_hyp_5208 (h1 ▸ key.2 : AbelianHeightsFieldNs _ (φ z) (φ (u 1))) hr).mono hb

end Corollaries.AbelianHeightsNs156

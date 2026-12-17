module
public import Proofs.NumberField.NumberFieldPolyRingHom11

@[expose] public section

namespace AuxNs3019.AuxNs1893

open aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3904

private theorem iff_of_complex_lem_14 {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) {O U : ℂ}
    (hO : O ∈ aux_sym_9995 a b c) (hU : U ∈ aux_sym_9995 a b c) (h_step_30176 : O ≠ U) (z : ℂ) :
    z ∈ aux_sym_9995 a b c ↔ ((z - O) / (U - O)).im = 0 := by
  have hd : U - O ≠ 0 := sub_ne_zero.2 h_step_30176.symm
  simp only [aux_sym_9995, Set.mem_ofPred_eq] at hO hU ⊢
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
    have aux_sym_8919 : U.re - O.re ≠ 0 ∨ U.im - O.im ≠ 0 := by
      by_contra! h'
      exact hd (Complex.ext (by simpa using h'.1) (by simpa using h'.2))
    rcases aux_sym_8919 with aux_sym_8919 | aux_sym_6739
    · refine mul_left_cancel₀ aux_sym_8919 ?_
      linear_combination (z.re - O.re) * (hU - hO) + b * h + (U.re - O.re) * hO
    · refine mul_left_cancel₀ aux_sym_6739 ?_
      linear_combination (z.im - O.im) * (hU - hO) - a * h + (U.im - O.im) * hO

private theorem dist_eq_of_complex_lem_2 (O U z w : ℂ) :
    dist ((z - O) / (U - O)) ((w - O) / (U - O)) = dist z w / dist U O := by
  rw [Complex.dist_eq, Complex.dist_eq, Complex.dist_eq, div_sub_div_same,
    sub_sub_sub_cancel_right, norm_div]

private theorem of_complex_lem_316 {S : Set ℂ} (hS : complexNormDef_10 S)
    {O U : ℂ} (hO : O ∈ S) (hU : U ∈ S) :
    complexNormDef_10 ((fun z ↦ (z - O) / (U - O)) '' S) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  obtain ⟨q, hq⟩ := hS z hz w hw
  obtain ⟨r, hr⟩ := hS U hU O hO
  exact ⟨q / r, by rw [div_sub_div_same, sub_sub_sub_cancel_right, norm_div, hq, hr, Rat.cast_div]⟩

private theorem of_complex_lem_217 {g g' : ℕ} {O U z w : ℂ} (hzw : AuxNs654 g z w)
    (h_step_30176 : AuxNs654 g' O U) :
    AuxNs654 (g * g') ((z - O) / (U - O)) ((w - O) / (U - O)) := by
  obtain ⟨s, hs, hs'⟩ := hzw
  obtain ⟨r, hr, hr'⟩ := h_step_30176
  exact ⟨s / r, hs.aux_decl_448 hr, by rw [dist_eq_of_complex_lem_2, hs', dist_comm, hr', Rat.cast_div]⟩

private theorem of_complex_lem_345 {b g' : ℕ} {O U z w : ℂ} (h_step_30176 : O ≠ U)
    (h : AuxNs654 b ((z - O) / (U - O)) ((w - O) / (U - O))) (hr : AuxNs654 g' O U) :
    AuxNs654 (g' * b) z w := by
  obtain ⟨s, hs, hs'⟩ := h
  obtain ⟨r, hr, hr'⟩ := hr
  have hr0 : (r : ℝ) ≠ 0 := hr' ▸ dist_ne_zero.2 h_step_30176
  rw [dist_eq_of_complex_lem_2, dist_comm U O, hr'] at hs'
  refine ⟨r * s, hr.mul hs, ?_⟩
  rw [Rat.cast_mul, ← hs', mul_div_cancel₀ _ hr0]

theorem aux_lem_28092 : auxDef_2415 := by
  intro G G' hGG' h_step_18444 g S hS a b c hab u w hu hw h_step_53232 hwu
  rintro z ⟨h_step_3067, h_step_45742⟩ i
  obtain ⟨hinj, h_step_35209, hud⟩ := hu
  have h_step_30176 : u 0 ≠ u 1 := fun h ↦ absurd (hinj h) (by decide)
  have hd : u 1 - u 0 ≠ 0 := sub_ne_zero.2 h_step_30176.symm
  set φ : ℂ → ℂ := fun z ↦ (z - u 0) / (u 1 - u 0) with hφ
  have h_step_53293 : Function.Injective φ := fun z w h ↦ by
    simpa [hφ, div_left_inj' hd] using h
  have hL := iff_of_complex_lem_14 hab (h_step_35209 0).2 (h_step_35209 1).2 h_step_30176
  have hr : AuxNs654 g (u 0) (u 1) := hud 0 1
  have h0 : φ (u 0) = 0 := by simp [hφ]
  have h1 : φ (u 1) = 1 := div_self hd
  have h_step_10780 (j : Fin 5) (k : Fin 2) : AuxNs654 (g * g) (φ (w j)) (φ (u k)) :=
    of_complex_lem_217 (hwu _ ⟨j, rfl⟩ k) hr
  have key := h_step_18444 (g * g) (φ '' S)
    (of_complex_lem_316 hS (h_step_35209 0).1 (h_step_35209 1).1) ⟨u 0, (h_step_35209 0).1, h0⟩
    ⟨u 1, (h_step_35209 1).1, h1⟩ (φ ∘ w) (h_step_53293.comp hw)
    (fun j ↦ ⟨⟨w j, (h_step_53232 j).1, rfl⟩, fun h ↦ (h_step_53232 j).2 ((hL _).2 h), h0 ▸ h_step_10780 j 0, h1 ▸ h_step_10780 j 1⟩)
    (φ z) ⟨z, h_step_3067, rfl⟩ ((hL z).1 h_step_45742)
  have hb : g * G (g * g) ≤ G' g := by
    have h := hGG'.1
    refine hGG'.le (i := 3) ?_ (by norm_num)
    exact h.aux_sym_351 (h.aux_sym_582 2 g)
      (h.aux_le_lem_6 (h.up (h.aux_sym_351 (h.aux_sym_582 0 g) (h.aux_sym_582 0 g)) (by norm_num)))
  fin_cases i
  · exact (of_complex_lem_345 h_step_30176 (h0 ▸ key.1 : AuxNs654 _ (φ z) (φ (u 0))) hr).mono hb
  · exact (of_complex_lem_345 h_step_30176 (h1 ▸ key.2 : AuxNs654 _ (φ z) (φ (u 1))) hr).mono hb

end AuxNs3019.AuxNs1893

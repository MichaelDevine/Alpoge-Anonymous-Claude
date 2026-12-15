import Mathlib

open Metric Set
open scoped ComplexOrder

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ComplexAnalyticNs162.MatrixLinearNs1652

private lemma norm_eq_lem_42 (a b : ℂ) (c : ℝ) :
    ‖a - (c : ℂ) * b‖ ^ 2 = ‖a‖ ^ 2 - 2 * c * (star a * b).re + c ^ 2 * ‖b‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

theorem norm_exists_of_finrank_lem {k : ℕ} {G : ℂ → Fin k → Fin k → ℂ} {r R : ℝ} (hr : r < 1) (hR : 1 < R)
    (hG : ContinuousOn G {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R})
    (hpos : ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (G z)).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∃ R' : ℝ, 1 < R' ∧ R' ≤ R ∧ ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ < R' → ∀ ξ : Fin k → ℂ,
        ∑ i, ‖ξ i - ∑ j, (c : ℂ) * G z i j * ξ j‖ ^ 2 ≤ q ^ 2 * ∑ i, ‖ξ i‖ ^ 2 := by
  classical
  set A : Set ℂ := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} with hA
  have h_step_hyp_48210 : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hsA : sphere (0 : ℂ) 1 ⊆ A := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨by linarith, by linarith⟩
  set B : Set (Fin k → ℂ) := {ξ | ∑ i, ‖ξ i‖ ^ 2 = 1} with hB
  have hBc : IsCompact B := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_eq (by fun_prop) continuous_const
    · refine (isBounded_closedBall (x := (0 : Fin k → ℂ)) (r := 1)).subset ?_
      intro ξ hξ
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have h1 : ‖ξ i‖ ^ 2 ≤ 1 := by
        have h_step_hyp_30254 : ∑ j, ‖ξ j‖ ^ 2 = 1 := hξ
        rw [← h_step_hyp_30254]
        exact Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => by positivity)
          (Finset.mem_univ i)
      nlinarith [norm_nonneg (ξ i)]
  set K := sphere (0 : ℂ) 1 ×ˢ B with hK
  have hKc : IsCompact K := (isCompact_sphere 0 1).prod hBc
  set S := A ×ˢ (univ : Set (Fin k → ℂ)) with hS
  have hSo : IsOpen S := h_step_hyp_48210.prod isOpen_univ
  have h_step_hyp_52528 : K ⊆ S := prod_mono hsA (subset_univ _)
  have h_step_hyp_45194 : ∀ i j, ContinuousOn (fun p : ℂ × (Fin k → ℂ) => G p.1 i j) S := fun i j =>
    ((continuous_apply j).comp (continuous_apply i)).comp_continuousOn
      (hG.comp continuousOn_fst (fun p hp => hp.1))
  have core_arithmetic_eq_lem_15176 : ∀ j, ContinuousOn (fun p : ℂ × (Fin k → ℂ) => p.2 j) S := fun j =>
    ((continuous_apply j).comp continuous_snd).continuousOn
  let ψ : ℂ × (Fin k → ℂ) → ℝ := fun p => (∑ i, star (p.2 i) * ∑ j, G p.1 i j * p.2 j).re
  let μ : ℂ × (Fin k → ℂ) → ℝ := fun p => ∑ i, ‖∑ j, G p.1 i j * p.2 j‖ ^ 2
  have hψ : ContinuousOn ψ S :=
    Complex.continuous_re.comp_continuousOn (continuousOn_finsetSum _ fun i _ =>
      (continuous_star.comp_continuousOn (core_arithmetic_eq_lem_15176 i)).mul
        (continuousOn_finsetSum _ fun j _ => (h_step_hyp_45194 i j).mul (core_arithmetic_eq_lem_15176 j)))
  have hμ : ContinuousOn μ S :=
    continuousOn_finsetSum _ fun i _ =>
      ((continuousOn_finsetSum _ fun j _ => (h_step_hyp_45194 i j).mul (core_arithmetic_eq_lem_15176 j)).norm).pow 2
  have h_lt_hyp_916 : ∀ p ∈ K, 0 < ψ p := by
    intro p hp
    have coeff_ne_zero_of_val_lem : p.2 ≠ 0 := by
      intro h0
      have h1 : ∑ i, ‖p.2 i‖ ^ 2 = 1 := hp.2
      simp [h0] at h1
    have h := (hpos p.1 hp.1).dotProduct_mulVec_pos coeff_ne_zero_of_val_lem
    have h' := (Complex.pos_iff.mp h).1
    simpa [ψ, dotProduct, Matrix.mulVec] using h'
  obtain ⟨δ, hδ, h_log_abs_hyp_18⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K, δ ≤ ψ p := by
    rcases K.eq_empty_or_nonempty with witt_subspace_eq_lem_1574 | h_ideal_norm_ideal_ne_zero_hyp_6
    · exact ⟨1, one_pos, by simp [witt_subspace_eq_lem_1574]⟩
    · obtain ⟨p0, hp0, artin_galois_exists_of_submodule_matrix_lem⟩ := hKc.exists_isMinOn h_ideal_norm_ideal_ne_zero_hyp_6 (hψ.mono h_step_hyp_52528)
      exact ⟨ψ p0, h_lt_hyp_916 p0 hp0, fun p hp => artin_galois_exists_of_submodule_matrix_lem hp⟩
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hμ.mono h_step_hyp_52528)
  set M' := max M 1 with hM'
  have h_lt_hyp_1838 : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set c := δ / M' with hc
  have hc0 : 0 < c := div_pos hδ h_lt_hyp_1838
  have hcM : c * M' = δ := div_mul_cancel₀ δ h_lt_hyp_1838.ne'
  set s := 1 - c * δ with hs
  have hs1 : s < 1 := by have := mul_pos hc0 hδ; linarith
  set t := (max s 0 + 1) / 2 with ht
  have core_arithmetic_eq_lem_1284 : t < 1 := by
    have : max s 0 < 1 := max_lt hs1 one_pos
    linarith
  have hst : s < t := by
    have : s ≤ max s 0 := le_max_left _ _
    linarith
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by
    have : 0 ≤ max s 0 := le_max_right _ _
    linarith
  let φ : ℂ × (Fin k → ℂ) → ℝ := fun p => ∑ i, ‖p.2 i - ∑ j, (c : ℂ) * G p.1 i j * p.2 j‖ ^ 2
  have hφ : ContinuousOn φ S :=
    continuousOn_finsetSum _ fun i _ =>
      (((core_arithmetic_eq_lem_15176 i).sub (continuousOn_finsetSum _ fun j _ =>
        (continuousOn_const.mul (h_step_hyp_45194 i j)).mul (core_arithmetic_eq_lem_15176 j))).norm).pow 2
  have h_step_hyp_4032 : ∀ p : ℂ × (Fin k → ℂ), φ p = ∑ i, ‖p.2 i‖ ^ 2 - 2 * c * ψ p + c ^ 2 * μ p := by
    intro p
    have h1 : ∀ i, ∑ j, (c : ℂ) * G p.1 i j * p.2 j = (c : ℂ) * ∑ j, G p.1 i j * p.2 j := by
      intro i
      rw [Finset.mul_sum]
      simp [mul_assoc]
    simp only [φ, ψ, μ]
    simp_rw [h1, norm_eq_lem_42]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Complex.re_sum]
  have h_step_hyp_18098 : ∀ p ∈ K, φ p ≤ s := by
    intro p hp
    have h1 : ∑ i, ‖p.2 i‖ ^ 2 = 1 := hp.2
    have h2 := h_log_abs_hyp_18 p hp
    have h3 : μ p ≤ M' := by
      have := hM p hp
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_max_left _ _))
    rw [h_step_hyp_4032, h1, hs]
    have h4 : c * δ ≤ c * ψ p := mul_le_mul_of_nonneg_left h2 hc0.le
    have h5 : c ^ 2 * μ p ≤ c ^ 2 * M' := mul_le_mul_of_nonneg_left h3 (by positivity)
    have core_arithmetic_eq_lem_23628 : c ^ 2 * M' = c * δ := by rw [sq, mul_assoc, hcM]
    linarith
  set U := S ∩ φ ⁻¹' Iio t with hU
  have hUo : IsOpen U := hφ.isOpen_inter_preimage hSo isOpen_Iio
  have hKU : K ⊆ U := fun p hp => ⟨h_step_hyp_52528 hp, lt_of_le_of_lt (h_step_hyp_18098 p hp) hst⟩
  obtain ⟨ε, hε, hεU⟩ := hKc.exists_thickening_subset_open hUo hKU
  refine ⟨c, hc0, min R (1 + ε), lt_min hR (by linarith), min_le_left _ _, Real.sqrt t, Real.sqrt_nonneg t, ?_, ?_⟩
  · rw [Real.sqrt_lt' one_pos]
    simpa using core_arithmetic_eq_lem_1284
  intro z matrix_linear_eq_lem_13028 h_mem_hyp_2100 ξ
  rw [Real.sq_sqrt matrix_linear_exists_lem_1318]
  have hzpos : 0 < ‖z‖ := by linarith
  have unit : ∀ η ∈ B, φ (z, η) < t := by
    intro η hη
    have h_step_hyp_21172 : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hzpos.ne'
    have hmem : (z, η) ∈ thickening ε K := by
      rw [mem_thickening_iff]
      refine ⟨(z / (‖z‖ : ℂ), η), ⟨?_, hη⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          div_self hzpos.ne']
      · rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        have he : z - z / (‖z‖ : ℂ) = (((‖z‖ - 1) / ‖z‖ : ℝ) : ℂ) * z := by
          push_cast
          field_simp
        rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (by linarith) hzpos.le), div_mul_cancel₀ _ hzpos.ne']
        have := min_le_right R (1 + ε)
        linarith
    exact (hεU hmem).2
  by_cases hξ : ξ = 0
  · subst hξ
    simp
  set n := ∑ i, ‖ξ i‖ ^ 2 with hn
  have hnpos : 0 < n := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hξ
    have hi' : 0 < ‖ξ i‖ ^ 2 := by
      have : 0 < ‖ξ i‖ := norm_pos_iff.mpr hi
      positivity
    exact lt_of_lt_of_le hi' (Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i))
  set a := Real.sqrt n with ha
  have h_card_lt_hyp_24 : 0 < a := Real.sqrt_pos.mpr hnpos
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast h_card_lt_hyp_24.ne'
  set η : Fin k → ℂ := fun i => (a : ℂ)⁻¹ * ξ i with h_step_hyp_62146
  have hη : η ∈ B := by
    show ∑ i, ‖(a : ℂ)⁻¹ * ξ i‖ ^ 2 = 1
    simp_rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_card_lt_hyp_24, mul_pow]
    rw [← Finset.mul_sum, ← hn, inv_pow, ha, Real.sq_sqrt hnpos.le, inv_mul_cancel₀ hnpos.ne']
  have nat_deg_eq_of_mvpoly_poly_lem_12 : φ (z, ξ) = n * φ (z, η) := by
    simp only [φ, η]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : ξ i - ∑ j, (c : ℂ) * G z i j * ξ j =
        (a : ℂ) * ((a : ℂ)⁻¹ * ξ i - ∑ j, (c : ℂ) * G z i j * ((a : ℂ)⁻¹ * ξ j)) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · field_simp
      · refine Finset.sum_congr rfl fun j _ => ?_
        field_simp
    rw [he, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ha,
      Real.sq_sqrt hnpos.le]
  have h := unit η hη
  show φ (z, ξ) ≤ t * n
  rw [nat_deg_eq_of_mvpoly_poly_lem_12]
  nlinarith

end Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ComplexAnalyticNs162.MatrixLinearNs1652

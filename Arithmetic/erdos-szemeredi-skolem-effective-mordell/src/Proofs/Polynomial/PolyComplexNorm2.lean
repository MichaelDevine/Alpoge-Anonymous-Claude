import Proofs.Polynomial.PolyComplexNormMem
import Proofs.NumberField.NumberFieldPolyFinrank10
import Proofs.Computability.ExpComputable
import Proofs.General.AuxLemmas1000

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 Polynomial

theorem aux_lem_31682 {A : ℕ → ℕ → ℕ → ℕ → ℕ} {h_step_49879 : ℕ → ℕ → ℕ}
    {B : ℕ → ℕ → ℕ} (hA : auxDef_4331 A) (hC : auxDef_13448 h_step_49879)
    (h_step_30793 : polyComplexSumDef_7) (h_step_39504 : numberFieldPolyFinrankDef_43 B) :
    SignThresholdWithInternal fun k H => auxDef_12974 A h_step_49879 k (B k H) := by
  intro k H a u hu r hr s β Q aux_sym_4336 hs m hm
  obtain ⟨K, h_step_43354, iN, σ, τ, h_step_2288, hστ, h_step_22216⟩ := h_step_39504 k H a u hu
  obtain ⟨s', α, P, D, hD0, -, h_step_54163, h_step_55255, h_step_13940⟩ := h_step_22216 r hr
  obtain ⟨h_step_40890, hnr, hconj⟩ := h_step_30793 k H a u hu r hr s' _ _ h_step_13940
  rw [eq_of_poly_complex_lem_14 aux_sym_4336 h_step_13940]
  have h_step_22761 : σ D ≠ 0 := (map_ne_zero σ).mpr hD0
  have hs' : 0 < s' := by
    obtain ⟨j, -⟩ := eq_of_poly_complex_lem_2 aux_lem_21004 aux_sym_4336 h_step_13940 ⟨0, hs⟩
    exact Fin.pos j
  have h_step_22320 : ∀ i, (C (σ D)⁻¹ * (P i).map σ).natDegree = (P i).natDegree := fun i => by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero h_step_22761), Polynomial.natDegree_map]
  have h_step_46996 : ∑ i, ((P i).natDegree + 1) ≤ k := by simpa only [h_step_22320] using h_step_40890
  have aux_sym_8921 : ∀ i, (P i).natDegree ≤ k := fun i => by
    have := Finset.single_le_sum (f := fun i => (P i).natDegree + 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  have hnk : s' ≤ k := by
    have h1 : ∑ _i : Fin s', (1 : ℕ) ≤ ∑ i, ((P i).natDegree + 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left 1 _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have hP0 : ∀ i, P i ≠ 0 := fun i h => h_step_13940.2.2.1 i (by simp [h])
  have hα : auxDef_11405 α := by
    refine ⟨fun i h => h_step_13940.2.1 i (by simp [h]), fun i j hij p hp h1 => hnr.2 i j hij p hp ?_⟩
    have := congrArg σ h1
    rw [map_pow, map_div₀, map_one] at this
    exact this
  have h_step_10350 : ∀ i, ringHomComplexNormDef_2 ((B k H : ℝ) + 1) (α i) := fun i =>
    ⟨(h_step_54163 i).1, fun φ => ((h_step_54163 i).2 φ).trans (by linarith)⟩
  have h_step_28961 : ∀ i j, ringHomComplexNormDef_2 ((B k H : ℝ) + 1) ((P i).coeff j) := fun i j =>
    ⟨(h_step_55255 i j).1, fun φ => ((h_step_55255 i j).2 φ).trans (by linarith)⟩
  have h_step_31068 : ∀ i, ‖σ (α i)‖ ≤ aux_sym_10675 fun i => σ (α i) := fun i => by
    unfold aux_sym_10675
    have := Finset.le_sup (f := fun i => ‖σ (α i)‖₊) (Finset.mem_univ i)
    exact_mod_cast this
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hs'⟩, Finset.mem_univ _⟩
    fun i => ‖σ (α i)‖₊
  have hR : ∃ i, ‖σ (α i)‖ = aux_sym_10675 fun i => σ (α i) :=
    ⟨i₀, by unfold aux_sym_10675; rw [hi₀]; rfl⟩
  set T := ∑ i ∈ Finset.univ.filter (fun i => ‖σ (α i)‖ = aux_sym_10675 fun i => σ (α i)),
    σ ((P i).eval (m : K)) * σ (α i) ^ m with hT
  set T' := ∑ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = aux_sym_10675 fun i => σ (α i)),
    σ ((P i).eval (m : K)) * σ (α i) ^ m with hT'
  have hlt : ‖T'‖ < ‖T‖ :=
    norm_finset_eq_of_number_field_lem hA hC σ τ hστ α P hnk h_step_2288 hα hP0 aux_sym_8921 h_step_10350 h_step_28961 hR h_step_31068 m hm
  have aux_sym_4200 : (u (skolemPeriod_2 k * m + r) : ℂ) =
      (σ D)⁻¹ * ∑ i, σ ((P i).eval (m : K)) * σ (α i) ^ m := by
    rw [h_step_13940.2.2.2 m, expPolySum_2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
      Polynomial.eval₂_at_natCast]
    ring
  have hsplit : ∑ i, σ ((P i).eval (m : K)) * σ (α i) ^ m = T + T' :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hS : ∑ i ∈ dominantIndices_2 (fun i => σ (α i)),
      (C (σ D)⁻¹ * (P i).map σ).eval ((m : ℝ) : ℂ) * σ (α i) ^ m = (σ D)⁻¹ * T := by
    rw [hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.ofReal_natCast, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_map, Polynomial.eval₂_at_natCast]
    ring
  have h_step_38824 : (∑ i ∈ dominantIndices_2 (fun i => σ (α i)),
      (C (σ D)⁻¹ * (P i).map σ).eval ((m : ℝ) : ℂ) * σ (α i) ^ m).im = 0 :=
    complex_eval_eq_zero_of_poly_lem h_step_13940.1 hconj (m : ℝ) m
  rw [hS] at h_step_38824
  have hV : dominantPartInternal (fun i => σ (α i)) (fun i => C (σ D)⁻¹ * (P i).map σ) m m =
      ((σ D)⁻¹ * T).re := by
    unfold dominantPartInternal
    rw [hS]
  have hu' : (u (skolemPeriod_2 k * m + r) : ℝ) = ((σ D)⁻¹ * T).re + ((σ D)⁻¹ * T').re := by
    have h := congrArg Complex.re aux_sym_4200
    rw [hsplit, mul_add, Complex.add_re, Complex.intCast_re] at h
    exact h
  rw [hV, hu']
  have hc : 0 < ‖(σ D)⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero h_step_22761)
  have hw : |((σ D)⁻¹ * T').re| < |((σ D)⁻¹ * T).re| := by
    have h1 : |((σ D)⁻¹ * T').re| ≤ ‖(σ D)⁻¹ * T'‖ := Complex.abs_re_le_norm _
    have h2 : ‖(σ D)⁻¹ * T‖ = |((σ D)⁻¹ * T).re| := by
      conv_lhs => rw [show (σ D)⁻¹ * T = ((((σ D)⁻¹ * T).re : ℝ) : ℂ) from
        Complex.ext (by simp) (by simp [h_step_38824])]
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul] at h1 h2
    calc _ ≤ ‖(σ D)⁻¹‖ * ‖T'‖ := h1
      _ < ‖(σ D)⁻¹‖ * ‖T‖ := mul_lt_mul_of_pos_left hlt hc
      _ = _ := h2
  rcases lt_trichotomy ((σ D)⁻¹ * T).re 0 with h | h | h
  · rw [abs_of_neg h] at hw
    have := (abs_lt.mp hw).2
    exact mul_pos_of_neg_of_neg (by linarith) h
  · rw [h, abs_zero] at hw
    exact absurd hw (not_lt.mpr (abs_nonneg _))
  · rw [abs_of_pos h] at hw
    have := (abs_lt.mp hw).1
    exact mul_pos (by linarith) h

theorem aux_lem_2748 (h_step_30793 : polyComplexSumDef_7)
    (h_step_39504 : computableDef_197) : SignThresholdEffectiveInternal := by
  obtain ⟨A, h_step_30459, hA⟩ := aux_lem_18742
  obtain ⟨h_step_49879, h_step_10688, hC⟩ := aux_lem_8820
  obtain ⟨B, hBc, hB⟩ := h_step_39504
  exact ⟨fun k H =>
      auxDef_12974 (fun n e d t => A (n, e, d, t)) (fun N d => h_step_49879 (N, d)) k (B k H),
    computable_lem_599 h_step_30459 h_step_10688 hBc, aux_lem_31682 hA hC h_step_30793 hB⟩

end aux_sym_5167.AuxNs191.AuxNs80

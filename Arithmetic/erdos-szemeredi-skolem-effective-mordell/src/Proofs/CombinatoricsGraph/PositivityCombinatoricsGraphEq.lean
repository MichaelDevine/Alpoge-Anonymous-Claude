import Proofs.CoreArithmetic.PositivityNormSumMem
import Proofs.CombinatoricsGraph.PositivityCombinatoricsGraphCoeff
import Proofs.CoreArithmetic.Subspace2CoreArithmetic2436
import Proofs.CoreArithmetic.Subspace2CoreArithmetic2518

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 Polynomial

theorem combinatorics_graph_eq_lem_6056 {A : ℕ → ℕ → ℕ → ℕ → ℕ} {h_step_hyp_56360 : ℕ → ℕ → ℕ}
    {B : ℕ → ℕ → ℕ} (hA : IsWittSubspaceLePred78 A) (hC : IsWittSubspaceEqPred1516 h_step_hyp_56360)
    (h_step_hyp_34926 : IsNatDegSumExistsPred2) (h_step_hyp_44748 : IsFinrankCoeffExistsPred8 B) :
    SignThresholdWith fun k H => computableDef_42 A h_step_hyp_56360 k (B k H) := by
  intro k H a u hu r hr s β Q sumDef_264 hs m hm
  obtain ⟨K, h_step_hyp_48996, iN, σ, τ, h_det_mem_hyp, hστ, h_mem_hyp_1784⟩ := h_step_hyp_44748 k H a u hu
  obtain ⟨s', α, P, D, hD0, -, h_step_hyp_61214, h_le_hyp_15198, h_step_hyp_15798⟩ := h_mem_hyp_1784 r hr
  obtain ⟨h_card_hyp_132, hnr, hconj⟩ := h_step_hyp_34926 k H a u hu r hr s' _ _ h_step_hyp_15798
  rw [core_arithmetic_eq_lem_18300 sumDef_264 h_step_hyp_15798]
  have h_eq_hyp_4036 : σ D ≠ 0 := (map_ne_zero σ).mpr hD0
  have hs' : 0 < s' := by
    obtain ⟨j, -⟩ := core_arithmetic_exists_lem_44 nat_deg_sum_eq_lem_4 sumDef_264 h_step_hyp_15798 ⟨0, hs⟩
    exact Fin.pos j
  have h_eq_hyp_3948 : ∀ i, (C (σ D)⁻¹ * (P i).map σ).natDegree = (P i).natDegree := fun i => by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero h_eq_hyp_4036), Polynomial.natDegree_map]
  have h_sum_hyp_304 : ∑ i, ((P i).natDegree + 1) ≤ k := by simpa only [h_eq_hyp_3948] using h_card_hyp_132
  have IsPolyCoeffNatDegLePred6 : ∀ i, (P i).natDegree ≤ k := fun i => by
    have := Finset.single_le_sum (f := fun i => (P i).natDegree + 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  have hnk : s' ≤ k := by
    have h1 : ∑ _i : Fin s', (1 : ℕ) ≤ ∑ i, ((P i).natDegree + 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left 1 _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have hP0 : ∀ i, P i ≠ 0 := fun i h => h_step_hyp_15798.2.2.1 i (by simp [h])
  have hα : IsWittSubspaceNeZeroPred44 α := by
    refine ⟨fun i h => h_step_hyp_15798.2.1 i (by simp [h]), fun i j hij p hp h1 => hnr.2 i j hij p hp ?_⟩
    have := congrArg σ h1
    rw [map_pow, map_div₀, map_one] at this
    exact this
  have h_step_hyp_11758 : ∀ i, IsNormLePred10 ((B k H : ℝ) + 1) (α i) := fun i =>
    ⟨(h_step_hyp_61214 i).1, fun φ => ((h_step_hyp_61214 i).2 φ).trans (by linarith)⟩
  have h_step_hyp_32850 : ∀ i j, IsNormLePred10 ((B k H : ℝ) + 1) ((P i).coeff j) := fun i j =>
    ⟨(h_le_hyp_15198 i j).1, fun φ => ((h_le_hyp_15198 i j).2 φ).trans (by linarith)⟩
  have h_step_hyp_35234 : ∀ i, ‖σ (α i)‖ ≤ dominantModulus fun i => σ (α i) := fun i => by
    unfold dominantModulus
    have := Finset.le_sup (f := fun i => ‖σ (α i)‖₊) (Finset.mem_univ i)
    exact_mod_cast this
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hs'⟩, Finset.mem_univ _⟩
    fun i => ‖σ (α i)‖₊
  have hR : ∃ i, ‖σ (α i)‖ = dominantModulus fun i => σ (α i) :=
    ⟨i₀, by unfold dominantModulus; rw [hi₀]; rfl⟩
  set T := ∑ i ∈ Finset.univ.filter (fun i => ‖σ (α i)‖ = dominantModulus fun i => σ (α i)),
    σ ((P i).eval (m : K)) * σ (α i) ^ m with hT
  set T' := ∑ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = dominantModulus fun i => σ (α i)),
    σ ((P i).eval (m : K)) * σ (α i) ^ m with hT'
  have hlt : ‖T'‖ < ‖T‖ :=
    combinatorics_graph_prop_of_finrank_nat_deg_lem hA hC σ τ hστ α P hnk h_det_mem_hyp hα hP0 IsPolyCoeffNatDegLePred6 h_step_hyp_11758 h_step_hyp_32850 hR h_step_hyp_35234 m hm
  have matrix_linear_eq_lem_5150 : (u (skolemPeriod k * m + r) : ℂ) =
      (σ D)⁻¹ * ∑ i, σ ((P i).eval (m : K)) * σ (α i) ^ m := by
    rw [h_step_hyp_15798.2.2.2 m, expPolySum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
      Polynomial.eval₂_at_natCast]
    ring
  have hsplit : ∑ i, σ ((P i).eval (m : K)) * σ (α i) ^ m = T + T' :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hS : ∑ i ∈ dominantIndices (fun i => σ (α i)),
      (C (σ D)⁻¹ * (P i).map σ).eval ((m : ℝ) : ℂ) * σ (α i) ^ m = (σ D)⁻¹ * T := by
    rw [hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.ofReal_natCast, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_map, Polynomial.eval₂_at_natCast]
    ring
  have h_eq_hyp_6764 : (∑ i ∈ dominantIndices (fun i => σ (α i)),
      (C (σ D)⁻¹ * (P i).map σ).eval ((m : ℝ) : ℂ) * σ (α i) ^ m).im = 0 :=
    sum_eq_zero_of_inj_lem_4 h_step_hyp_15798.1 hconj (m : ℝ) m
  rw [hS] at h_eq_hyp_6764
  have hV : dominantPart (fun i => σ (α i)) (fun i => C (σ D)⁻¹ * (P i).map σ) m m =
      ((σ D)⁻¹ * T).re := by
    unfold dominantPart
    rw [hS]
  have hu' : (u (skolemPeriod k * m + r) : ℝ) = ((σ D)⁻¹ * T).re + ((σ D)⁻¹ * T').re := by
    have h := congrArg Complex.re matrix_linear_eq_lem_5150
    rw [hsplit, mul_add, Complex.add_re, Complex.intCast_re] at h
    exact h
  rw [hV, hu']
  have hc : 0 < ‖(σ D)⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero h_eq_hyp_4036)
  have hw : |((σ D)⁻¹ * T').re| < |((σ D)⁻¹ * T).re| := by
    have h1 : |((σ D)⁻¹ * T').re| ≤ ‖(σ D)⁻¹ * T'‖ := Complex.abs_re_le_norm _
    have h2 : ‖(σ D)⁻¹ * T‖ = |((σ D)⁻¹ * T).re| := by
      conv_lhs => rw [show (σ D)⁻¹ * T = ((((σ D)⁻¹ * T).re : ℝ) : ℂ) from
        Complex.ext (by simp) (by simp [h_eq_hyp_6764])]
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

theorem combinatorics_graph_prop_lem_94 (h_step_hyp_34926 : IsNatDegSumExistsPred2)
    (h_step_hyp_44748 : IsComputableExistsPred228) : SignThresholdEffective := by
  obtain ⟨A, h_step_hyp_34548, hA⟩ := core_arithmetic_eq_lem_14472
  obtain ⟨h_step_hyp_56360, h_compact_hyp_6, hC⟩ := computable_eq_lem_374
  obtain ⟨B, hBc, hB⟩ := h_step_hyp_44748
  exact ⟨fun k H =>
      computableDef_42 (fun n e d t => A (n, e, d, t)) (fun N d => h_step_hyp_56360 (N, d)) k (B k H),
    computable_eq_lem_938 h_step_hyp_34548 h_compact_hyp_6 hBc, combinatorics_graph_eq_lem_6056 hA hC h_step_hyp_34926 hB⟩

end Arithmetic2.Roth.Positivity

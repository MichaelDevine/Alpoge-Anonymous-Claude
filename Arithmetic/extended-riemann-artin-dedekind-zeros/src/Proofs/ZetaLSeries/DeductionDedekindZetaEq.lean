import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs4

open NumberField NumberField.InfinitePlace Filter Topology

private lemma dedekind_zeta_eq_zero_lem (K : Type*) [Field K] [NumberField K] (s : ℝ) :
    (dedekindZeta K s).im = 0 := by
  have h : dedekindZeta K s = ((∑' n : ℕ, (if n = 0 then (0 : ℝ) else
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) / (n : ℝ) ^ s) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold dedekindZeta LSeries
    congr 1
    funext n
    rw [LSeries.term_def]
    split_ifs with hn
    · simp
    · rw [Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n)]
      push_cast
      rfl
  rw [h, Complex.ofReal_im]

theorem dedekind_zeta_log_abs_eq_zero_lem (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1, 0 < (dedekindZeta K s).re ∧ (dedekindZeta K s).im = 0 ∧
      |Real.log (dedekindZeta K s).re - Real.log (1 / (s - 1))| ≤ C := by
  set r := dedekindZeta_residue K with hr
  have hr0 : 0 < r := dedekindZeta_residue_pos K
  have hg : Tendsto (fun s : ℝ ↦ (s - 1) * (dedekindZeta K s).re) (𝓝[>] 1) (𝓝 r) := by
    have h := (Complex.continuous_re.tendsto _).comp (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
    refine h.congr' (Eventually.of_forall fun s ↦ ?_) |>.trans (by simp [hr])
    simp [Complex.mul_re, dedekind_zeta_eq_zero_lem K s]
  refine ⟨max |Real.log (r / 2)| |Real.log (2 * r)|, ?_⟩
  have h1 : ∀ᶠ s : ℝ in 𝓝[>] 1, r / 2 < (s - 1) * (dedekindZeta K s).re :=
    hg.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ s : ℝ in 𝓝[>] 1, (s - 1) * (dedekindZeta K s).re < 2 * r :=
    hg.eventually (gt_mem_nhds (by linarith))
  have h3 : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s := self_mem_nhdsWithin
  filter_upwards [h1, h2, h3] with s hs1 det_eq_lem_132 h_le_hyp_13608
  have hs : 0 < s - 1 := by linarith
  set g := (s - 1) * (dedekindZeta K s).re with h_step_hyp_50890
  have h_lt_hyp_1018 : 0 < g := by linarith
  have core_arithmetic_eq_of_has_deriv_lem_2 : (dedekindZeta K s).re = g * (1 / (s - 1)) := by
    rw [h_step_hyp_50890]; field_simp
  have hpos : 0 < (dedekindZeta K s).re := by
    rw [core_arithmetic_eq_of_has_deriv_lem_2]; positivity
  refine ⟨hpos, dedekind_zeta_eq_zero_lem K s, ?_⟩
  have diff_on_diff_exists_lem_8 : Real.log (dedekindZeta K s).re - Real.log (1 / (s - 1)) = Real.log g := by
    rw [core_arithmetic_eq_of_has_deriv_lem_2, Real.log_mul h_lt_hyp_1018.ne' (by positivity)]; ring
  rw [diff_on_diff_exists_lem_8]
  have val_fld_1682 : Real.log (r / 2) < Real.log g := Real.log_lt_log (by positivity) hs1
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log g < Real.log (2 * r) := Real.log_lt_log h_lt_hyp_1018 det_eq_lem_132
  rw [abs_le]
  constructor
  · have := neg_abs_le (Real.log (r / 2))
    have := le_max_left |Real.log (r / 2)| |Real.log (2 * r)|
    linarith
  · have := le_abs_self (Real.log (2 * r))
    have := le_max_right |Real.log (r / 2)| |Real.log (2 * r)|
    linarith

end WittSubspaceNs4

end ArtinGaloisNs1706

end Deduction

import Proofs.MatrixLinear.AllDegreesFormLinIndepSubmodule
import Proofs.MatrixLinear.AllDegreesFormNormExistsLinPart2

namespace Arithmetic2.AllDegreesForm

open Matrix Submodule
open scoped InnerProductSpace

private lemma sum_eq_of_euclid_lem {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (g : Fin N → ℝ) :
    ⟪y, WithLp.toLp 2 g⟫_ℝ = ∑ j, y j * g j := by
  simp [PiLp.inner_apply, mul_comm]

private lemma matrix_linear_mem_lem_1606 {N n : ℕ} (b : Fin n → Fin N → ℤ) (k : Fin N → ℤ)
    (hk : k ∈ span ℤ (Set.range b)) :
    WithLp.toLp 2 (fun j => (k j : ℝ)) ∈
      span ℤ (Set.range fun i => WithLp.toLp 2 (fun j => (b i j : ℝ))) := by
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).1 hk
  have h : WithLp.toLp 2 (fun j => (((∑ i, c i • b i) j : ℤ) : ℝ)) =
      ∑ i, c i • WithLp.toLp 2 (fun j => (b i j : ℝ)) := by
    ext j
    simp [Finset.sum_apply]
  rw [h]
  exact sum_mem fun i _ => zsmul_mem (subset_span (Set.mem_range_self i)) _

private lemma matrix_linear_prop_of_matrix_abs_lem_4 (hD : IsMatrixSumExistsPred4) (hR : IsMatrixSumExistsPred10)
    {d N n : ℕ} (M : Matrix (Fin d) (Fin N) ℤ) (b : Fin n → Fin N → ℤ)
    (h_step_hyp_49306 : ∀ i, M.mulVec (b i) = 0)
    (h_step_hyp_47588 : ∀ k : Fin N → ℤ, M.mulVec k = 0 → k ∈ span ℤ (Set.range b))
    (h_step_hyp_29220 : ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) →
      x ∈ span ℝ (Set.range fun i j => (b i j : ℝ)))
    (ε : ℝ)
    (H : ∀ (ξ : Fin N → ℤ) (y : Fin d → ℝ), (∀ j, |ξ j - ∑ i, y i * M i j| ≤ ε) →
      ∀ k : Fin N → ℤ, M.mulVec k = 0 → ξ ⬝ᵥ k = 0)
    (y : EuclideanSpace ℝ (Fin N))
    (hy : y ∈ span ℝ (Set.range fun i => WithLp.toLp 2 (fun j => (b i j : ℝ))))
    (h_sum_hyp_218 : IsSubmoduleExistsPred112 (span ℤ (Set.range fun i => WithLp.toLp 2 (fun j => (b i j : ℝ)))) y)
    (h_step_hyp_47216 : ‖y‖ < ε) : y = 0 := by
  have hint : ∀ k : Fin N → ℤ, M.mulVec k = 0 → ∃ m : ℤ, ∑ j, y j * k j = m := by
    intro k hk
    obtain ⟨m, hm⟩ := h_sum_hyp_218 _ (matrix_linear_mem_lem_1606 b k (h_step_hyp_47588 k hk))
    exact ⟨m, by rw [← hm, sum_eq_of_euclid_lem]⟩
  obtain ⟨ξ, hξ⟩ := hD d N M (fun j => y j) hint
  have hb : ∀ i, ∑ j, ((ξ j : ℝ) - y j) * (b i j : ℝ) = 0 := by
    intro i
    have h := hξ (b i) (h_step_hyp_49306 i)
    simp only [sub_mul, Finset.sum_sub_distrib, h]
    push_cast
    ring
  have h_step_hyp_7524 : ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) →
      ∑ j, ((ξ j : ℝ) - y j) * x j = 0 := by
    intro x hx
    obtain ⟨t, rfl⟩ := (mem_span_range_iff_exists_fun ℝ).1 (h_step_hyp_29220 x hx)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := congrArg (t i * ·) (hb i)
    simp only [mul_zero, Finset.mul_sum] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨c, hc⟩ := hR d N M _ h_step_hyp_7524
  have h_ne_zero_hyp_416 := H ξ c fun j => by
    rw [← hc j, sub_sub_cancel]
    exact ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le y j)).trans h_step_hyp_47216.le
  have hyb : ∀ i, ⟪y, WithLp.toLp 2 (fun j => (b i j : ℝ))⟫_ℝ = 0 := by
    intro i
    rw [sum_eq_of_euclid_lem, hξ (b i) (h_step_hyp_49306 i)]
    have h := h_ne_zero_hyp_416 (b i) (h_step_hyp_49306 i)
    simp only [dotProduct] at h
    exact_mod_cast h
  obtain ⟨s, hs⟩ := (mem_span_range_iff_exists_fun ℝ).1 hy
  have h_step_hyp_19990 : ⟪y, y⟫_ℝ = 0 := by
    nth_rewrite 2 [← hs]
    simp [inner_sum, inner_smul_right, hyb]
  exact inner_self_eq_zero.1 h_step_hyp_19990

theorem matrix_linear_eq_lem_12156 : IsMatrixLinearEqPred398 := by
  intro hB hD hR d N M ε hε H x hx
  obtain ⟨n, b, hli, h_step_hyp_49306, h_step_hyp_47588, h_step_hyp_29220⟩ := hB d N M
  set card_ne_zero_lem_14 : Fin n → EuclideanSpace ℝ (Fin N) := fun i => WithLp.toLp 2 (fun j => (b i j : ℝ))
    with h_eq_hyp_6258
  have h_lin_indep_hyp_36 : LinearIndependent ℝ card_ne_zero_lem_14 :=
    hli.map' (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
  have hρ : ∀ y ∈ span ℝ (Set.range card_ne_zero_lem_14), y ≠ 0 →
      IsSubmoduleExistsPred112 (span ℤ (Set.range card_ne_zero_lem_14)) y → 1 ≤ (1 / ε) * ‖y‖ := by
    intro y hy hy0 h_sum_hyp_218
    rw [one_div, inv_mul_eq_div, one_le_div hε]
    by_contra hlt
    exact hy0 (matrix_linear_prop_of_matrix_abs_lem_4 hD hR M b h_step_hyp_49306 h_step_hyp_47588 h_step_hyp_29220 ε H y hy h_sum_hyp_218 (not_le.1 hlt))
  have hmem : WithLp.toLp 2 x ∈ span ℝ (Set.range card_ne_zero_lem_14) := by
    obtain ⟨t, ht⟩ := (mem_span_range_iff_exists_fun ℝ).1 (h_step_hyp_29220 x hx)
    refine (mem_span_range_iff_exists_fun ℝ).2 ⟨t, ?_⟩
    rw [← ht]
    ext j
    simp [h_eq_hyp_6258, Finset.sum_apply]
  obtain ⟨u, hu, hxu⟩ := norm_exists_of_lin_indep_lem card_ne_zero_lem_14 h_lin_indep_hyp_36 (1 / ε) hρ _ hmem
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℤ).1 hu
  have hnN : n ≤ N := by simpa using h_lin_indep_hyp_36.fintype_card_le_finrank
  refine ⟨∑ i, c i • b i, ?_, fun j => ?_⟩
  · rw [mulVec_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [mulVec_smul, h_step_hyp_49306 i, smul_zero]
  · have hj : x j - (((∑ i, c i • b i) j : ℤ) : ℝ) = (WithLp.toLp 2 x - u) j := by
      rw [← hc]
      simp [h_eq_hyp_6258, Finset.sum_apply]
    have hsq : √(n : ℝ) ≤ N := by
      rw [Real.sqrt_le_iff]
      refine ⟨Nat.cast_nonneg _, ?_⟩
      exact_mod_cast Nat.pow_le_pow_left hnN 2 |>.trans' (Nat.le_self_pow two_ne_zero n)
    have h_le_hyp_14842 : (n : ℝ) ≤ N := by exact_mod_cast hnN
    rw [hj]
    calc |(WithLp.toLp 2 x - u) j| = ‖(WithLp.toLp 2 x - u) j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖WithLp.toLp 2 x - u‖ := PiLp.norm_apply_le _ j
      _ ≤ n * √n * (1 / ε) / 2 := hxu
      _ ≤ N * N * (1 / ε) / 2 := by gcongr
      _ ≤ (N : ℝ) ^ 2 / ε := by
        have : (0 : ℝ) ≤ (N : ℝ) ^ 2 / ε := by positivity
        rw [show (N : ℝ) * N * (1 / ε) / 2 = (N : ℝ) ^ 2 / ε / 2 by ring]
        linarith

end Arithmetic2.AllDegreesForm

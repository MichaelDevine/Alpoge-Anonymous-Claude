import Mathlib
import Proofs.Calculus.LinIndepComplexDeriv
import Proofs.Convex.ConvexComplexDerivLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.A.AuxNs1248

open Metric

noncomputable section

open Classical in
def complexDef_182 {K : Type} (g : ℂ → K → ℂ) (P : K → Prop) (l : ℕ) (ζ : ℂ) : K → ℂ :=
  fun α => if P α then aux_sym_905 l (fun z => g z α) ζ else 0

theorem eq_of_complex_lem_527 {K : Type} (g : ℂ → K → ℂ) (P : K → Prop) (l : ℕ) (ζ : ℂ) (α : K) (h : P α) :
    complexDef_182 g P l ζ α = aux_sym_905 l (fun z => g z α) ζ := by
  simp [complexDef_182, h]

theorem eq_zero_of_complex_lem_134 {K : Type} (g : ℂ → K → ℂ) (P : K → Prop) (l : ℕ) (ζ : ℂ) (α : K)
    (h : ¬ P α) : complexDef_182 g P l ζ α = 0 := by
  simp [complexDef_182, h]

theorem exp_log_eq_lem_13 (n : ℕ) {d : ℝ} (hd : 0 < d) :
    Real.exp (((n : ℤ) : ℝ) * Real.log d) = d ^ n := by
  rw [Int.cast_natCast, Real.exp_nat_mul, Real.exp_log hd]

theorem aux_sym_1081 (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : aux_sym_153 μ κ ≤ 1 / (16 * κ) := by
  unfold aux_sym_153
  have h_step_21241 : (1 : ℝ) ≤ 8 ^ (μ + 1) := one_le_pow₀ (by norm_num)
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

theorem aux_lem_27493 (μ : ℕ) : 0 < sig μ := by
  unfold sig
  positivity

theorem aux_le_lem_9744 (μ : ℕ) : sig μ ≤ 1 / 2 := by
  unfold sig
  have h1 : (1 : ℝ) ≤ (4 * ((μ : ℝ) + 1)) ^ (3 * (μ + 1) ^ 2) :=
    one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) μ; linarith)
  have h2 := inv_le_one_of_one_le₀ h1
  linarith

theorem norm_le_of_complex_lem_65 {K : Type} [Fintype K] (g : ℂ → K → ℂ) (P : K → Prop) (μ : ℕ) (κ ρ L η : ℝ)
    (ζ u : ℂ) (k : Fin (μ + 1)) (hρ : 0 < ρ) (hη : 0 < η) (hL : 1 ≤ L)
    (hLμ : (μ : ℝ) ≤ L * (η / 2)) (aux_sym_6653 : 0 < ‖u - ζ‖) (h_step_37884 : ‖u - ζ‖ ≤ ρ / 2)
    (h_step_51641 : 4 * κ * ‖u - ζ‖ ≤ η * ρ) (hκ : 1 ≤ κ)
    (aux_sym_812 : ∀ α, P α → aux_sym_2685 μ κ ρ (fun z => g z α) ζ) (hz : ∀ α, ¬ P α → g u α = 0)
    (hdom : ∀ l : Fin (μ + 1), l ≠ k →
      L * ‖complexDef_182 g P l ζ‖ * ‖u - ζ‖ ^ (l : ℕ) ≤ ‖complexDef_182 g P k ζ‖ * ‖u - ζ‖ ^ (k : ℕ)) :
    ‖g u - (u - ζ) ^ (k : ℕ) • complexDef_182 g P k ζ‖ ≤ η * (‖complexDef_182 g P k ζ‖ * ‖u - ζ‖ ^ (k : ℕ)) := by
  set d := ‖u - ζ‖ with hd
  set T : ℕ → K → ℂ := fun l => complexDef_182 g P l ζ with hT
  set B := ‖T k‖ * d ^ (k : ℕ) with hB
  have hB0 : 0 ≤ B := by positivity
  have h_step_14704 : 0 < L := by linarith
  have hle : ∀ l : Fin (μ + 1), l ≠ k → ‖T l‖ * d ^ (l : ℕ) ≤ B / L := by
    intro l hl
    rw [le_div_iff₀ h_step_14704]
    linarith [hdom l hl]
  have hmax : ∀ l : Fin (μ + 1), ‖T l‖ * d ^ (l : ℕ) ≤ B := by
    intro l
    by_cases hl : l = k
    · rw [hl]
    · have := hdom l hl
      have h0 : 0 ≤ ‖T l‖ * d ^ (l : ℕ) := by positivity
      nlinarith
  have hfac : 2 * κ * (d / ρ) ≤ η / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hρ]
    linarith
  have h_step_1308 : ∀ α, ‖g u α - ∑ j : Fin (μ + 1), (u - ζ) ^ (j : ℕ) * T j α‖ ≤ η / 2 * B := by
    intro α
    by_cases hP : P α
    · obtain ⟨l, hl, aux_sym_7917⟩ := aux_lem_25261 μ κ ρ (fun z => g z α) ζ hρ (aux_sym_812 α hP) u h_step_37884
      have hsum : ∑ j : Fin (μ + 1), (u - ζ) ^ (j : ℕ) * T j α =
          ∑ j ∈ Finset.range (μ + 1), aux_sym_905 j (fun z => g z α) ζ * (u - ζ) ^ j := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => aux_sym_905 j (fun z => g z α) ζ * (u - ζ) ^ j)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hT]
        simp only
        rw [eq_of_complex_lem_527 g P j ζ α hP, mul_comm]
      rw [hsum]
      have h_step_10141 : ‖aux_sym_905 l (fun z => g z α) ζ‖ ≤ ‖T l‖ := by
        rw [hT]
        simp only
        rw [← eq_of_complex_lem_527 g P l ζ α hP]
        exact norm_le_pi_norm (complexDef_182 g P l ζ) α
      have hm := hmax ⟨l, Nat.lt_succ_of_le hl⟩
      simp only at hm
      have h_step_18868 : 0 ≤ 2 * κ * (d / ρ) := by positivity
      calc _ ≤ 2 * κ * (d / ρ) * (‖aux_sym_905 l (fun z => g z α) ζ‖ * d ^ l) := aux_sym_7917
        _ ≤ 2 * κ * (d / ρ) * B := by
            apply mul_le_mul_of_nonneg_left _ h_step_18868
            exact (mul_le_mul_of_nonneg_right h_step_10141 (by positivity)).trans hm
        _ ≤ η / 2 * B := mul_le_mul_of_nonneg_right hfac hB0
    · have h0 : ∀ j : Fin (μ + 1), T j α = 0 := fun j => eq_zero_of_complex_lem_134 g P j ζ α hP
      simp only [h0, mul_zero, Finset.sum_const_zero, sub_zero, hz α hP, norm_zero]
      positivity
  have aux_sym_7047 : ‖g u - ∑ j : Fin (μ + 1), (u - ζ) ^ (j : ℕ) • T j‖ ≤ η / 2 * B := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h_step_1308 α
  have h_step_12352 : ‖∑ j ∈ Finset.univ.erase k, (u - ζ) ^ (j : ℕ) • T j‖ ≤ η / 2 * B := by
    calc _ ≤ ∑ j ∈ Finset.univ.erase k, ‖(u - ζ) ^ (j : ℕ) • T j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase k, B / L := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_smul, norm_pow, mul_comm]
          exact hle j (Finset.ne_of_mem_erase hj)
      _ = (μ : ℝ) * (B / L) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          simp
      _ ≤ (L * (η / 2)) * (B / L) := mul_le_mul_of_nonneg_right hLμ (by positivity)
      _ = η / 2 * B := by field_simp
  have hsplit : g u - (u - ζ) ^ (k : ℕ) • T k =
      (g u - ∑ j : Fin (μ + 1), (u - ζ) ^ (j : ℕ) • T j) +
        ∑ j ∈ Finset.univ.erase k, (u - ζ) ^ (j : ℕ) • T j := by
    rw [← Finset.add_sum_erase Finset.univ (fun j : Fin (μ + 1) => (u - ζ) ^ (j : ℕ) • T j)
      (Finset.mem_univ k)]
    abel
  calc ‖g u - (u - ζ) ^ (k : ℕ) • T k‖ ≤ η / 2 * B + η / 2 * B := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add aux_sym_7047 h_step_12352)
    _ = η * B := by ring

end

end aux_sym_1422.A.AuxNs1248

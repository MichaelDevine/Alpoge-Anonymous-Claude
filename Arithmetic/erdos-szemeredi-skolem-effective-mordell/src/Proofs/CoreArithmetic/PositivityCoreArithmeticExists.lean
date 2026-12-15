import Proofs.CoreArithmetic.PositivityNormLe58
import Proofs.CoreArithmetic.PositivityCoreArithmeticMem

noncomputable section

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 Polynomial

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}

theorem core_arithmetic_exists_of_inj_nat_deg_lem (hinj : Function.Injective β)
    (hq : IsWittSubspaceNeZeroPred44 β)
    (polynomial_rings_eq_lem_148 : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    {i₀ j : Fin s} (hi₀ : β i₀ = (dominantModulus β : ℂ))
    (h_le_hyp_922 : (Q i₀).natDegree = dominantDegree β Q) (hj : j ∈ dominantIndices β)
    (prop_fld_236 : β j ≠ (dominantModulus β : ℂ)) (h_step_hyp_60444 : (Q j).natDegree = dominantDegree β Q)
    (he : 1 ≤ dominantDegree β Q) (hD : dominantCount β Q = 6) :
    ∃ j', β j' = starRingEnd ℂ (β j) ∧ Q j' = (Q j).map (starRingEnd ℂ) ∧ j ≠ i₀ ∧ j' ≠ i₀ ∧
      j' ≠ j ∧ dominantIndices β = {i₀, j, j'} ∧ dominantDegree β Q = 1 := by
  classical
  obtain ⟨IsSumExistsPred28, -⟩ :=
    core_arithmetic_le_of_inj_nat_deg_lem hinj hq polynomial_rings_eq_lem_148 hi₀ h_le_hyp_922 hj prop_fld_236 h_step_hyp_60444
  have he1 : dominantDegree β Q = 1 := by omega
  obtain ⟨j', h_step_hyp_40148, h_step_hyp_56942⟩ := polynomial_rings_eq_lem_148 j
  have hji : j ≠ i₀ := fun h => prop_fld_236 (h ▸ hi₀)
  have h_ne_hyp_86 : j' ≠ i₀ := by
    intro h
    apply prop_fld_236
    have h2 := congrArg (starRingEnd ℂ) (h_step_hyp_40148.symm.trans (congrArg β h))
    rw [Complex.conj_conj, hi₀, Complex.conj_ofReal] at h2
    exact h2
  have h_ne_hyp_94 : j' ≠ j := fun h =>
    core_arithmetic_ne_of_inj_lem hinj hq hi₀ hj hji (by rw [← h_step_hyp_40148, h])
  have h_step_hyp_43680 : j' ∈ dominantIndices β := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [h_step_hyp_40148, Complex.norm_conj]
    exact (Finset.mem_filter.1 hj).2
  have h_mem_hyp_2204 := core_arithmetic_mem_lem_40 hi₀
  have h_finrank_le_hyp_42 : (Q j').natDegree = (Q j).natDegree := by
    rw [h_step_hyp_56942, natDegree_map_eq_of_injective (starRingEnd ℂ).injective]
  have hsub : ({i₀, j, j'} : Finset (Fin s)) ⊆ dominantIndices β := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    exacts [h_mem_hyp_2204, hj, h_step_hyp_43680]
  have hsum : ∑ i ∈ ({i₀, j, j'} : Finset (Fin s)), ((Q i).natDegree + 1) = 6 := by
    rw [Finset.sum_insert (by simp [hji.symm, h_ne_hyp_86.symm]), Finset.sum_pair h_ne_hyp_94.symm, h_finrank_le_hyp_42]
    omega
  have heq : dominantIndices β = {i₀, j, j'} := by
    refine (Finset.Subset.antisymm hsub fun i hi => ?_).symm
    by_contra hiS
    have h1 : ∑ t ∈ insert i ({i₀, j, j'} : Finset (Fin s)), ((Q t).natDegree + 1) ≤
        dominantCount β Q := Finset.sum_le_sum_of_subset (Finset.insert_subset hi hsub)
    rw [Finset.sum_insert hiS, hsum, hD] at h1
    omega
  exact ⟨j', h_step_hyp_40148, h_step_hyp_56942, hji, h_ne_hyp_86, h_ne_hyp_94, heq, he1⟩

theorem sum_mem_lem_612 {i₀ j j' : Fin s} (hji : j ≠ i₀) (h_ne_hyp_86 : j' ≠ i₀) (h_ne_hyp_94 : j' ≠ j)
    (T : Fin s → ℂ) (hT : T j' = starRingEnd ℂ (T j)) :
    (∑ i ∈ ({i₀, j, j'} : Finset (Fin s)), T i).re = (T i₀).re + 2 * (T j).re := by
  rw [Finset.sum_insert (by simp [hji.symm, h_ne_hyp_86.symm]), Finset.sum_pair h_ne_hyp_94.symm, hT,
    Complex.add_re, Complex.add_re, Complex.conj_re]
  ring

theorem coeff_eq_of_nat_deg_lem_38 {P : ℂ[X]} (hP : P.natDegree ≤ 1) (y : ℂ) :
    P.eval y = P.coeff 0 + P.coeff 1 * y := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one, zero_add]

theorem coeff_eq_of_nat_deg_lem_16 {i₀ j j' : Fin s} (hρ : dominantModulus β ≠ 0)
    (hi₀ : β i₀ = (dominantModulus β : ℂ)) (h_step_hyp_40148 : β j' = starRingEnd ℂ (β j))
    (h_step_hyp_56942 : Q j' = (Q j).map (starRingEnd ℂ)) (hji : j ≠ i₀) (h_ne_hyp_86 : j' ≠ i₀) (h_ne_hyp_94 : j' ≠ j)
    (hdom : dominantIndices β = {i₀, j, j'}) (h₀ : (Q i₀).natDegree ≤ 1)
    (hj1 : (Q j).natDegree ≤ 1) (x : ℝ) (m : ℕ) :
    dominantPart β Q x m = dominantModulus β ^ m *
      (x * (((Q i₀).coeff 1).re + 2 * ((Q j).coeff 1 * (β j / dominantModulus β) ^ m).re) +
        (((Q i₀).coeff 0).re + 2 * ((Q j).coeff 0 * (β j / dominantModulus β) ^ m).re)) := by
  set ρ := dominantModulus β with h_step_hyp_49854
  have h_mem_hyp_3336 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  set l := β j / (ρ : ℂ) with hl
  have h_step_hyp_42764 : β j = (ρ : ℂ) * l := by rw [hl, mul_div_cancel₀ _ h_mem_hyp_3336]
  have h_coeff_eq_hyp_46 : ((Q j).map (starRingEnd ℂ)).natDegree ≤ 1 := by
    rwa [natDegree_map_eq_of_injective (starRingEnd ℂ).injective]
  have h_eq_hyp_7554 : (Q j').eval (x : ℂ) * β j' ^ m =
      starRingEnd ℂ ((Q j).eval (x : ℂ) * β j ^ m) := by
    rw [h_step_hyp_56942, h_step_hyp_40148, coeff_eq_of_nat_deg_lem_38 h_coeff_eq_hyp_46, coeff_eq_of_nat_deg_lem_38 hj1, coeff_map,
      coeff_map]
    simp only [map_mul, map_add, map_pow, Complex.conj_ofReal]
  unfold dominantPart
  rw [hdom]
  refine (sum_mem_lem_612 hji h_ne_hyp_86 h_ne_hyp_94 (fun i => (Q i).eval (x : ℂ) * β i ^ m) h_eq_hyp_7554).trans ?_
  simp only [hi₀, h_step_hyp_42764, coeff_eq_of_nat_deg_lem_38 h₀, coeff_eq_of_nat_deg_lem_38 hj1, mul_pow,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem coeff_eq_lem_878 {i₀ j j' : Fin s} (hρ : dominantModulus β ≠ 0)
    (hi₀ : β i₀ = (dominantModulus β : ℂ)) (h_step_hyp_40148 : β j' = starRingEnd ℂ (β j))
    (h_step_hyp_56942 : Q j' = (Q j).map (starRingEnd ℂ)) (hji : j ≠ i₀) (h_ne_hyp_86 : j' ≠ i₀) (h_ne_hyp_94 : j' ≠ j)
    (hdom : dominantIndices β = {i₀, j, j'}) (he1 : dominantDegree β Q = 1) (m : ℕ) :
    dominantLead β Q m = dominantModulus β ^ m *
      (((Q i₀).coeff 1).re + 2 * ((Q j).coeff 1 * (β j / dominantModulus β) ^ m).re) := by
  set ρ := dominantModulus β with h_step_hyp_49854
  have h_mem_hyp_3336 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  set l := β j / (ρ : ℂ) with hl
  have h_step_hyp_42764 : β j = (ρ : ℂ) * l := by rw [hl, mul_div_cancel₀ _ h_mem_hyp_3336]
  have h_eq_hyp_7554 : (Q j').coeff 1 * β j' ^ m = starRingEnd ℂ ((Q j).coeff 1 * β j ^ m) := by
    rw [h_step_hyp_56942, h_step_hyp_40148, coeff_map, map_mul, map_pow]
  unfold dominantLead
  rw [hdom, he1]
  refine (sum_mem_lem_612 hji h_ne_hyp_86 h_ne_hyp_94 (fun i => (Q i).coeff 1 * β i ^ m) h_eq_hyp_7554).trans ?_
  simp only [hi₀, h_step_hyp_42764, mul_pow, ← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem core_arithmetic_exists_of_inj_nat_deg_lem_2 (hinj : Function.Injective β) (hq : IsWittSubspaceNeZeroPred44 β)
    (polynomial_rings_eq_lem_148 : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    {i₀ j : Fin s} (hi₀ : β i₀ = (dominantModulus β : ℂ))
    (h_le_hyp_922 : (Q i₀).natDegree = dominantDegree β Q) (hj : j ∈ dominantIndices β)
    (prop_fld_236 : β j ≠ (dominantModulus β : ℂ)) (h_step_hyp_60444 : (Q j).natDegree = dominantDegree β Q)
    (he : 1 ≤ dominantDegree β Q) (hD : dominantCount β Q = 6)
    (polynomialRingsDef_1086 : ¬IsCriticalClass 7 β Q) (hst : ¬IsStableClass β Q) (h_diff_hyp_84 : ¬IsOscillatingClass β Q) :
    ∃ j', β j' = starRingEnd ℂ (β j) ∧ Q j' = (Q j).map (starRingEnd ℂ) ∧
      Q i₀ = (Q i₀).map (starRingEnd ℂ) ∧ (Q j).coeff 1 ≠ 0 ∧
      ((Q i₀).coeff 1).re = 2 * ‖(Q j).coeff 1‖ ∧ ‖β j / dominantModulus β‖ = 1 ∧
      (∀ n : ℕ, 0 < n → (β j / dominantModulus β) ^ n ≠ 1) ∧
      ∀ (A : ℝ) (z c : ℂ), A = ((Q i₀).coeff 1).re →
        z = -2 * starRingEnd ℂ ((Q j).coeff 1) / A → c = (Q j).coeff 0 * z →
        ‖z‖ = 1 ∧ 0 < A ∧
        ((((Q i₀).coeff 0).re + 2 * c.re < 0) ∨
          (((Q i₀).coeff 0).re + 2 * c.re = 0 ∧ 7 * A ≤ |-2 * c.im|)) ∧
        ∀ (x : ℝ) (m : ℕ), dominantPart β Q x m = dominantModulus β ^ m *
          ((A * x + -2 * c.re) * (1 - ((β j / dominantModulus β) ^ m / z).re) +
            -2 * c.im * ((β j / dominantModulus β) ^ m / z).im +
              (((Q i₀).coeff 0).re + 2 * c.re)) := by
  classical
  obtain ⟨j', h_step_hyp_40148, h_step_hyp_56942, hji, h_ne_hyp_86, h_ne_hyp_94, hdom, he1⟩ :=
    core_arithmetic_exists_of_inj_nat_deg_lem hinj hq polynomial_rings_eq_lem_148 hi₀ h_le_hyp_922 hj prop_fld_236 h_step_hyp_60444 he hD
  have h_lt_hyp_894 : dominantModulus β ≠ 0 := fun h => hq.1 i₀ (by rw [hi₀, h, Complex.ofReal_zero])
  have h_lt_hyp_184 : 0 < dominantModulus β := lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm h_lt_hyp_894)
  have h_eq_hyp_4326 := coeff_eq_of_nat_deg_lem_16 h_lt_hyp_894 hi₀ h_step_hyp_40148 h_step_hyp_56942 hji h_ne_hyp_86 h_ne_hyp_94 hdom
    (h_le_hyp_922.trans he1).le (h_step_hyp_60444.trans he1).le
  have hlead := coeff_eq_lem_878 h_lt_hyp_894 hi₀ h_step_hyp_40148 h_step_hyp_56942 hji h_ne_hyp_86 h_ne_hyp_94 hdom he1
  set ρ := dominantModulus β with h_step_hyp_49854
  set l := β j / (ρ : ℂ) with hl
  obtain ⟨i', h_step_hyp_12882, h_step_hyp_11534⟩ := polynomial_rings_eq_lem_148 i₀
  have hi' : i' = i₀ := hinj (by rw [h_step_hyp_12882, hi₀, Complex.conj_ofReal])
  have h_eq_hyp_6764 : Q i₀ = (Q i₀).map (starRingEnd ℂ) := by rw [← h_step_hyp_11534, hi']
  have hb1 : (Q j).coeff 1 ≠ 0 := by
    have h_step_hyp_55480 : (Q j).natDegree = 1 := h_step_hyp_60444.trans he1
    have h_le_hyp_13556 : Q j ≠ 0 := fun h => by simp [h] at h_step_hyp_55480
    have h1 := leadingCoeff_ne_zero.mpr h_le_hyp_13556
    rwa [leadingCoeff, h_step_hyp_55480] at h1
  have val_fld_1682 : ‖l‖ = 1 := by
    rw [hl, norm_div, (Finset.mem_filter.1 hj).2, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h_lt_hyp_184, div_self h_lt_hyp_894]
  have hlr : ∀ n : ℕ, 0 < n → l ^ n ≠ 1 := by
    intro n hn
    rw [hl, ← hi₀]
    exact hq.2 j i₀ hji n hn
  have hnl : ∀ m : ℕ, 0 ≤ ((Q i₀).coeff 1).re + 2 * ((Q j).coeff 1 * l ^ m).re := by
    intro m
    have h1 : 0 ≤ dominantLead β Q m := not_lt.mp fun h => h_diff_hyp_84 ⟨m, h⟩
    rw [hlead m] at h1
    exact (mul_nonneg_iff_of_pos_left (pow_pos h_lt_hyp_184 m)).mp h1
  have hA : ((Q i₀).coeff 1).re = 2 * ‖(Q j).coeff 1‖ := by
    refine le_antisymm ?_ (norm_le_lem_58 val_fld_1682 hlr hnl)
    by_contra hlt
    obtain ⟨X, hX⟩ := core_arithmetic_le_of_norm_lem_16 (b₀ := (Q j).coeff 0)
      (a₀ := ((Q i₀).coeff 0).re) val_fld_1682 (not_le.mp hlt)
    exact hst ⟨X, fun x hx m => by
      rw [h_eq_hyp_4326 x m]
      exact mul_nonneg (pow_nonneg h_lt_hyp_184.le m) (hX x hx m)⟩
  refine ⟨j', h_step_hyp_40148, h_step_hyp_56942, h_eq_hyp_6764, hb1, hA, val_fld_1682, hlr, fun A z c h_step_hyp_60346 hz hc => ?_⟩
  have core_arithmetic_prop_lem_3428 : ‖(Q j).coeff 1‖ = A / 2 := by rw [h_step_hyp_60346, hA]; ring
  have h_ne_zero_hyp_1938 : 0 < A := by
    rw [h_step_hyp_60346, hA]
    exact mul_pos two_pos (norm_pos_iff.mpr hb1)
  have h_step_hyp_34548 : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h_ne_zero_hyp_1938.ne'
  have h2n : ‖(-2 : ℂ)‖ = 2 := by simp
  have matrix_linear_eq_lem_13028 : ‖z‖ = 1 := by
    rw [hz, norm_div, norm_mul, h2n, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h_ne_zero_hyp_1938, core_arithmetic_prop_lem_3428]
    field_simp
  have h_step_hyp_21172 : z ≠ 0 := fun h => by rw [h, norm_zero] at matrix_linear_eq_lem_13028; exact zero_ne_one matrix_linear_eq_lem_13028
  have h_ne_zero_hyp_1932 : (Q j).coeff 1 * starRingEnd ℂ ((Q j).coeff 1) = (((A / 2) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', core_arithmetic_prop_lem_3428, Complex.ofReal_pow]
  have h_step_hyp_46996 : (Q j).coeff 1 * z = ((-(A / 2) : ℝ) : ℂ) := by
    calc (Q j).coeff 1 * z = -2 * ((Q j).coeff 1 * starRingEnd ℂ ((Q j).coeff 1)) / A := by
          rw [hz]; ring
      _ = -2 * (((A / 2) ^ 2 : ℝ) : ℂ) / A := by rw [h_ne_zero_hyp_1932]
      _ = ((-(A / 2) : ℝ) : ℂ) := by
          rw [div_eq_iff h_step_hyp_34548]
          push_cast
          ring
  have h_step_hyp_22504 : ∀ (x : ℝ) (m : ℕ), dominantPart β Q x m = ρ ^ m *
      ((A * x + -2 * c.re) * (1 - (l ^ m / z).re) + -2 * c.im * (l ^ m / z).im +
        (((Q i₀).coeff 0).re + 2 * c.re)) := by
    intro x m
    have e1 : (Q j).coeff 1 * l ^ m = ((Q j).coeff 1 * z) * (l ^ m / z) := by field_simp
    have e0 : (Q j).coeff 0 * l ^ m = ((Q j).coeff 0 * z) * (l ^ m / z) := by field_simp
    rw [h_eq_hyp_4326 x m, e1, e0, h_step_hyp_46996, ← hc, Complex.re_ofReal_mul, Complex.mul_re, ← h_step_hyp_60346]
    ring
  have hw : ∀ m : ℕ, ‖l ^ m / z‖ = 1 := fun m => by
    rw [norm_div, norm_pow, val_fld_1682, one_pow, matrix_linear_eq_lem_13028, div_one]
  have hstab : ¬(0 < ((Q i₀).coeff 0).re + 2 * c.re ∨
      (((Q i₀).coeff 0).re + 2 * c.re = 0 ∧ -2 * c.im = 0)) := by
    intro hg
    obtain ⟨X, hX⟩ := core_arithmetic_le_lem_2404 (C := -2 * c.re) h_ne_zero_hyp_1938 hg
    refine hst ⟨X, fun x hx m => ?_⟩
    have hw0 : l ^ m / z ≠ 0 := fun h => by
      have := hw m
      rw [h, norm_zero] at this
      exact zero_ne_one this
    have hcos := Complex.cos_arg hw0
    have h_mem_hyp_3698 := Complex.sin_arg (l ^ m / z)
    rw [hw m, div_one] at hcos h_mem_hyp_3698
    rw [h_step_hyp_22504 x m]
    refine mul_nonneg (pow_nonneg h_lt_hyp_184.le m) ?_
    have h1 := hX x hx (Complex.arg (l ^ m / z))
    rwa [hcos, h_mem_hyp_3698] at h1
  refine ⟨matrix_linear_eq_lem_13028, h_ne_zero_hyp_1938, ?_, h_step_hyp_22504⟩
  rcases lt_trichotomy (((Q i₀).coeff 0).re + 2 * c.re) 0 with hg | hg | hg
  · exact Or.inl hg
  · refine Or.inr ⟨hg, not_lt.mp fun h7 => ?_⟩
    rcases eq_or_ne (-2 * c.im) 0 with hB | hB
    · exact hstab (Or.inr ⟨hg, hB⟩)
    · exact polynomialRingsDef_1086 ⟨l, z, A, -2 * c.im, -2 * c.re, val_fld_1682, matrix_linear_eq_lem_13028, h_ne_zero_hyp_1938, abs_pos.mpr hB, h7,
        fun x m => by rw [h_step_hyp_22504 x m, hg, add_zero]⟩
  · exact absurd (Or.inl hg) hstab

end Arithmetic2.Roth.Positivity

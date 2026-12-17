import Proofs.Norm.ComplexNormLe2
import Proofs.Polynomial.PolyZmodComplexMem

noncomputable section

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 Polynomial

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}

theorem complex_ne_of_poly_lem (hinj : Function.Injective β)
    (hq : auxDef_11405 β)
    (aux_sym_446 : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    {i₀ j : Fin s} (hi₀ : β i₀ = (aux_sym_10675 β : ℂ))
    (h_step_3290 : (Q i₀).natDegree = dominantDegree_2 β Q) (hj : j ∈ dominantIndices_2 β)
    (aux_sym_1391 : β j ≠ (aux_sym_10675 β : ℂ)) (h_step_53498 : (Q j).natDegree = dominantDegree_2 β Q)
    (he : 1 ≤ dominantDegree_2 β Q) (hD : dominantCount_2 β Q = 6) :
    ∃ j', β j' = starRingEnd ℂ (β j) ∧ Q j' = (Q j).map (starRingEnd ℂ) ∧ j ≠ i₀ ∧ j' ≠ i₀ ∧
      j' ≠ j ∧ dominantIndices_2 β = {i₀, j, j'} ∧ dominantDegree_2 β Q = 1 := by
  classical
  obtain ⟨aux_sym_1561, -⟩ :=
    le_of_poly_complex_lem_4 hinj hq aux_sym_446 hi₀ h_step_3290 hj aux_sym_1391 h_step_53498
  have he1 : dominantDegree_2 β Q = 1 := by omega
  obtain ⟨j', h_step_35437, h_step_50398⟩ := aux_sym_446 j
  have hji : j ≠ i₀ := fun h => aux_sym_1391 (h ▸ hi₀)
  have h_step_11210 : j' ≠ i₀ := by
    intro h
    apply aux_sym_1391
    have h2 := congrArg (starRingEnd ℂ) (h_step_35437.symm.trans (congrArg β h))
    rw [Complex.conj_conj, hi₀, Complex.conj_ofReal] at h2
    exact h2
  have h_step_12506 : j' ≠ j := fun h =>
    complex_ne_lem_6 hinj hq hi₀ hj hji (by rw [← h_step_35437, h])
  have h_step_38586 : j' ∈ dominantIndices_2 β := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [h_step_35437, Complex.norm_conj]
    exact (Finset.mem_filter.1 hj).2
  have h_step_28766 := mem_of_complex_lem hi₀
  have h_step_13311 : (Q j').natDegree = (Q j).natDegree := by
    rw [h_step_50398, natDegree_map_eq_of_injective (starRingEnd ℂ).injective]
  have hsub : ({i₀, j, j'} : Finset (Fin s)) ⊆ dominantIndices_2 β := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    exacts [h_step_28766, hj, h_step_38586]
  have hsum : ∑ i ∈ ({i₀, j, j'} : Finset (Fin s)), ((Q i).natDegree + 1) = 6 := by
    rw [Finset.sum_insert (by simp [hji.symm, h_step_11210.symm]), Finset.sum_pair h_step_12506.symm, h_step_13311]
    omega
  have heq : dominantIndices_2 β = {i₀, j, j'} := by
    refine (Finset.Subset.antisymm hsub fun i hi => ?_).symm
    by_contra hiS
    have h1 : ∑ t ∈ insert i ({i₀, j, j'} : Finset (Fin s)), ((Q t).natDegree + 1) ≤
        dominantCount_2 β Q := Finset.sum_le_sum_of_subset (Finset.insert_subset hi hsub)
    rw [Finset.sum_insert hiS, hsum, hD] at h1
    omega
  exact ⟨j', h_step_35437, h_step_50398, hji, h_step_11210, h_step_12506, heq, he1⟩

theorem finset_sum_eq_of_complex_lem_3 {i₀ j j' : Fin s} (hji : j ≠ i₀) (h_step_11210 : j' ≠ i₀) (h_step_12506 : j' ≠ j)
    (T : Fin s → ℂ) (hT : T j' = starRingEnd ℂ (T j)) :
    (∑ i ∈ ({i₀, j, j'} : Finset (Fin s)), T i).re = (T i₀).re + 2 * (T j).re := by
  rw [Finset.sum_insert (by simp [hji.symm, h_step_11210.symm]), Finset.sum_pair h_step_12506.symm, hT,
    Complex.add_re, Complex.add_re, Complex.conj_re]
  ring

theorem coeff_eval_eq_of_poly_lem_9 {P : ℂ[X]} (hP : P.natDegree ≤ 1) (y : ℂ) :
    P.eval y = P.coeff 0 + P.coeff 1 * y := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one, zero_add]

theorem coeff_eq_of_poly_complex_lem_2 {i₀ j j' : Fin s} (hρ : aux_sym_10675 β ≠ 0)
    (hi₀ : β i₀ = (aux_sym_10675 β : ℂ)) (h_step_35437 : β j' = starRingEnd ℂ (β j))
    (h_step_50398 : Q j' = (Q j).map (starRingEnd ℂ)) (hji : j ≠ i₀) (h_step_11210 : j' ≠ i₀) (h_step_12506 : j' ≠ j)
    (hdom : dominantIndices_2 β = {i₀, j, j'}) (h₀ : (Q i₀).natDegree ≤ 1)
    (hj1 : (Q j).natDegree ≤ 1) (x : ℝ) (m : ℕ) :
    dominantPartInternal β Q x m = aux_sym_10675 β ^ m *
      (x * (((Q i₀).coeff 1).re + 2 * ((Q j).coeff 1 * (β j / aux_sym_10675 β) ^ m).re) +
        (((Q i₀).coeff 0).re + 2 * ((Q j).coeff 0 * (β j / aux_sym_10675 β) ^ m).re)) := by
  set ρ := aux_sym_10675 β with h_step_44124
  have h_step_43467 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  set l := β j / (ρ : ℂ) with hl
  have h_step_37761 : β j = (ρ : ℂ) * l := by rw [hl, mul_div_cancel₀ _ h_step_43467]
  have h_step_42424 : ((Q j).map (starRingEnd ℂ)).natDegree ≤ 1 := by
    rwa [natDegree_map_eq_of_injective (starRingEnd ℂ).injective]
  have h_step_43290 : (Q j').eval (x : ℂ) * β j' ^ m =
      starRingEnd ℂ ((Q j).eval (x : ℂ) * β j ^ m) := by
    rw [h_step_50398, h_step_35437, coeff_eval_eq_of_poly_lem_9 h_step_42424, coeff_eval_eq_of_poly_lem_9 hj1, coeff_map,
      coeff_map]
    simp only [map_mul, map_add, map_pow, Complex.conj_ofReal]
  unfold dominantPartInternal
  rw [hdom]
  refine (finset_sum_eq_of_complex_lem_3 hji h_step_11210 h_step_12506 (fun i => (Q i).eval (x : ℂ) * β i ^ m) h_step_43290).trans ?_
  simp only [hi₀, h_step_37761, coeff_eval_eq_of_poly_lem_9 h₀, coeff_eval_eq_of_poly_lem_9 hj1, mul_pow,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem coeff_eq_of_complex_lem_17 {i₀ j j' : Fin s} (hρ : aux_sym_10675 β ≠ 0)
    (hi₀ : β i₀ = (aux_sym_10675 β : ℂ)) (h_step_35437 : β j' = starRingEnd ℂ (β j))
    (h_step_50398 : Q j' = (Q j).map (starRingEnd ℂ)) (hji : j ≠ i₀) (h_step_11210 : j' ≠ i₀) (h_step_12506 : j' ≠ j)
    (hdom : dominantIndices_2 β = {i₀, j, j'}) (he1 : dominantDegree_2 β Q = 1) (m : ℕ) :
    dominantLeadInternal β Q m = aux_sym_10675 β ^ m *
      (((Q i₀).coeff 1).re + 2 * ((Q j).coeff 1 * (β j / aux_sym_10675 β) ^ m).re) := by
  set ρ := aux_sym_10675 β with h_step_44124
  have h_step_43467 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  set l := β j / (ρ : ℂ) with hl
  have h_step_37761 : β j = (ρ : ℂ) * l := by rw [hl, mul_div_cancel₀ _ h_step_43467]
  have h_step_43290 : (Q j').coeff 1 * β j' ^ m = starRingEnd ℂ ((Q j).coeff 1 * β j ^ m) := by
    rw [h_step_50398, h_step_35437, coeff_map, map_mul, map_pow]
  unfold dominantLeadInternal
  rw [hdom, he1]
  refine (finset_sum_eq_of_complex_lem_3 hji h_step_11210 h_step_12506 (fun i => (Q i).coeff 1 * β i ^ m) h_step_43290).trans ?_
  simp only [hi₀, h_step_37761, mul_pow, ← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem complex_norm_ne_zero_of_poly_lem_2 (hinj : Function.Injective β) (hq : auxDef_11405 β)
    (aux_sym_446 : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    {i₀ j : Fin s} (hi₀ : β i₀ = (aux_sym_10675 β : ℂ))
    (h_step_3290 : (Q i₀).natDegree = dominantDegree_2 β Q) (hj : j ∈ dominantIndices_2 β)
    (aux_sym_1391 : β j ≠ (aux_sym_10675 β : ℂ)) (h_step_53498 : (Q j).natDegree = dominantDegree_2 β Q)
    (he : 1 ≤ dominantDegree_2 β Q) (hD : dominantCount_2 β Q = 6)
    (aux_sym_9539 : ¬IsCriticalClassInternal 7 β Q) (hst : ¬IsStableClass2 β Q) (h_step_42921 : ¬IsOscillatingClass2 β Q) :
    ∃ j', β j' = starRingEnd ℂ (β j) ∧ Q j' = (Q j).map (starRingEnd ℂ) ∧
      Q i₀ = (Q i₀).map (starRingEnd ℂ) ∧ (Q j).coeff 1 ≠ 0 ∧
      ((Q i₀).coeff 1).re = 2 * ‖(Q j).coeff 1‖ ∧ ‖β j / aux_sym_10675 β‖ = 1 ∧
      (∀ n : ℕ, 0 < n → (β j / aux_sym_10675 β) ^ n ≠ 1) ∧
      ∀ (A : ℝ) (z c : ℂ), A = ((Q i₀).coeff 1).re →
        z = -2 * starRingEnd ℂ ((Q j).coeff 1) / A → c = (Q j).coeff 0 * z →
        ‖z‖ = 1 ∧ 0 < A ∧
        ((((Q i₀).coeff 0).re + 2 * c.re < 0) ∨
          (((Q i₀).coeff 0).re + 2 * c.re = 0 ∧ 7 * A ≤ |-2 * c.im|)) ∧
        ∀ (x : ℝ) (m : ℕ), dominantPartInternal β Q x m = aux_sym_10675 β ^ m *
          ((A * x + -2 * c.re) * (1 - ((β j / aux_sym_10675 β) ^ m / z).re) +
            -2 * c.im * ((β j / aux_sym_10675 β) ^ m / z).im +
              (((Q i₀).coeff 0).re + 2 * c.re)) := by
  classical
  obtain ⟨j', h_step_35437, h_step_50398, hji, h_step_11210, h_step_12506, hdom, he1⟩ :=
    complex_ne_of_poly_lem hinj hq aux_sym_446 hi₀ h_step_3290 hj aux_sym_1391 h_step_53498 he hD
  have h_step_22640 : aux_sym_10675 β ≠ 0 := fun h => hq.1 i₀ (by rw [hi₀, h, Complex.ofReal_zero])
  have h_step_4685 : 0 < aux_sym_10675 β := lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm h_step_22640)
  have h_step_24551 := coeff_eq_of_poly_complex_lem_2 h_step_22640 hi₀ h_step_35437 h_step_50398 hji h_step_11210 h_step_12506 hdom
    (h_step_3290.trans he1).le (h_step_53498.trans he1).le
  have hlead := coeff_eq_of_complex_lem_17 h_step_22640 hi₀ h_step_35437 h_step_50398 hji h_step_11210 h_step_12506 hdom he1
  set ρ := aux_sym_10675 β with h_step_44124
  set l := β j / (ρ : ℂ) with hl
  obtain ⟨i', h_step_11371, h_step_10134⟩ := aux_sym_446 i₀
  have hi' : i' = i₀ := hinj (by rw [h_step_11371, hi₀, Complex.conj_ofReal])
  have h_step_38824 : Q i₀ = (Q i₀).map (starRingEnd ℂ) := by rw [← h_step_10134, hi']
  have hb1 : (Q j).coeff 1 ≠ 0 := by
    have h_step_49126 : (Q j).natDegree = 1 := h_step_53498.trans he1
    have h_step_48992 : Q j ≠ 0 := fun h => by simp [h] at h_step_49126
    have h1 := leadingCoeff_ne_zero.mpr h_step_48992
    rwa [leadingCoeff, h_step_49126] at h1
  have aux_sym_2961 : ‖l‖ = 1 := by
    rw [hl, norm_div, (Finset.mem_filter.1 hj).2, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h_step_4685, div_self h_step_22640]
  have hlr : ∀ n : ℕ, 0 < n → l ^ n ≠ 1 := by
    intro n hn
    rw [hl, ← hi₀]
    exact hq.2 j i₀ hji n hn
  have hnl : ∀ m : ℕ, 0 ≤ ((Q i₀).coeff 1).re + 2 * ((Q j).coeff 1 * l ^ m).re := by
    intro m
    have h1 : 0 ≤ dominantLeadInternal β Q m := not_lt.mp fun h => h_step_42921 ⟨m, h⟩
    rw [hlead m] at h1
    exact (mul_nonneg_iff_of_pos_left (pow_pos h_step_4685 m)).mp h1
  have hA : ((Q i₀).coeff 1).re = 2 * ‖(Q j).coeff 1‖ := by
    refine le_antisymm ?_ (norm_le_of_complex_lem_10 aux_sym_2961 hlr hnl)
    by_contra hlt
    obtain ⟨X, hX⟩ := le_of_complex_norm_lem_18 (b₀ := (Q j).coeff 0)
      (a₀ := ((Q i₀).coeff 0).re) aux_sym_2961 (not_le.mp hlt)
    exact hst ⟨X, fun x hx m => by
      rw [h_step_24551 x m]
      exact mul_nonneg (pow_nonneg h_step_4685.le m) (hX x hx m)⟩
  refine ⟨j', h_step_35437, h_step_50398, h_step_38824, hb1, hA, aux_sym_2961, hlr, fun A z c h_step_53407 hz hc => ?_⟩
  have aux_sym_9715 : ‖(Q j).coeff 1‖ = A / 2 := by rw [h_step_53407, hA]; ring
  have h_step_51935 : 0 < A := by
    rw [h_step_53407, hA]
    exact mul_pos two_pos (norm_pos_iff.mpr hb1)
  have h_step_30459 : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h_step_51935.ne'
  have h2n : ‖(-2 : ℂ)‖ = 2 := by simp
  have aux_sym_10234 : ‖z‖ = 1 := by
    rw [hz, norm_div, norm_mul, h2n, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h_step_51935, aux_sym_9715]
    field_simp
  have h_step_18726 : z ≠ 0 := fun h => by rw [h, norm_zero] at aux_sym_10234; exact zero_ne_one aux_sym_10234
  have h_step_51704 : (Q j).coeff 1 * starRingEnd ℂ ((Q j).coeff 1) = (((A / 2) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', aux_sym_9715, Complex.ofReal_pow]
  have h_step_41520 : (Q j).coeff 1 * z = ((-(A / 2) : ℝ) : ℂ) := by
    calc (Q j).coeff 1 * z = -2 * ((Q j).coeff 1 * starRingEnd ℂ ((Q j).coeff 1)) / A := by
          rw [hz]; ring
      _ = -2 * (((A / 2) ^ 2 : ℝ) : ℂ) / A := by rw [h_step_51704]
      _ = ((-(A / 2) : ℝ) : ℂ) := by
          rw [div_eq_iff h_step_30459]
          push_cast
          ring
  have h_step_19888 : ∀ (x : ℝ) (m : ℕ), dominantPartInternal β Q x m = ρ ^ m *
      ((A * x + -2 * c.re) * (1 - (l ^ m / z).re) + -2 * c.im * (l ^ m / z).im +
        (((Q i₀).coeff 0).re + 2 * c.re)) := by
    intro x m
    have e1 : (Q j).coeff 1 * l ^ m = ((Q j).coeff 1 * z) * (l ^ m / z) := by field_simp
    have e0 : (Q j).coeff 0 * l ^ m = ((Q j).coeff 0 * z) * (l ^ m / z) := by field_simp
    rw [h_step_24551 x m, e1, e0, h_step_41520, ← hc, Complex.re_ofReal_mul, Complex.mul_re, ← h_step_53407]
    ring
  have hw : ∀ m : ℕ, ‖l ^ m / z‖ = 1 := fun m => by
    rw [norm_div, norm_pow, aux_sym_2961, one_pow, aux_sym_10234, div_one]
  have hstab : ¬(0 < ((Q i₀).coeff 0).re + 2 * c.re ∨
      (((Q i₀).coeff 0).re + 2 * c.re = 0 ∧ -2 * c.im = 0)) := by
    intro hg
    obtain ⟨X, hX⟩ := aux_le_lem_3626 (C := -2 * c.re) h_step_51935 hg
    refine hst ⟨X, fun x hx m => ?_⟩
    have hw0 : l ^ m / z ≠ 0 := fun h => by
      have := hw m
      rw [h, norm_zero] at this
      exact zero_ne_one this
    have hcos := Complex.cos_arg hw0
    have h_step_47494 := Complex.sin_arg (l ^ m / z)
    rw [hw m, div_one] at hcos h_step_47494
    rw [h_step_19888 x m]
    refine mul_nonneg (pow_nonneg h_step_4685.le m) ?_
    have h1 := hX x hx (Complex.arg (l ^ m / z))
    rwa [hcos, h_step_47494] at h1
  refine ⟨aux_sym_10234, h_step_51935, ?_, h_step_19888⟩
  rcases lt_trichotomy (((Q i₀).coeff 0).re + 2 * c.re) 0 with hg | hg | hg
  · exact Or.inl hg
  · refine Or.inr ⟨hg, not_lt.mp fun h7 => ?_⟩
    rcases eq_or_ne (-2 * c.im) 0 with hB | hB
    · exact hstab (Or.inr ⟨hg, hB⟩)
    · exact aux_sym_9539 ⟨l, z, A, -2 * c.im, -2 * c.re, aux_sym_2961, aux_sym_10234, h_step_51935, abs_pos.mpr hB, h7,
        fun x m => by rw [h_step_19888 x m, hg, add_zero]⟩
  · exact absurd (Or.inl hg) hstab

end aux_sym_5167.AuxNs191.AuxNs80

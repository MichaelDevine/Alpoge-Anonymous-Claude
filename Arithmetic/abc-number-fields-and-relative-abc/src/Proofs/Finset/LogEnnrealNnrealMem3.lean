import Proofs.Metric.CoprimeDistLog3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs124
open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_10020

variable {A : aux_sym_279} (d : AuxNs273 A) {k : ℕ} (E : AuxNs3693 A k)

theorem finset_sum_mem_lem_7 (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), d.deg (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.deg (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range] at he
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro e _
    show ((R : ℤ) - ((R : ℤ) - e)).toNat = e
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    show (R : ℤ) - ((((R : ℤ) - i).toNat : ℕ) : ℤ) = i
    omega
  · intro e _
    push_cast
    rfl

theorem log_sum_le_of_finset_lem_4 (h₀ : E.aux_sym_10349 (0, 1)) (s : Finset Nat.Primes) (e : ℕ) :
    ∑ ℓ ∈ s, A.aux_sym_9836 ℓ (AuxNs4651.ev 0 (e + 1)) (E.aux_decl_973 (e + 1)) * Real.log ℓ ≤
      d.deg (E.aux_decl_973 e) - d.deg (E.aux_decl_973 (e + 1)) + d.deg ((E.aux_sym_347 (0, 1)).step ((E.aux_sym_5734 : ℝ) - e)) +
        4 * aux_sym_9945 (2 * e + 2) := by
  have word := aux_lem_26930 E.toAuxStruct29 E.fin
  have part : ∑ ℓ ∈ s, Real.log ℓ * A.aux_sym_9836 ℓ (AuxNs4651.ev 0 (e + 1)) (E.aux_decl_973 (e + 1)) ≤
      A.aux_sym_358 (AuxNs4651.ev 0 (e + 1)) (E.aux_decl_973 (e + 1)) :=
    (log_of_matrix_lem (d.summable (AuxNs4651.ev 0 (e + 1)) _ (word (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hq : aux_sym_154 (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [aux_sym_154]
  have im : aux_sym_4418 (AuxNs4651.ev 0 (e + 1)) (E.aux_decl_973 (e + 1)) = (E.aux_sym_347 (0, 1)).step ((E.aux_sym_5734 : ℝ) - e) := by
    have h := AuxNs4796.aux_eq_lem_13550 (p := (0, 1)) E (by rw [hq]; exact h₀) e
    rw [hq] at h
    exact h
  have h₁ := AuxNs4651.aux_le_lem_1987 d (word (e + 1))
  have h₂ := AuxNs4651.aux_le_lem_1738 d (word e)
  have h₄ : aux_sym_9945 (e + 1 + 1) ≤ aux_sym_9945 (2 * e + 2) := aux_lem_27594 (by omega)
  have h₅ : aux_sym_9945 (2 * e + 1) ≤ aux_sym_9945 (2 * e + 2) := aux_lem_27594 (by omega)
  rw [AuxNs273.aux_sym_10069, AuxNs4651.aux_eq_lem_15685 E h₀, im] at h₁
  simp only [mul_comm _ (Real.log _)]
  linarith

theorem aux_lem_13909 : AuxNs335 := by
  intro A d k E h₀ s
  have word := aux_lem_26930 E.toAuxStruct29 E.fin
  have hq : aux_sym_154 (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [aux_sym_154]
  have aux_sym_5829 : aux_sym_10033.AuxNs2652 (E.aux_sym_347 (0, 1)) E.aux_sym_5734 := by
    have h := AuxNs4796.aux_lem_3719 (p := (0, 1)) E (by rw [hq]; exact h₀)
    rw [hq] at h
    exact h
  have hD := d.finset_sum_eq_lem_72 (AuxNs3.triv A) (aux_lem_29929 E.toAuxStruct29 E.fin (0, 1)) aux_sym_5829
  simp only [d.aux_eq_lem_2290, d.aux_eq_lem_12969] at hD
  have lhs : ∑ ℓ ∈ s, AuxNs4651.aux_decl_515 E ℓ * Real.log ℓ =
      ∑ e ∈ Finset.range (2 * E.aux_sym_5734), ∑ ℓ ∈ s,
          A.aux_sym_9836 ℓ (AuxNs4651.ev 0 (e + 1)) (E.aux_decl_973 (e + 1)) * Real.log ℓ := by
    simp only [AuxNs4651.aux_decl_515, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.aux_sym_3481 (E.fin v)
  unfold aux_sym_953
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.aux_sym_5734 with hR | hR
  · have h_step_23817 : d.D (E.aux_sym_347 (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [h_step_23817, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.aux_sym_5734),
        ∑ ℓ ∈ s, A.aux_sym_9836 ℓ (AuxNs4651.ev 0 (e + 1)) (E.aux_decl_973 (e + 1)) * Real.log ℓ ≤
          (d.deg (E.aux_decl_973 e) - d.deg (E.aux_decl_973 (e + 1))) + d.deg ((E.aux_sym_347 (0, 1)).step ((E.aux_sym_5734 : ℝ) - e)) +
            4 * aux_sym_9945 (4 * E.aux_sym_5734) := fun e he => by
      have step := log_sum_le_of_finset_lem_4 d E h₀ s e
      have aux_sym_2476 : aux_sym_9945 (2 * e + 2) ≤ aux_sym_9945 (4 * E.aux_sym_5734) :=
          aux_lem_27594 (by have := Finset.mem_range.1 he; omega)
      linarith
    have aux_sym_749 : ∑ e ∈ Finset.range (2 * E.aux_sym_5734), (d.deg (E.aux_decl_973 e) - d.deg (E.aux_decl_973 (e + 1))) =
        d.deg (E.aux_decl_973 0) - d.deg (E.aux_decl_973 (2 * E.aux_sym_5734)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.aux_sym_5734), d.deg ((E.aux_sym_347 (0, 1)).step ((E.aux_sym_5734 : ℝ) - e)) =
        -d.D (E.aux_sym_347 (0, 1)) := by
      rw [finset_sum_mem_lem_7, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, aux_sym_749, steps, Finset.sum_const,
        Finset.card_range,
      nsmul_eq_mul] at sum
    push_cast at sum
    have aux_sym_9676 := AuxNs6798.log_sum_le_of_finset_lem_21 E d hR (e := 2 * E.aux_sym_5734) (by omega) ∅
    simp only [Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at aux_sym_9676
    have top := d.nonpos _ (word 0)
    have aux_sym_2476 := AuxNs4651.aux_le_lem_7763 hR (AuxNs4651.aux_sym_6723 E hR)
    linarith

end aux_sym_5167.E.AuxNs124

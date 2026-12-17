import Proofs.NumberField.NumberFieldPlaceValuation19

section

noncomputable section

namespace aux_sym_4781.AuxNs2209

open NumberField Module

private theorem prod_eq_of_number_field_place_lem {F : Type} [Field F] [NumberField F]
    (w : FinitePlace F) (q : ℕ) (hq : ∀ q' : ℕ, q'.Prime → q' ≠ q → w (q' : F) = 1)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (k : ℕ → ℕ) :
    w ((∏ p ∈ P, p ^ k p : ℕ) : F) = if q ∈ P then w (q : F) ^ k q else 1 := by
  simp_rw [Nat.cast_prod, map_prod, Nat.cast_pow, map_pow]
  split_ifs with h
  · refine Finset.prod_eq_single_of_mem q h fun p hp aux_sym_8036 => ?_
    rw [hq p (hP p hp) aux_sym_8036, one_pow]
  · refine Finset.prod_eq_one fun p hp => ?_
    rw [hq p (hP p hp) (fun e => h (e ▸ hp)), one_pow]

private theorem log_sum_le_of_number_field_lem_11 (F : Type) [Field F] [NumberField F] (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hd : ∀ p ∈ P, (p : ℤ) ∣ discr F) :
    ∑ p ∈ P, Real.log p ≤ Real.log |(discr F : ℝ)| := by
  have hdvd : (∏ p ∈ P, p) ∣ (discr F).natAbs := Finset.prod_primes_dvd _
    (fun p hp => (hP p hp).prime) fun p hp => Int.natCast_dvd.1 (hd p hp)
  have hle : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ ((discr F).natAbs : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero F)) hdvd
  rw [← Real.log_prod fun p hp => by exact_mod_cast (hP p hp).ne_zero, ← Int.cast_abs,
    ← Nat.cast_natAbs, ← Nat.cast_prod]
  exact Real.log_le_log (by exact_mod_cast Finset.prod_pos fun p hp => (hP p hp).pos) hle

theorem place_finrank_ne_zero_of_number_field_lem (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ)
    (A : ℕ) (hA : 0 < A) (hfin : (Function.support n).Finite)
    (hn : ∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) :
    ∃ (u : ℕ) (S : Finset (FinitePlace F)), u ≠ 0 ∧ Real.log u ≤ 2 * ∑ᶠ w, n w ∧
      (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
      (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
        n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
      ∑ w ∈ S, -Real.log (w (u : F)) ≤
        finrank ℚ F * (2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)|) := by
  obtain ⟨q, hq, hsum⟩ := place_finrank_ne_zero_of_number_field_lem_7 F
  classical
  have h_step_37854 : (0 : ℝ) < A := by exact_mod_cast hA
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  set T := hfin.toFinset with hT
  have aux_sym_5924 : ∀ w, w ∈ T ↔ n w ≠ 0 := fun w => by simp [hT]
  have aux_sym_5010 : ∀ w : FinitePlace F, (1 : ℝ) < q w := fun w => by exact_mod_cast (hq w).1.one_lt
  have h_step_13297 : ∀ w : FinitePlace F,
      Real.log (q w) ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    fun w => Real.log_le_log (by linarith [aux_sym_5010 w]) (by exact_mod_cast (hq w).2.1)
  have hnn : ∀ w, 0 ≤ n w := fun w =>
    (hn w).elim (fun h => h.ge) fun h => (Real.log_pos (aux_sym_5010 w)).le.trans ((h_step_13297 w).trans h)
  have h_step_31351 : ∀ w ∈ T, Real.log (q w) ≤ n w := fun w hw =>
    (hn w).elim (fun h => absurd h ((aux_sym_5924 w).1 hw)) fun h => (h_step_13297 w).trans h
  set Q := T.image q
  have hQp : ∀ p ∈ Q, p.Prime := by
    intro p hp
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hp
    exact (hq w).1
  have h_step_4637 : ∀ p ∈ Q, 0 < Real.log p := fun p hp =>
    Real.log_pos (by exact_mod_cast (hQp p hp).one_lt)
  let aux_sym_8639 : ℕ → ℝ := fun p => ∑ w ∈ T with q w = p, n w
  have h_step_26733 : ∀ p, 0 ≤ aux_sym_8639 p := fun p => Finset.sum_nonneg fun w _ => hnn w
  have h_step_24377 : ∀ w ∈ T, n w ≤ aux_sym_8639 (q w) := fun w hw =>
    Finset.single_le_sum (f := n) (fun w _ => hnn w) (Finset.mem_filter.2 ⟨hw, rfl⟩)
  have h_step_33816 : ∑ᶠ w, n w = ∑ p ∈ Q, aux_sym_8639 p := by
    rw [finsum_eq_sum n hfin, ← hT]
    exact (Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem q hw) n).symm
  have h_step_42729 : ∀ p ∈ Q, Real.log p ≤ aux_sym_8639 p := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hp
    exact (h_step_31351 w hw).trans (h_step_24377 w hw)
  let aux_sym_6848 : ℕ → Prop := fun p => (p : ℤ) ∣ discr F ∨ A * Real.log p < aux_sym_8639 p
  let k : ℕ → ℕ := fun p => if aux_sym_6848 p then ⌊aux_sym_8639 p / (A * Real.log p)⌋₊ + 1 else 1
  have h_step_17142 : ∀ p, k p ≠ 0 := fun p => by
    simp only [k]
    split_ifs <;> omega
  have h_step_48542 : ∀ p ∈ Q, aux_sym_6848 p → (k p : ℝ) * Real.log p ≤ aux_sym_8639 p / A + Real.log p := by
    intro p hp hc
    have hl := h_step_4637 p hp
    have hx : (⌊aux_sym_8639 p / (A * Real.log p)⌋₊ : ℝ) ≤ aux_sym_8639 p / (A * Real.log p) :=
      Nat.floor_le (div_nonneg (h_step_26733 p) (mul_pos h_step_37854 hl).le)
    simp only [k, ite_eq_left hc]
    push_cast
    calc ((⌊aux_sym_8639 p / (A * Real.log p)⌋₊ : ℝ) + 1) * Real.log p
        ≤ (aux_sym_8639 p / (A * Real.log p) + 1) * Real.log p := by gcongr
      _ = aux_sym_8639 p / A + Real.log p := by field_simp
  have aux_sym_969 : ∀ p ∈ Q, (k p : ℝ) * Real.log p ≤ 2 * aux_sym_8639 p := by
    intro p hp
    by_cases hc : aux_sym_6848 p
    · linarith [h_step_48542 p hp hc, div_le_self (h_step_26733 p) hA1, h_step_42729 p hp]
    · simp only [k, ite_eq_right hc]
      push_cast
      linarith [h_step_42729 p hp, h_step_26733 p]
  set aux_sym_10966 := Q.filter aux_sym_6848
  have h_step_35597 : ∀ p ∈ aux_sym_10966, p.Prime := fun p hp => hQp p (Finset.mem_filter.1 hp).1
  have aux_sym_1515 := fun w => prod_eq_of_number_field_place_lem (F := F) w (q w) (hq w).2.2.2.1
  refine ⟨∏ p ∈ Q, p ^ k p, T.filter (fun w => aux_sym_6848 (q w)), ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hQp p hp).ne_zero
  · rw [h_step_33816, Nat.cast_prod, Finset.mul_sum,
      Real.log_prod fun p hp => by exact_mod_cast pow_ne_zero _ (hQp p hp).ne_zero]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Nat.cast_pow, Real.log_pow]
    exact aux_sym_969 p hp
  · intro w hw
    obtain ⟨h_step_41654, hc⟩ := Finset.mem_filter.1 hw
    rw [aux_sym_1515 w Q hQp k, ite_eq_left (Finset.mem_image_of_mem q h_step_41654)]
    have h0 : 0 < w (q w : F) := FinitePlace.pos_iff.2 (by exact_mod_cast (hq w).1.ne_zero)
    have h1 : w (q w : F) < 1 := (hq w).2.2.1.trans_lt (inv_lt_one_of_one_lt₀ (aux_sym_5010 w))
    refine ⟨pow_lt_one₀ h0.le h1 (h_step_17142 (q w)), ?_⟩
    have aux_sym_1561 : Real.log (q w) ≤ -Real.log (w (q w : F)) := by
      have := Real.log_le_log h0 (hq w).2.2.1
      rw [Real.log_inv] at this
      linarith
    have hlt : aux_sym_8639 (q w) < A * (k (q w) * Real.log (q w)) := by
      have := Nat.lt_floor_add_one (aux_sym_8639 (q w) / (A * Real.log (q w)))
      rw [div_lt_iff₀ (mul_pos h_step_37854 (Real.log_pos (aux_sym_5010 w)))] at this
      simp only [k, ite_eq_left hc]
      push_cast
      linarith
    rw [Real.log_pow, neg_mul_eq_mul_neg]
    calc n w ≤ aux_sym_8639 (q w) := h_step_24377 w h_step_41654
      _ ≤ A * (k (q w) * Real.log (q w)) := hlt.le
      _ ≤ A * (k (q w) * -Real.log (w (q w : F))) := by gcongr
  · intro w hw
    refine or_iff_not_imp_left.2 fun h0 => ?_
    have h_step_41654 : w ∈ T := (aux_sym_5924 w).2 h0
    have hc : ¬ aux_sym_6848 (q w) := fun hc => hw (Finset.mem_filter.2 ⟨h_step_41654, hc⟩)
    have hk : k (q w) = 1 := by simp only [k, ite_eq_right hc]
    simp only [aux_sym_6848, not_or, not_lt] at hc
    rw [aux_sym_1515 w Q hQp k, ite_eq_left (Finset.mem_image_of_mem q h_step_41654), hk, pow_one]
    exact ⟨(hq w).2.2.2.2 hc.1,
      (h_step_24377 w h_step_41654).trans (hc.2.trans (mul_le_mul_of_nonneg_left (h_step_13297 w) h_step_37854.le))⟩
  ·
    have hm0 : (∏ p ∈ aux_sym_10966, p ^ k p) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (h_step_35597 p hp).ne_zero
    have heq : ∀ w ∈ T.filter (fun w => aux_sym_6848 (q w)),
        w ((∏ p ∈ Q, p ^ k p : ℕ) : F) = w ((∏ p ∈ aux_sym_10966, p ^ k p : ℕ) : F) := by
      intro w hw
      obtain ⟨h_step_41654, hc⟩ := Finset.mem_filter.1 hw
      rw [aux_sym_1515 w Q hQp k, aux_sym_1515 w aux_sym_10966 h_step_35597 k, ite_eq_left (Finset.mem_image_of_mem q h_step_41654),
        ite_eq_left (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem q h_step_41654, hc⟩)]
    rw [Finset.sum_congr rfl fun w hw => congrArg (fun x => -Real.log x) (heq w hw)]
    refine (hsum _ _ hm0).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [Nat.cast_prod,
      Real.log_prod fun p hp => by exact_mod_cast pow_ne_zero _ (h_step_35597 p hp).ne_zero]
    simp_rw [Nat.cast_pow, Real.log_pow]
    have hdisc := log_sum_le_of_number_field_lem_11 F (aux_sym_10966.filter fun p : ℕ => (p : ℤ) ∣ discr F)
      (fun p hp => h_step_35597 p (Finset.mem_filter.1 hp).1) fun p hp => (Finset.mem_filter.1 hp).2
    have h_step_12352 : ∑ p ∈ aux_sym_10966 with ¬ ((p : ℕ) : ℤ) ∣ discr F, Real.log p ≤ ∑ p ∈ Q, aux_sym_8639 p / A :=
      calc _ ≤ ∑ p ∈ aux_sym_10966 with ¬ ((p : ℕ) : ℤ) ∣ discr F, aux_sym_8639 p / A := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨hpc, hnd⟩ := Finset.mem_filter.1 hp
            rw [le_div_iff₀ h_step_37854]
            linarith [((Finset.mem_filter.1 hpc).2).resolve_left hnd]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
            fun p _ _ => div_nonneg (h_step_26733 p) h_step_37854.le
    have h_step_36781 : ∑ p ∈ aux_sym_10966, aux_sym_8639 p / A ≤ ∑ p ∈ Q, aux_sym_8639 p / A :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun p _ _ => div_nonneg (h_step_26733 p) h_step_37854.le
    have h_step_31429 : ∑ p ∈ Q, aux_sym_8639 p / A = (∑ᶠ w, n w) / A := by rw [h_step_33816, Finset.sum_div]
    calc ∑ p ∈ aux_sym_10966, (k p : ℝ) * Real.log p ≤ ∑ p ∈ aux_sym_10966, (aux_sym_8639 p / A + Real.log p) :=
          Finset.sum_le_sum fun p hp =>
            h_step_48542 p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
      _ = ∑ p ∈ aux_sym_10966, aux_sym_8639 p / A + (∑ p ∈ aux_sym_10966 with ((p : ℕ) : ℤ) ∣ discr F, Real.log p +
            ∑ p ∈ aux_sym_10966 with ¬ ((p : ℕ) : ℤ) ∣ discr F, Real.log p) := by
          rw [Finset.sum_add_distrib, Finset.sum_filter_add_sum_filter_not]
      _ ≤ 2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)| := by
          rw [mul_div_assoc]
          linarith

end aux_sym_4781.AuxNs2209

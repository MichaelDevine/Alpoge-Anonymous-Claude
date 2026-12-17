import Proofs.Scheme.IntegralSchemeIntermediateField

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_3661

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs9 Polynomial
open AuxNs2369 (integralRingHomComplexDef schemeAlgHomDef AuxNs3650 numberFieldMvpolyCoeffDef)
open scoped Classical

theorem complex_norm_le_of_poly_lem_3 (p : ℂ[X]) (c : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) (j : ℕ) :
    ‖(taylor c p).coeff j‖ * ρ ^ j ≤ aux_sym_3533 (fun z : ℂ => ‖z‖) p c ρ := by
  show ‖(taylor c p).coeff j‖ * ρ ^ j ≤ ⨆ k, ‖(taylor c p).coeff k‖ * ρ ^ k
  refine le_ciSup (f := fun k => ‖(taylor c p).coeff k‖ * ρ ^ k) ?_ j
  refine ⟨∑ k ∈ Finset.range ((taylor c p).natDegree + 1), ‖(taylor c p).coeff k‖ * ρ ^ k, ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : k ≤ (taylor c p).natDegree
  · exact Finset.single_le_sum (f := fun k => ‖(taylor c p).coeff k‖ * ρ ^ k)
      (fun k _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  · simp only [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hk), norm_zero, zero_mul]
    exact Finset.sum_nonneg fun k _ => by positivity

theorem card_prod_le_of_finset_lem {ι : Type*} (S : Finset ι) (d : ι → ℝ) {d0 ρ : ℝ} (aux_sym_6653 : 0 < d0)
    (hρ : 0 ≤ ρ) (hP : ∀ l ∈ S, d l ≤ ρ → d l ≤ d0) (h_step_38524 : ∀ l ∈ S, ¬ d l ≤ ρ → d0 ≤ d l) :
    (∏ l ∈ S, max d0 (d l)) * (ρ / d0) ^ (S.filter fun l => d l ≤ ρ).card ≤
      ∏ l ∈ S, max ρ (d l) := by
  rw [← Finset.prod_const, Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro l _
    have h0 : 0 ≤ max d0 (d l) := le_max_of_le_left aux_sym_6653.le
    split_ifs
    · exact mul_nonneg h0 (div_nonneg hρ aux_sym_6653.le)
    · rw [mul_one]; exact h0
  · intro l hl
    split_ifs with h
    · rw [max_eq_left (hP l hl h), mul_div_cancel₀ _ aux_sym_6653.ne']
      exact le_max_left _ _
    · rw [mul_one, max_eq_right (h_step_38524 l hl h)]
      exact le_max_right _ _

theorem prod_le_of_finset_card_lem_2 {ι : Type*} (S : Finset ι) (d : ι → ℝ) (m j : ℕ) {c A r R ρ : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hd : ∀ l ∈ S, r ≤ d l ∧ d l ≤ R) (hρ : 0 < ρ) (hA : 0 ≤ A)
    (hc : 0 ≤ c) (hj : 1 ≤ j) (h_step_47315 : j ≤ (S.card - 1) * m)
    (h_step_46992 : ∀ aux_sym_7933 ∈ S, c * d aux_sym_7933 ^ j ≤ A * (∏ l ∈ S, max (d aux_sym_7933) (d l)) ^ m) :
    c * ρ ^ j ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m * min 1 (min (ρ / r) (R / ρ)) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, (S.filter fun l => d l ≤ ρ).card = n := ⟨_, rfl⟩
  have hPi : 0 ≤ (∏ l ∈ S, max ρ (d l)) ^ m :=
    pow_nonneg (Finset.prod_nonneg fun l _ => le_max_of_le_left hρ.le) m
  have core : ∀ aux_sym_7933 ∈ S, (∀ l ∈ S, d l ≤ ρ → d l ≤ d aux_sym_7933) → (∀ l ∈ S, ¬ d l ≤ ρ → d aux_sym_7933 ≤ d l) →
      c * d aux_sym_7933 ^ j * (ρ / d aux_sym_7933) ^ (m * n) ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m := by
    intro aux_sym_7933 h_step_17229 hP h_step_38524
    have aux_sym_6653 : 0 < d aux_sym_7933 := hr.trans_le (hd aux_sym_7933 h_step_17229).1
    have key := card_prod_le_of_finset_lem S d aux_sym_6653 hρ.le hP h_step_38524
    rw [hn] at key
    have h1 : 0 ≤ (ρ / d aux_sym_7933) ^ (m * n) := by positivity
    calc c * d aux_sym_7933 ^ j * (ρ / d aux_sym_7933) ^ (m * n)
        ≤ A * (∏ l ∈ S, max (d aux_sym_7933) (d l)) ^ m * (ρ / d aux_sym_7933) ^ (m * n) :=
          mul_le_mul_of_nonneg_right (h_step_46992 aux_sym_7933 h_step_17229) h1
      _ = A * ((∏ l ∈ S, max (d aux_sym_7933) (d l)) * (ρ / d aux_sym_7933) ^ n) ^ m := by
          rw [mul_pow, ← pow_mul, mul_comm n m, mul_assoc]
      _ ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m := by
          apply mul_le_mul_of_nonneg_left _ hA
          apply pow_le_pow_left₀ _ key
          exact mul_nonneg (Finset.prod_nonneg fun l _ => le_max_of_le_left aux_sym_6653.le)
            (by positivity)
  have hsplit : ∀ aux_sym_7933 : ι, d aux_sym_7933 ≠ 0 → ρ ^ j = d aux_sym_7933 ^ j * (ρ / d aux_sym_7933) ^ j := fun aux_sym_7933 h => by
    rw [← mul_pow, mul_div_cancel₀ _ h]
  have hcard : 1 ≤ (S.card - 1) * m := hj.trans h_step_47315
  have h_step_25307 : m * n ≤ j → ∃ l ∈ S, ρ < d l := by
    intro h
    by_contra hno
    have h_step_37749 : ∀ l ∈ S, d l ≤ ρ := fun l hl => not_lt.1 fun h' => hno ⟨l, hl, h'⟩
    have aux_sym_3246 : (S.filter fun l => d l ≤ ρ) = S := Finset.filter_true_of_mem h_step_37749
    rw [aux_sym_3246] at hn
    have hk : S.card - 1 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hcard; omega
    have hk' : S.card = (S.card - 1) + 1 := by omega
    rw [← hn, hk'] at h
    have h2 := h.trans h_step_47315
    nlinarith
  rcases lt_or_ge (m * n) j with hlt | aux_sym_1561
  ·
    obtain ⟨l1, aux_sym_2961, h_step_42435⟩ := h_step_25307 hlt.le
    have hG : (S.filter fun l => ρ < d l).Nonempty := ⟨l1, Finset.mem_filter.2 ⟨aux_sym_2961, h_step_42435⟩⟩
    obtain ⟨aux_sym_7933, h_step_50316, aux_sym_2099⟩ := Finset.exists_min_image _ d hG
    rw [Finset.mem_filter] at h_step_50316
    have aux_sym_6653 : 0 < d aux_sym_7933 := hρ.trans h_step_50316.2
    have hc0 := core aux_sym_7933 h_step_50316.1 (fun l _ h => h.trans h_step_50316.2.le)
      (fun l hl h => aux_sym_2099 l (Finset.mem_filter.2 ⟨hl, not_le.1 h⟩))
    have aux_sym_9449 : 0 ≤ ρ / d aux_sym_7933 := by positivity
    have aux_sym_799 : ρ / d aux_sym_7933 ≤ 1 := div_le_one_of_le₀ h_step_50316.2.le aux_sym_6653.le
    have hR := (hd aux_sym_7933 h_step_50316.1).2
    have hM : ρ / d aux_sym_7933 ≤ min 1 (min (ρ / r) (R / ρ)) :=
      le_min aux_sym_799 (le_min (div_le_div_of_nonneg_left hρ.le hr (hd aux_sym_7933 h_step_50316.1).1)
        ((div_le_div_iff₀ aux_sym_6653 hρ).2 (by nlinarith [h_step_50316.2, hR, hρ, aux_sym_6653])))
    calc c * ρ ^ j = c * d aux_sym_7933 ^ j * (ρ / d aux_sym_7933) ^ j := by rw [hsplit aux_sym_7933 aux_sym_6653.ne', mul_assoc]
      _ ≤ c * d aux_sym_7933 ^ j * ((ρ / d aux_sym_7933) ^ (m * n) * (ρ / d aux_sym_7933)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← pow_succ]
          exact pow_le_pow_of_le_one aux_sym_9449 aux_sym_799 hlt
      _ = c * d aux_sym_7933 ^ j * (ρ / d aux_sym_7933) ^ (m * n) * (ρ / d aux_sym_7933) := by ring
      _ ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m * (ρ / d aux_sym_7933) := mul_le_mul_of_nonneg_right hc0 aux_sym_9449
      _ ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m * min 1 (min (ρ /          r) (R / ρ)) :=
          mul_le_mul_of_nonneg_left hM (mul_nonneg hA hPi)
  ·
    have h_step_52576 : (S.filter fun l => d l ≤ ρ).Nonempty := by
      rw [← Finset.card_pos, hn]
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0, mul_zero] at aux_sym_1561; omega
      · exact h0
    obtain ⟨aux_sym_7933, h_step_25735, hmax⟩ := Finset.exists_max_image _ d h_step_52576
    have h_step_17229 := Finset.mem_filter.1 h_step_25735
    have aux_sym_6653 : 0 < d aux_sym_7933 := hr.trans_le (hd aux_sym_7933 h_step_17229.1).1
    have hc0 := core aux_sym_7933 h_step_17229.1 (fun l hl h => hmax l (Finset.mem_filter.2 ⟨hl, h⟩))
      (fun l _ h => h_step_17229.2.trans (le_of_not_ge h))
    have aux_sym_799 : 1 ≤ ρ / d aux_sym_7933 := (one_le_div₀ aux_sym_6653).2 h_step_17229.2
    have hrd := (hd aux_sym_7933 h_step_17229.1).1
    rcases eq_or_lt_of_le aux_sym_1561 with heq | hgt
    ·
      obtain ⟨l1, aux_sym_2961, h_step_42435⟩ := h_step_25307 heq.ge
      have hM : min 1 (min (ρ / r) (R / ρ)) = 1 :=
        min_eq_left (le_min ((one_le_div₀ hr).2 (hrd.trans h_step_17229.2))
          ((one_le_div₀ hρ).2 (h_step_42435.le.trans (hd l1 aux_sym_2961).2)))
      calc c * ρ ^ j = c * d aux_sym_7933 ^ j * (ρ / d aux_sym_7933) ^ (m * n) := by
            rw [hsplit aux_sym_7933 aux_sym_6653.ne', mul_assoc, heq]
        _ ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m := hc0
        _ = A * (∏ l ∈ S, max ρ (d l)) ^ m * min 1 (min (ρ / r) (R / ρ)) := by
            rw [hM, mul_one]
    ·
      have hM : d aux_sym_7933 / ρ ≤ min 1 (min (ρ / r) (R / ρ)) :=
        le_min (div_le_one_of_le₀ h_step_17229.2 hρ.le)
          (le_min ((div_le_div_iff₀ hρ hr).2 (by nlinarith [h_step_17229.2, hrd, hr, hρ]))
            (div_le_div_of_nonneg_right (hd aux_sym_7933 h_step_17229.1).2 hρ.le))
      have aux_sym_9449 : 0 < ρ / d aux_sym_7933 := by positivity
      have h2 : c * ρ ^ j * (ρ / d aux_sym_7933) ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m := by
        calc c * ρ ^ j * (ρ / d aux_sym_7933) = c * d aux_sym_7933 ^ j * (ρ / d aux_sym_7933) ^ (j + 1) := by
              rw [hsplit aux_sym_7933 aux_sym_6653.ne', pow_succ]; ring
          _ ≤ c * d aux_sym_7933 ^ j * (ρ / d aux_sym_7933) ^ (m * n) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_799 hgt) (by positivity)
          _ ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m := hc0
      have h3 : c * ρ ^ j ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m * (d aux_sym_7933 / ρ) := by
        rw [← inv_div, ← div_eq_mul_inv, le_div_iff₀ aux_sym_9449]
        exact h2
      exact h3.trans (mul_le_mul_of_nonneg_left hM (mul_nonneg hA hPi))

theorem aux_lem_7310 : auxDef_13464 := by
  intro s m b p A r R T i hs hm h_step_35244 aux_sym_8921 hpi h_step_46992 h_step_42453
  have hr : 0 < r := h_step_35244.1
  obtain ⟨aux_sym_3336, hj0⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) i
  have hd : ∀ l ∈ Finset.univ.erase i, r ≤ ‖b i - b l‖ ∧ ‖b i - b l‖ ≤ R :=
    fun l hl => h_step_35244.2 i l (Finset.ne_of_mem_erase hl)
  have h_step_45700 : aux_sym_3336 ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hj0, Finset.mem_univ _⟩
  have hrR : r ≤ R := (hd aux_sym_3336 h_step_45700).1.trans (hd aux_sym_3336 h_step_45700).2
  have h_step_30591 : ∀ aux_sym_7933 ∈ Finset.univ.erase i, ∀ k : ℕ,
      ‖(taylor (b i) p).coeff k‖ * ‖b i - b aux_sym_7933‖ ^ k ≤
        A * (∏ l ∈ Finset.univ.erase i, max ‖b i - b aux_sym_7933‖ ‖b i - b l‖) ^ m := by
    intro aux_sym_7933 h_step_17229 k
    have h := h_step_46992 i aux_sym_7933 (Finset.ne_of_mem_erase h_step_17229)
    simp only [one_mul] at h
    exact (complex_norm_le_of_poly_lem_3 p (b i) (norm_nonneg _) k).trans h
  have hA : 0 ≤ A := by
    have h := h_step_30591 aux_sym_3336 h_step_45700 0
    have hP : 0 < (∏ l ∈ Finset.univ.erase i, max ‖b i - b aux_sym_3336‖ ‖b i - b l‖) ^ m :=
      pow_pos (Finset.prod_pos fun l _ => lt_max_of_lt_left (hr.trans_le (hd aux_sym_3336 h_step_45700).1)) m
    by_contra hneg
    have h2 := mul_neg_of_neg_of_pos (not_le.1 hneg) hP
    have h3 : 0 ≤ ‖(taylor (b i) p).coeff 0‖ * ‖b i - b aux_sym_3336‖ ^ 0 := by positivity
    linarith
  have h_step_11016 : 0 ≤ min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖)) :=
    le_min zero_le_one (le_min (by positivity) (div_nonneg (hr.le.trans hrR) (norm_nonneg _)))
  have aux_sym_8200 : (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m ≤
      2 ^ (s * m) * (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m := by
    have h1 : ∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖ ≤
        ∏ l ∈ Finset.univ.erase i, (2 * ‖T - b l‖) := by
      apply Finset.prod_le_prod₀ (fun l _ => le_max_of_le_left (norm_nonneg _))
      intro l _
      have h := h_step_42453 l
      have h' : ‖b i - b l‖ ≤ ‖b i - T‖ + ‖T - b l‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [norm_sub_rev (b i) T] at h'
      exact max_le (by linarith [norm_nonneg (T - b l)]) (by linarith)
    rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
    have h2 : (2 : ℝ) ^ (Finset.univ.erase i).card ≤ 2 ^ s := by
      apply pow_le_pow_right₀ one_le_two
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    have h_step_35101 : 0 ≤ ∏ l ∈ Finset.univ.erase i, ‖T - b l‖ :=
      Finset.prod_nonneg fun l _ => by positivity
    calc (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m
        ≤ (2 ^ s * ∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m := by
          apply pow_le_pow_left₀ (Finset.prod_nonneg fun l _ => le_max_of_le_left (norm_nonneg _))
          exact h1.trans (mul_le_mul_of_nonneg_right h2 h_step_35101)
      _ = 2 ^ (s * m) * (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m := by
          rw [mul_pow, ← pow_mul]
  have h_step_33604 : 0 ≤ (s * m + 1) * 2 ^ (s * m) * A * (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m *
      min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖)) := by
    have : 0 ≤ (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m :=
      pow_nonneg (Finset.prod_nonneg fun l _ => by positivity) m
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hA) this) h_step_11016
  rcases eq_or_lt_of_le (norm_nonneg (T - b i)) with h0 | hρ
  · have hT : T = b i := sub_eq_zero.1 (norm_eq_zero.1 h0.symm)
    have : ‖p.eval T‖ = 0 := by rw [hT, hpi, norm_zero]
    rw [this]
    exact h_step_33604
  have h_step_32603 : (taylor (b i) p).natDegree ≤ (s - 2) * m := by
    rw [Polynomial.natDegree_taylor]; exact aux_sym_8921
  have heval : p.eval T = (taylor (b i) p).eval (T - b i) := by
    rw [Polynomial.taylor_eval, sub_add_cancel]
  have hB : 0 ≤ A * (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m *
      min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖)) :=
    mul_nonneg (mul_nonneg hA (pow_nonneg (Finset.prod_nonneg fun l _ =>
      le_max_of_le_left (norm_nonneg _)) m)) h_step_11016
  have h_step_12338 : ∀ k ∈ Finset.range ((taylor (b i) p).natDegree + 1),
      ‖(taylor (b i) p).coeff k * (T - b i) ^ k‖ ≤
        A * (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m *
          min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖)) := by
    intro k hk
    rw [norm_mul, norm_pow]
    rcases Nat.eq_zero_or_pos k with aux_sym_6142 | aux_sym_6640
    · rw [aux_sym_6142, Polynomial.taylor_coeff_zero, hpi, norm_zero, zero_mul]
      exact hB
    · have hkle : k ≤ ((Finset.univ.erase i).card - 1) * m := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        have h1 := Finset.mem_range.1 hk
        have h2 : s - 1 - 1 = s - 2 := by omega
        rw [h2]
        exact (Nat.le_of_lt_succ h1).trans h_step_32603
      exact prod_le_of_finset_card_lem_2 (Finset.univ.erase i) (fun l => ‖b i - b l‖) m k hm hr hd hρ hA
        (norm_nonneg _) aux_sym_6640 hkle (fun aux_sym_7933 h_step_17229 => h_step_30591 aux_sym_7933 h_step_17229 k)
  have hsum : ‖p.eval T‖ ≤ ((taylor (b i) p).natDegree + 1 : ℝ) *
      (A * (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m *
        min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))) := by
    rw [heval, Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans ?_
    have h := Finset.sum_le_card_nsmul _ _ _ h_step_12338
    rw [Finset.card_range, nsmul_eq_mul] at h
    push_cast at h
    exact h
  have h_step_40890 : ((taylor (b i) p).natDegree + 1 : ℝ) ≤ s * m + 1 := by
    have h1 : (taylor (b i) p).natDegree ≤ s * m :=
      h_step_32603.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    have h2 : ((taylor (b i) p).natDegree : ℝ) ≤ s * m := by exact_mod_cast h1
    linarith
  calc ‖p.eval T‖
      ≤ ((taylor (b i) p).natDegree + 1 : ℝ) *
          (A * (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m *
            min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))) := hsum
    _ ≤ (s * m + 1) * (A * (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m *
            min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))) := mul_le_mul_of_nonneg_right h_step_40890 hB
    _ ≤ (s * m + 1) * (A * (2 ^ (s * m) * (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m) *
            min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left aux_sym_8200 hA) h_step_11016
    _ = (s * m + 1) * 2 ^ (s * m) * A * (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m *
          min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖)) := by ring

end aux_sym_5167.AuxNs6225.aux_sym_3661

module

public import Proofs.Prime.PrimeFinsetCard4

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509 Finset

private theorem aux_lt_lem_1094 (A B : ℤ) : 0 < aux_sym_9248 A B :=
  Finset.prod_pos fun p hp => by
    have hp0 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos
    split_ifs <;> positivity

private theorem sum_le_lem_213 (N : ℕ) : ∑ d ∈ Icc 1 N, ((d : ℝ) ^ 2)⁻¹ ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← add_sum_Ioc_eq_sum_Icc hN]
  have h := sum_Ioc_inv_sq_le_sub (α := ℝ) one_ne_zero hN
  have h0 : 0 ≤ ((N : ℝ))⁻¹ := by positivity
  simp only [Nat.cast_one, inv_one, one_pow] at h ⊢
  linarith

private theorem aux_le_lem_3796 {d c : ℝ} (hd : 1 ≤ d) (hc : 1 / 4 ≤ c) :
    d ^ 3 ≤ (d ^ 12) ^ c := by
  calc d ^ 3 = ((d ^ 3) ^ 4) ^ ((4 : ℕ)⁻¹ : ℝ) :=
        (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
    _ ≤ (d ^ 12) ^ c := by
        rw [← pow_mul]
        exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hd) (by norm_num; linarith)

private theorem aux_le_lem_7406 {d : ℝ} (hd : 1 ≤ d) :
    (36 * d) ^ ((1 : ℝ) / 36) ≤ 2 * d := by
  rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num),
    show (2 * d) ^ (36 : ℝ) = (2 * d) ^ 36 by exact_mod_cast Real.rpow_natCast (2 * d) 36,
    mul_pow]
  have : d ≤ d ^ 36 := le_self_pow₀ hd (by norm_num)
  nlinarith

private theorem card_le_of_finset_lem_11 {C₁ C₂ : ℕ → ℕ} (hind : finsetCardDef_83 C₁ C₂) (n : ℕ)
    {X Y : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y) {d : ℕ} (hd : 1 ≤ d) (F : Finset (ℤ × ℤ))
    (hF : ∀ q ∈ F, aux_sym_1463 q.1 q.2 ∧ aux_sym_2112 q.1 q.2 ≠ 0 ∧
      (d : ℝ) ^ 12 * aux_sym_9248 q.1 q.2 ≤ X ∧
      Y < 36 * (d : ℝ) * (auxDef_5920 q.1 q.2 : ℝ) ^ 3) :
    (F.card : ℝ) ≤ (auxDef_1678 n * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) +
      4 * (C₁ n + C₂ n) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36)) *
        ((d : ℝ) ^ 2)⁻¹ := by
  have h_step_54353 : 0 ≤ X := by linarith
  have h_step_33655 : 0 < Y := by linarith
  have h_step_42629 := Real.rpow_nonneg h_step_54353 ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1))
  rcases F.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · simp only [card_empty, Nat.cast_zero]
    have := Real.rpow_nonneg h_step_54353 ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1))
    have := Real.rpow_nonneg h_step_33655.le (-(1 : ℝ) / 36)
    positivity
  have aux_sym_1538 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_step_19828 : (0 : ℝ) < (d : ℝ) ^ 12 := by positivity
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hX' : 1 ≤ X / (d : ℝ) ^ 12 := by
    have h1 : (1 : ℝ) ≤ aux_sym_9248 q₀.1 q₀.2 := by
      exact_mod_cast aux_lt_lem_1094 q₀.1 q₀.2
    rw [le_div_iff₀ h_step_19828]
    nlinarith [(hF q₀ hq₀).2.2.1]
  set v := (Y / (36 * d)) ^ ((1 : ℝ) / 36) with aux_sym_6589
  have aux_sym_10642 : 0 < v := by positivity
  have h_step_28280 : v ^ 36 = Y / (36 * d) := by
    have := Real.rpow_inv_natCast_pow (x := Y / (36 * d)) (n := 36) (by positivity) (by norm_num)
    rw [aux_sym_6589, one_div]
    exact_mod_cast this
  have hT : (v ^ 12) ^ (-(1 : ℝ) / 12) = v⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_10642.le]
    norm_num [Real.rpow_neg_one]
  have h_step_27127 : v⁻¹ ≤ 2 * d * Y ^ (-(1 : ℝ) / 36) := by
    rw [aux_sym_6589, ← Real.inv_rpow (by positivity), inv_div, Real.div_rpow (by positivity) h_step_33655.le,
      neg_div, Real.rpow_neg h_step_33655.le, div_eq_mul_inv]
    gcongr
    exact aux_le_lem_7406 aux_sym_1538
  have hcard := hind n (X / (d : ℝ) ^ 12) (v ^ 12) hX' (by positivity) F fun q hq => by
    obtain ⟨hr, hD, hN, aux_sym_5952⟩ := hF q hq
    refine ⟨hr, hD, by rw [le_div_iff₀ h_step_19828]; linarith, ?_⟩
    refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
    rw [← pow_mul, h_step_28280, div_lt_iff₀ (by positivity)]
    linarith
  have ha : (X / (d : ℝ) ^ 12) ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) ≤
      X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) / (d : ℝ) ^ 2 := by
    rw [Real.div_rpow h_step_54353 h_step_19828.le]
    refine div_le_div_of_nonneg_left (Real.rpow_nonneg h_step_54353 _) (by positivity) ?_
    exact (pow_le_pow_right₀ aux_sym_1538 (by norm_num)).trans (aux_le_lem_3796 aux_sym_1538 (by linarith))
  have hb : (X / (d : ℝ) ^ 12) ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) ≤
      X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) / (d : ℝ) ^ 3 := by
    rw [Real.div_rpow h_step_54353 h_step_19828.le]
    exact div_le_div_of_nonneg_left h_step_42629 (by positivity) (aux_le_lem_3796 aux_sym_1538 (by linarith))
  rw [hT] at hcard
  refine hcard.trans ?_
  calc _ ≤ auxDef_1678 n * (X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) / (d : ℝ) ^ 2) +
        2 * (C₁ n + C₂ n) * (X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) / (d : ℝ) ^ 3) *
          (2 * d * Y ^ (-(1 : ℝ) / 36)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) h_step_27127 (by positivity)
            (mul_nonneg (by positivity) (div_nonneg h_step_42629 (by positivity))))
    _ = _ := by
        field_simp
        ring

theorem aux_lem_16409 : auxDef_5312 := by
  intro h_step_23599 C₁ C₂ hind f n X Y hY hYX S hS
  have hX : 1 ≤ X := hY.trans hYX
  have key : ∀ q ∈ S, ∃ (d : ℕ) (A' B' : ℤ), 1 ≤ d ∧ q.1 = (d : ℤ) ^ 4 * A' ∧
      q.2 = (d : ℤ) ^ 6 * B' ∧ aux_sym_1463 A' B' ∧ aux_sym_2112 A' B' ≠ 0 ∧
      (d : ℝ) ^ 12 * aux_sym_9248 A' B' ≤ X ∧
      Y < 36 * (d : ℝ) * (auxDef_5920 A' B' : ℝ) ^ 3 := fun q hq => by
    obtain ⟨d, A', B', h1, h2, h3, h4, h5, aux_sym_10106, h7, -⟩ := h_step_23599 f X Y hX hY q.1 q.2 (hS q hq)
    exact ⟨d, A', B', h1, h2, h3, h4, h5, aux_sym_10106, h7⟩
  choose! d A' B' hd hA hB hr hD hN aux_sym_5952 using key
  have hmaps : (S : Set (ℤ × ℤ)).MapsTo d (Icc 1 ⌊X⌋₊) := by
    intro q hq
    refine mem_Icc.2 ⟨hd q hq, Nat.le_floor ?_⟩
    have h1 : (1 : ℝ) ≤ aux_sym_9248 (A' q) (B' q) := by
      exact_mod_cast aux_lt_lem_1094 _ _
    have h2 : (d q : ℝ) ≤ (d q : ℝ) ^ 12 := le_self_pow₀ (by exact_mod_cast hd q hq) (by norm_num)
    nlinarith [hN q hq]
  set M := auxDef_1678 n * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) +
    4 * (C₁ n + C₂ n) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) with hM
  have h_step_23817 : ∀ e ∈ Icc 1 ⌊X⌋₊, ((S.filter fun q => d q = e).card : ℝ) ≤ M * ((e : ℝ) ^ 2)⁻¹ := by
    intro e he
    have hinj : Set.InjOn (fun q => (A' q, B' q)) (S.filter fun q => d q = e) := by
      intro q hq r hr hqr
      rw [mem_coe, mem_filter] at hq hr
      simp only [Prod.mk.injEq] at hqr
      exact Prod.ext (by rw [hA q hq.1, hA r hr.1, hq.2, hr.2, hqr.1])
        (by rw [hB q hq.1, hB r hr.1, hq.2, hr.2, hqr.2])
    rw [← card_image_of_injOn hinj]
    refine card_le_of_finset_lem_11 hind n hX hY (mem_Icc.1 he).1 _ ?_
    simp only [mem_image, mem_filter]
    rintro _ ⟨q, ⟨hq, rfl⟩, rfl⟩
    exact ⟨hr q hq, hD q hq, hN q hq, aux_sym_5952 q hq⟩
  have h_step_54353 : 0 ≤ X := by linarith
  have aux_sym_7333 : 0 ≤ M := by
    have := Real.rpow_nonneg h_step_54353 ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1))
    have := Real.rpow_nonneg h_step_54353 ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1))
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Y) (-(1 : ℝ) / 36)
    positivity
  have hab : X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) ≤
      X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) := by
    calc _ ≤ X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1) + -(1 : ℝ) / 36) :=
          Real.rpow_le_rpow_of_exponent_le hX (by linarith)
      _ = X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * X ^ (-(1 : ℝ) / 36) :=
          Real.rpow_add (by linarith) _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by linarith) hYX (by norm_num)) (Real.rpow_nonneg h_step_54353 _)
  calc (S.card : ℝ) = ∑ e ∈ Icc 1 ⌊X⌋₊, ((S.filter fun q => d q = e).card : ℝ) := by
        rw [card_eq_sum_card_fiberwise hmaps]
        push_cast
        rfl
    _ ≤ ∑ e ∈ Icc 1 ⌊X⌋₊, M * ((e : ℝ) ^ 2)⁻¹ := sum_le_sum h_step_23817
    _ = M * ∑ e ∈ Icc 1 ⌊X⌋₊, ((e : ℝ) ^ 2)⁻¹ := (mul_sum _ _ _).symm
    _ ≤ M * 2 := mul_le_mul_of_nonneg_left (sum_le_lem_213 _) aux_sym_7333
    _ ≤ _ := by
        rw [hM, auxDef_7498]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg (α := ℝ) (auxDef_1678 n))]

end AuxNs3019.AuxNs531

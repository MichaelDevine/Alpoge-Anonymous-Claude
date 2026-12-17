module
public import Proofs.Computability.CoprimeComputableFinset2

public section

namespace AuxNs3019.AuxNs2509

open aux_sym_4157

private lemma coprime_lt_lem_5 {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hD : aux_sym_2112 A B ≠ 0) :
    0 < (aux_sym_9843 A B).1 ∧ 0 < (aux_sym_9843 A B).2 ∧
      (aux_sym_9843 A B).1.Coprime (aux_sym_9843 A B).2 := by
  have hg0 : 0 < auxDef_10842 A B := Nat.gcd_pos_of_pos_right _ (by positivity)
  have h_step_32201 : (4 * A ^ 3).natAbs = 4 * A.natAbs ^ 3 := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have hsq : (27 * B ^ 2).natAbs = 27 * B.natAbs ^ 2 := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have hu : auxDef_9697 A B * auxDef_10842 A B = 4 * A ^ 3 :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (h_step_32201 ▸ Nat.gcd_dvd_left _ _))
  have aux_sym_6589 : auxDef_11545 A B * auxDef_10842 A B = 27 * B ^ 2 :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (hsq ▸ Nat.gcd_dvd_right _ _))
  have hw : auxDef_5766 A B * auxDef_10842 A B = aux_sym_2112 A B := by
    rw [auxDef_5766, add_mul, hu, aux_sym_6589, aux_sym_2112]
  have hu0 : auxDef_9697 A B ≠ 0 := left_ne_zero_of_mul (by rw [hu]; positivity)
  have aux_sym_10642 : auxDef_11545 A B ≠ 0 := left_ne_zero_of_mul (by rw [aux_sym_6589]; positivity)
  have hw0 : auxDef_5766 A B ≠ 0 := left_ne_zero_of_mul (by rw [hw]; exact hD)
  have hcop : IsCoprime (auxDef_9697 A B) (auxDef_11545 A B) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h := Int.gcd_mul_right (auxDef_9697 A B) (auxDef_10842 A B) (auxDef_11545 A B)
    rw [hu, aux_sym_6589, Int.natAbs_natCast, Int.gcd_eq_natAbs, h_step_32201, hsq] at h
    exact (Nat.mul_eq_right hg0.ne').mp h.symm
  obtain ⟨x, y, hxy⟩ := hcop
  have hwu : IsCoprime (auxDef_5766 A B) (auxDef_9697 A B) :=
    ⟨y, x - y, by rw [auxDef_5766]; linear_combination hxy⟩
  have hvw : IsCoprime (auxDef_11545 A B) (auxDef_5766 A B) :=
    ⟨y - x, x, by rw [auxDef_5766]; linear_combination hxy⟩
  unfold aux_sym_9843
  split_ifs
  · exact ⟨Int.natAbs_pos.mpr hu0, Int.natAbs_pos.mpr aux_sym_10642,
      Int.isCoprime_iff_nat_coprime.mp ⟨x, y, hxy⟩⟩
  · exact ⟨Int.natAbs_pos.mpr hw0, Int.natAbs_pos.mpr hu0, Int.isCoprime_iff_nat_coprime.mp hwu⟩
  · exact ⟨Int.natAbs_pos.mpr aux_sym_10642, Int.natAbs_pos.mpr hw0, Int.isCoprime_iff_nat_coprime.mp hvw⟩

private lemma coprime_le_lem_5 (hPR : auxDef_4870) {K : ℕ → ℕ}
    (hH : coprimeDef_13 K) {X Z : ℝ} (hX : 1 ≤ X) (aux_sym_5944 : 1 ≤ Z) {s : ℕ} (hs : 1 ≤ s)
    {A B : ℤ} (hAB : auxDef_10215 X Z A B) (hst : aux_sym_8484 A B = s) :
    0 < (aux_sym_9843 A B).1 ∧ 0 < (aux_sym_9843 A B).2 ∧
      (aux_sym_9843 A B).1.Coprime (aux_sym_9843 A B).2 ∧
      (((aux_sym_9843 A B).1 + (aux_sym_9843 A B).2 : ℕ) : ℝ) ≤ auxDef_12659 K * X ^ 8 ∧
      (aux_sym_9553 ((aux_sym_9843 A B).1 * (aux_sym_9843 A B).2 * ((aux_sym_9843 A B).1 + (aux_sym_9843 A B).2)) :
          ℝ) ≤
        (((aux_sym_9843 A B).1 + (aux_sym_9843 A B).2 : ℕ) : ℝ) *
          (auxDef_6670 * X * Z ^ (-(1 : ℝ) / 6) / s) := by
  obtain ⟨h_step_23599, hA, hB, hD, hN, h_step_29535⟩ := hAB
  obtain ⟨ha, hb, hab⟩ := coprime_lt_lem_5 hA hB hD
  obtain ⟨h1, h2⟩ := hPR A B h_step_23599 hA hB hD
  rw [hst] at h1
  set a := (aux_sym_9843 A B).1
  set b := (aux_sym_9843 A B).2
  have h_step_39626 : ((a + b : ℕ) : ℝ) ≤ 31 * (aux_sym_3874 A B : ℝ) := by exact_mod_cast h2
  set r : ℝ := (aux_sym_9553 (a * b * (a + b)) : ℝ)
  set c : ℝ := ((a + b : ℕ) : ℝ) with h_step_12036
  set H : ℝ := (aux_sym_3874 A B : ℝ)
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hc : 0 < c := by rw [h_step_12036]; exact_mod_cast Nat.add_pos_left ha b
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hR : (1 : ℝ) ≤ auxDef_6670 := by unfold auxDef_6670; norm_num
  have key : r * s ≤ auxDef_6670 * X * c * H ^ (-(1 : ℝ) / 6) := by
    calc r * s ≤ auxDef_6670 * aux_sym_9248 A B * c * H ^ (-(1 : ℝ) / 6) := h1
      _ ≤ auxDef_6670 * X * c * H ^ (-(1 : ℝ) / 6) := by gcongr
  have h_step_51231 : 0 < c / 31 := by positivity
  have h_step_52053 : H ^ (-(1 : ℝ) / 6) ≤ (c / 31) ^ (-(1 : ℝ) / 6) :=
    Real.rpow_le_rpow_of_nonpos h_step_51231 (by linarith) (by norm_num)
  have h_step_1224 : c * (c / 31) ^ (-(1 : ℝ) / 6) ≤ 31 * c ^ ((5 : ℝ) / 6) := by
    calc c * (c / 31) ^ (-(1 : ℝ) / 6)
        = 31 * ((c / 31) ^ (1 : ℝ) * (c / 31) ^ (-(1 : ℝ) / 6)) := by rw [Real.rpow_one]; ring
      _ = 31 * (c / 31) ^ ((5 : ℝ) / 6) := by rw [← Real.rpow_add h_step_51231]; norm_num
      _ ≤ 31 * c ^ ((5 : ℝ) / 6) := by gcongr; linarith
  have hL : r ≤ 31 * auxDef_6670 * X * c ^ ((5 : ℝ) / 6) := by
    calc r ≤ r * s := le_mul_of_one_le_right hr hs'
      _ ≤ auxDef_6670 * X * c * H ^ (-(1 : ℝ) / 6) := key
      _ ≤ auxDef_6670 * X * (c * (c / 31) ^ (-(1 : ℝ) / 6)) := by
          rw [mul_assoc _ c]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_52053 hc.le) (by positivity)
      _ ≤ auxDef_6670 * X * (31 * c ^ ((5 : ℝ) / 6)) := by gcongr
      _ = 31 * auxDef_6670 * X * c ^ ((5 : ℝ) / 6) := by ring
  have aux_sym_9303 : (1 : ℝ) ≤ 31 * auxDef_6670 * X := by nlinarith
  refine ⟨ha, hb, hab, ?_, ?_⟩
  · calc c ≤ (K 34 : ℝ) ^ 7 * (31 * auxDef_6670 * X) ^ 8 := hH _ aux_sym_9303 a b ha hb hab hL
      _ = ((K 34 ^ 7 * (31 * auxDef_6670) ^ 8 : ℕ) : ℝ) * X ^ 8 := by push_cast; ring
      _ ≤ auxDef_12659 K * X ^ 8 := by
          gcongr
          unfold auxDef_12659
          exact_mod_cast le_max_right _ _
  · rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    calc r * s ≤ auxDef_6670 * X * c * H ^ (-(1 : ℝ) / 6) := key
      _ ≤ auxDef_6670 * X * c * Z ^ (-(1 : ℝ) / 6) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) h_step_29535 (by norm_num))
            (by positivity)
      _ = c * (auxDef_6670 * X * Z ^ (-(1 : ℝ) / 6)) := by ring

private lemma le_of_coprime_lem_3 {K : ℕ → ℕ} (hK : auxDef_907 K) (m : ℕ) {X₁ Y : ℝ}
    (hX₁ : 1 ≤ X₁) (hY : 0 < Y) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hc : ((a + b : ℕ) : ℝ) ≤ X₁) (hr : (aux_sym_9553 (a * b * (a + b)) : ℝ) ≤ ((a + b : ℕ) : ℝ) * Y) :
    max 1 Y ≤ max 1 (K m : ℝ) * X₁ ^ (1 / ((m : ℝ) + 1)) * Y := by
  set d : ℝ := 1 / ((m : ℝ) + 1)
  have hd : 0 ≤ d := by positivity
  have h_step_37235 : 1 ≤ X₁ ^ d := Real.one_le_rpow hX₁ hd
  have hM : 1 ≤ max 1 (K m : ℝ) := le_max_left _ _
  rcases le_total 1 Y with h | h
  · rw [max_eq_right h]
    calc Y = 1 * 1 * Y := by ring
      _ ≤ max 1 (K m : ℝ) * X₁ ^ d * Y := by gcongr
  rw [max_eq_left h]
  set c : ℝ := ((a + b : ℕ) : ℝ) with h_step_12036
  have hc0 : 0 < c := by rw [h_step_12036]; exact_mod_cast Nat.add_pos_left ha b
  have habc : c ≤ K m * (aux_sym_9553 (a * b * (a + b)) : ℝ) ^ (1 + d) := hK m a b (a + b) ha hb hab rfl
  have h1 : (aux_sym_9553 (a * b * (a + b)) : ℝ) ^ (1 + d) ≤ (c * Y) ^ (1 + d) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hr (by positivity)
  have h2 : (c * Y) ^ (1 + d) = c * c ^ d * Y ^ (1 + d) := by
    rw [Real.mul_rpow hc0.le hY.le, Real.rpow_add hc0, Real.rpow_one]
  have h3 : Y ^ (1 + d) ≤ Y := by
    calc Y ^ (1 + d) ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hY h (by linarith)
      _ = Y := Real.rpow_one Y
  have h4 : c ^ d ≤ X₁ ^ d := Real.rpow_le_rpow hc0.le hc hd
  have h_step_38958 : (K m : ℝ) ≤ max 1 (K m : ℝ) := le_max_right _ _
  refine le_of_mul_le_mul_left ?_ hc0
  calc c * 1 = c := mul_one c
    _ ≤ K m * (aux_sym_9553 (a * b * (a + b)) : ℝ) ^ (1 + d) := habc
    _ ≤ max 1 (K m : ℝ) * (c * c ^ d * Y ^ (1 + d)) := by rw [← h2]; gcongr
    _ ≤ max 1 (K m : ℝ) * (c * X₁ ^ d * Y) := by gcongr
    _ = c * (max 1 (K m : ℝ) * X₁ ^ d * Y) := by ring

private lemma card_le_lem_334 (hO : cardDef_112) (m : ℕ) {X₁ : ℝ} (hX₁ : 1 ≤ X₁)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : ((a + b : ℕ) : ℝ) ≤ X₁) :
    6 * (2 : ℝ) ^ (6 * a * b * (a + b)).primeFactors.card ≤
      36 * auxDef_12130 m * X₁ ^ (3 * (1 / ((m : ℝ) + 1))) := by
  set d : ℝ := 1 / ((m : ℝ) + 1)
  have aux_sym_6653 : 0 ≤ d := by positivity
  have aux_sym_1538 : d ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hN : 1 ≤ 6 * a * b * (a + b) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h_step_16341 : ((6 * a * b * (a + b) : ℕ) : ℝ) ≤ 6 * ((a + b : ℕ) : ℝ) ^ 3 := by
    have hab : a * b ≤ (a + b) ^ 2 := by nlinarith
    have : 6 * a * b * (a + b) ≤ 6 * (a + b) ^ 3 := by
      calc 6 * a * b * (a + b) = 6 * (a * b) * (a + b) := by ring
        _ ≤ 6 * (a + b) ^ 2 * (a + b) := by gcongr
        _ = 6 * (a + b) ^ 3 := by ring
    exact_mod_cast this
  have hc0 : (0 : ℝ) ≤ ((a + b : ℕ) : ℝ) := Nat.cast_nonneg _
  have aux_sym_10106 : (6 : ℝ) ^ d ≤ 6 := by
    calc (6 : ℝ) ^ d ≤ 6 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) aux_sym_1538
      _ = 6 := Real.rpow_one 6
  have aux_sym_5406 : (((a + b : ℕ) : ℝ) ^ 3) ^ d ≤ (X₁ ^ 3) ^ d :=
    Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ hc0 hc 3) aux_sym_6653
  have h_step_31342 : X₁ ^ (3 * d) = (X₁ ^ 3) ^ d := by
    rw [Real.rpow_mul (by linarith), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc 6 * (2 : ℝ) ^ (6 * a * b * (a + b)).primeFactors.card
      ≤ 6 * (auxDef_12130 m * ((6 * a * b * (a + b) : ℕ) : ℝ) ^ d) := by gcongr; exact hO m _ hN
    _ ≤ 6 * (auxDef_12130 m * (6 * ((a + b : ℕ) : ℝ) ^ 3) ^ d) := by gcongr
    _ = 6 * auxDef_12130 m * (6 ^ d * (((a + b : ℕ) : ℝ) ^ 3) ^ d) := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
    _ ≤ 6 * auxDef_12130 m * (6 * (X₁ ^ 3) ^ d) := by gcongr
    _ = 36 * auxDef_12130 m * X₁ ^ (3 * d) := by rw [h_step_31342]; ring

theorem aux_lem_27866 : auxDef_9394 := by
  intro hPR hF hO K C hK hH hC n X Z hX aux_sym_5944 s hs S hS
  set d : ℝ := 1 / (((80 * n + 79 : ℕ) : ℝ) + 1) with hd
  set X₁ : ℝ := auxDef_12659 K * X ^ 8 with hX₁
  set Y : ℝ := auxDef_6670 * X * Z ^ (-(1 : ℝ) / 6) / s with hY
  have hA1 : (2 : ℝ) ≤ auxDef_12659 K := by
    unfold auxDef_12659; exact_mod_cast le_max_left _ _
  have h_step_4243 : 2 ≤ X₁ := by
    calc (2 : ℝ) = 2 * 1 := by ring
      _ ≤ auxDef_12659 K * X ^       8 := mul_le_mul hA1 (one_le_pow₀ hX) zero_le_one (by positivity)
  have h_step_33655 : 0 < Y := by
    have : (0 : ℝ) < auxDef_6670 := by unfold auxDef_6670; positivity
    have : (0 : ℝ) < s := by exact_mod_cast hs
    have : (0 : ℝ) < Z := by linarith
    have : (0 : ℝ) < X := by linarith
    positivity
  set T := S.image fun q : ℤ × ℤ ↦ aux_sym_9843 q.1 q.2 with h_step_51921
  have hT : ∀ t ∈ T, 0 < t.1 ∧ 0 < t.2 ∧ t.1.Coprime t.2 ∧ ((t.1 + t.2 : ℕ) : ℝ) ≤ X₁ ∧
      (aux_sym_9553 (t.1 * t.2 * (t.1 + t.2)) : ℝ) ≤ ((t.1 + t.2 : ℕ) : ℝ) * Y := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    exact coprime_le_lem_5 hPR hH hX aux_sym_5944 hs (hS q hq).1 (hS q hq).2
  rcases S.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (by linarith) _)) (Nat.cast_nonneg _)
  have h_step_2326 : max 1 Y ≤ max 1 (K (80 * n + 79) : ℝ) * X₁ ^ d * Y := by
    obtain ⟨ha, hb, hab, hc, hr⟩ := hT _ (Finset.mem_image_of_mem _ hq₀)
    exact le_of_coprime_lem_3 hK _ (by linarith) h_step_33655 ha hb hab hc hr
  have hcell : (T.card : ℝ) ≤ C (80 * n + 79) * max 1 Y * X₁ ^ d := by
    refine hC _ X₁ (max 1 Y) h_step_4243 (le_max_left _ _) T fun t ht ↦ ?_
    obtain ⟨ha, hb, hab, hc, hr⟩ := hT t ht
    exact ⟨ha, hb, hab, hc, hr.trans (by gcongr; exact le_max_right _ _)⟩
  have h_step_23817 : ∀ t ∈ T, ((S.filter fun q ↦ aux_sym_9843 q.1 q.2 = t).card : ℝ) ≤
      36 * auxDef_12130 (80 * n + 79) * X₁ ^ (3 * d) := by
    intro t ht
    obtain ⟨ha, hb, -, hc, -⟩ := hT t ht
    have h := hF t.1 t.2 s (S.filter fun q ↦ aux_sym_9843 q.1 q.2 = t) fun q hq ↦ by
      rw [Finset.mem_filter] at hq
      obtain ⟨⟨h_step_23599, hA, hB, hD, -, -⟩, aux_sym_1270⟩ := hS q hq.1
      exact ⟨h_step_23599, hA, hB, hD, hq.2, aux_sym_1270⟩
    calc ((S.filter fun q ↦ aux_sym_9843 q.1 q.2 = t).card : ℝ)
        ≤ 6 * (2 : ℝ) ^ (6 * t.1 * t.2 * (t.1 + t.2)).primeFactors.card := by exact_mod_cast h
      _ ≤ _ := card_le_lem_334 hO _ (by linarith) ha hb hc
  have hcard : (S.card : ℝ) ≤ T.card * (36 * auxDef_12130 (80 * n + 79) * X₁ ^ (3 * d)) := by
    calc (S.card : ℝ) = ∑ t ∈ T, ((S.filter fun q ↦ aux_sym_9843 q.1 q.2 = t).card : ℝ) := by
          exact_mod_cast Finset.card_eq_sum_card_image (fun q : ℤ × ℤ ↦ aux_sym_9843 q.1 q.2) S
      _ ≤ ∑ _t ∈ T, (36 * auxDef_12130 (80 * n + 79) * X₁ ^ (3 * d)) := Finset.sum_le_sum h_step_23817
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h_step_44122 : 0 < X₁ := by linarith
  have hm : ((80 * n + 79 : ℕ) : ℝ) + 1 = 80 * ((n : ℝ) + 1) := by push_cast; ring
  have h_step_21370 : X₁ ^ (5 * d) ≤ auxDef_12659 K * X ^ (1 / (2 * ((n : ℝ) + 1))) := by
    have h_step_35987 : 5 * d ≤ 1 := by
      rw [hd, hm, mul_one_div, div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [hX₁, Real.mul_rpow (by linarith) (by positivity)]
    refine mul_le_mul ?_ (le_of_eq ?_) (by positivity) (by linarith)
    · calc (auxDef_12659 K : ℝ) ^ (5 * d) ≤ (auxDef_12659 K : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) h_step_35987
        _ = auxDef_12659 K := Real.rpow_one _
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), hd, hm]
      congr 1
      field_simp
      norm_num
  have hF0 : 0 ≤ 36 * (auxDef_12130 (80 * n + 79) : ℝ) * X₁ ^ (3 * d) :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.rpow_nonneg h_step_44122.le _)
  have h_step_20036 : (T.card : ℝ) ≤ C (80 * n + 79) * (max 1 (K (80 * n + 79) : ℝ) * X₁ ^ d * Y) *
      X₁ ^ d :=
    hcell.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_2326 (Nat.cast_nonneg _))
      (Real.rpow_nonneg h_step_44122.le _))
  calc (S.card : ℝ) ≤ T.card * (36 * auxDef_12130 (80 * n + 79) * X₁ ^ (3 * d)) := hcard
    _ ≤ C (80 * n + 79) * (max 1 (K (80 * n + 79) : ℝ) * X₁ ^ d * Y) * X₁ ^ d *
          (36 * auxDef_12130 (80 * n + 79) * X₁ ^ (3 * d)) := mul_le_mul_of_nonneg_right h_step_20036 hF0
    _ = 36 * auxDef_12130 (80 * n + 79) * C (80 * n + 79) * max 1 (K (80 * n + 79) : ℝ) * Y *
          X₁ ^ (5 * d) := by
        rw [show 5 * d = d + d + 3 * d by ring, Real.rpow_add h_step_44122, Real.rpow_add h_step_44122]
        ring
    _ ≤ 36 * auxDef_12130 (80 * n + 79) * C (80 * n + 79) * max 1 (K (80 * n + 79) : ℝ) * Y *
          (auxDef_12659 K * X ^ (1 / (2 * ((n : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left h_step_21370 <| mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          (zero_le_one.trans (le_max_left _ _))) h_step_33655.le
    _ = auxDef_8017 K C n * X ^ (1 + 1 / (2 * ((n : ℝ) + 1))) * Z ^ (-(1 : ℝ) / 6) / s := by
        rw [Real.rpow_add (by linarith), Real.rpow_one, hY]
        unfold auxDef_8017
        push_cast
        ring

end AuxNs3019.AuxNs2509

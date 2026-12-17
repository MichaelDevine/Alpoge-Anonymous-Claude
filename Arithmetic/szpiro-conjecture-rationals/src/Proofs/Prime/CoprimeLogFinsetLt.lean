module
public import Proofs.Computability.CoprimeComputableFinset2

public section

namespace AuxNs3019.AuxNs2509

open aux_sym_4157 Finset

private theorem coprime_lt_lem_5 {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hD : aux_sym_2112 A B ≠ 0) :
    0 < (aux_sym_9843 A B).1 ∧ 0 < (aux_sym_9843 A B).2 ∧
      (aux_sym_9843 A B).1.Coprime (aux_sym_9843 A B).2 := by
  have h_step_25605 : 0 < auxDef_10842 A B :=
    Nat.gcd_pos_of_pos_left _ (by have := Int.natAbs_pos.mpr hA; positivity)
  have hu : ((auxDef_10842 A B : ℕ) : ℤ) ∣ 4 * A ^ 3 := Int.ofNat_dvd_left.mpr (by
    simpa [auxDef_10842, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_left _ _)
  have aux_sym_6589 : ((auxDef_10842 A B : ℕ) : ℤ) ∣ 27 * B ^ 2 := Int.ofNat_dvd_left.mpr (by
    simpa [auxDef_10842, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_right _ _)
  have hu' : auxDef_9697 A B * auxDef_10842 A B = 4 * A ^ 3 := Int.ediv_mul_cancel hu
  have hv' : auxDef_11545 A B * auxDef_10842 A B = 27 * B ^ 2 := Int.ediv_mul_cancel aux_sym_6589
  have hw' : auxDef_5766 A B * auxDef_10842 A B = aux_sym_2112 A B := by
    rw [auxDef_5766, add_mul, hu', hv', aux_sym_2112]
  have hu0 : auxDef_9697 A B ≠ 0 := fun h ↦ hA (by simpa [h] using hu'.symm)
  have aux_sym_10642 : auxDef_11545 A B ≠ 0 := fun h ↦ hB (by simpa [h] using hv'.symm)
  have hw0 : auxDef_5766 A B ≠ 0 := fun h ↦ hD (by simpa [h] using hw'.symm)
  have hua : (auxDef_9697 A B).natAbs = 4 * A.natAbs ^ 3 / auxDef_10842 A B := by
    refine (Nat.div_eq_of_eq_mul_left h_step_25605 ?_).symm
    simpa [Int.natAbs_mul, Int.natAbs_pow] using (congrArg Int.natAbs hu').symm
  have hva : (auxDef_11545 A B).natAbs = 27 * B.natAbs ^ 2 / auxDef_10842 A B := by
    refine (Nat.div_eq_of_eq_mul_left h_step_25605 ?_).symm
    simpa [Int.natAbs_mul, Int.natAbs_pow] using (congrArg Int.natAbs hv').symm
  have huv : IsCoprime (auxDef_9697 A B) (auxDef_11545 A B) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, hua, hva]
    exact Nat.coprime_div_gcd_div_gcd h_step_25605
  obtain ⟨x, y, hxy⟩ := huv
  have hwu : IsCoprime (auxDef_5766 A B) (auxDef_9697 A B) :=
    ⟨y, x - y, by rw [auxDef_5766]; linear_combination hxy⟩
  have hvw : IsCoprime (auxDef_11545 A B) (auxDef_5766 A B) :=
    ⟨y - x, x, by rw [auxDef_5766]; linear_combination hxy⟩
  have hcop : ∀ {m k : ℤ}, IsCoprime m k → m.natAbs.Coprime k.natAbs :=
    fun h ↦ Int.isCoprime_iff_gcd_eq_one.mp h
  unfold aux_sym_9843
  split_ifs
  · exact ⟨Int.natAbs_pos.mpr hu0, Int.natAbs_pos.mpr aux_sym_10642, hcop ⟨x, y, hxy⟩⟩
  · exact ⟨Int.natAbs_pos.mpr hw0, Int.natAbs_pos.mpr hu0, hcop hwu⟩
  · exact ⟨Int.natAbs_pos.mpr aux_sym_10642, Int.natAbs_pos.mpr hw0, hcop hvw⟩

private theorem aux_le_lem_6782 (m : ℕ) : 1 ≤ aux_sym_9553 m :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

private theorem aux_le_lem_8216 (A B : ℤ) : 1 ≤ aux_sym_8484 A B :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

private theorem aux_le_lem_6469 {c H : ℝ} (hc : 0 < c) (hH : 1 ≤ H) (h_step_39626 : c ≤ 31 * H) :
    c * H ^ (-(1 : ℝ) / 6) ≤ 31 * c ^ ((5 : ℝ) / 6) := by
  have h_step_8519 : 0 < H := one_pos.trans_le hH
  have hsplit : c = c ^ ((5 : ℝ) / 6) * c ^ ((1 : ℝ) / 6) := by
    rw [← Real.rpow_add hc]; norm_num
  have h31 : (31 : ℝ) ^ ((1 : ℝ) / 6) ≤ 31 :=
    Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have h_step_46974 : c ^ ((1 : ℝ) / 6) ≤ 31 * H ^ ((1 : ℝ) / 6) :=
    calc c ^ ((1 : ℝ) / 6) ≤ (31 * H) ^ ((1 : ℝ) / 6) := by gcongr
      _ = 31 ^ ((1 : ℝ) / 6) * H ^ ((1 : ℝ) / 6) := Real.mul_rpow (by norm_num) h_step_8519.le
      _ ≤ 31 * H ^ ((1 : ℝ) / 6) := by gcongr
  have h_step_40777 : H ^ ((1 : ℝ) / 6) * H ^ (-(1 : ℝ) / 6) = 1 := by
    rw [← Real.rpow_add h_step_8519]; norm_num
  calc c * H ^ (-(1 : ℝ) / 6)
      = c ^ ((5 : ℝ) / 6) * (c ^ ((1 : ℝ) / 6) * H ^ (-(1 : ℝ) / 6)) := by
        rw [← mul_assoc, ← hsplit]
    _ ≤ c ^ ((5 : ℝ) / 6) * (31 * H ^ ((1 : ℝ) / 6) * H ^ (-(1 : ℝ) / 6)) := by gcongr
    _ = 31 * c ^ ((5 : ℝ) / 6) := by rw [mul_assoc, h_step_40777]; ring

private theorem aux_le_lem_10283 (hPR : auxDef_4870) {K : ℕ → ℕ} (hK : coprimeDef_13 K)
    {X Z : ℝ} (hX : 1 ≤ X) (aux_sym_5944 : 1 ≤ Z) {A B : ℤ} (h : auxDef_10215 X Z A B) :
    (aux_sym_8484 A B : ℝ) ≤ auxDef_6670 * auxDef_12659 K * X ^ 9 := by
  obtain ⟨h_step_23599, hA, hB, hD, hN, hH⟩ := h
  obtain ⟨ha, hb, hab⟩ := coprime_lt_lem_5 hA hB hD
  obtain ⟨h1, h2⟩ := hPR A B h_step_23599 hA hB hD
  set a := (aux_sym_9843 A B).1
  set b := (aux_sym_9843 A B).2
  set c : ℝ := ((a + b : ℕ) : ℝ) with h_step_12036
  set R : ℝ := (auxDef_6670 : ℝ)
  have hR : 1 ≤ R := by simp [R, auxDef_6670]
  have h_step_6656 : 1 ≤ (aux_sym_3874 A B : ℝ) := aux_sym_5944.trans hH
  have hr : 1 ≤ (aux_sym_9553 (a * b * (a + b)) : ℝ) := by exact_mod_cast aux_le_lem_6782 _
  have hs : 1 ≤ (aux_sym_8484 A B : ℝ) := by exact_mod_cast aux_le_lem_8216 A B
  have hc : 0 < c := by rw [h_step_12036]; exact_mod_cast Nat.add_pos_left ha b
  have h_step_39626 : c ≤ 31 * aux_sym_3874 A B := by rw [h_step_12036]; exact_mod_cast h2
  have aux_sym_5406 : 0 ≤ (aux_sym_3874 A B : ℝ) ^ (-(1 : ℝ) / 6) := by positivity
  have hrs : (aux_sym_9553 (a * b * (a + b)) : ℝ) * aux_sym_8484 A B ≤
      R * X * (c * (aux_sym_3874 A B : ℝ) ^ (-(1 : ℝ) / 6)) :=
    h1.trans (by rw [← mul_assoc]; gcongr)
  have h_step_3470 : (aux_sym_9553 (a * b * (a + b)) : ℝ) ≤ 31 * R * X * c ^ ((5 : ℝ) / 6) :=
    calc (aux_sym_9553 (a * b * (a + b)) : ℝ) ≤ (aux_sym_9553 (a * b * (a + b)) : ℝ) * aux_sym_8484 A B :=
          le_mul_of_one_le_right (by positivity) hs
      _ ≤ R * X * (c * (aux_sym_3874 A B : ℝ) ^ (-(1 : ℝ) / 6)) := hrs
      _ ≤ R * X * (31 * c ^ ((5 : ℝ) / 6)) := by
        exact mul_le_mul_of_nonneg_left (aux_le_lem_6469 hc h_step_6656 h_step_39626) (by positivity)
      _ = 31 * R * X * c ^ ((5 : ℝ) / 6) := by ring
  have hL : 1 ≤ 31 * R * X := by nlinarith
  have h_step_31711 : c ≤ auxDef_12659 K * X ^ 8 :=
    calc c ≤ (K 34 : ℝ) ^ 7 * (31 * R * X) ^ 8 := hK _ hL a b ha hb hab h_step_3470
      _ = ((K 34 ^ 7 * (31 * auxDef_6670) ^ 8 : ℕ) : ℝ) * X ^ 8 := by push_cast [R]; ring
      _ ≤ auxDef_12659 K * X ^ 8 := by
        gcongr; exact_mod_cast le_max_right _ _
  calc (aux_sym_8484 A B : ℝ) ≤ (aux_sym_9553 (a * b * (a + b)) : ℝ) * aux_sym_8484 A B :=
        le_mul_of_one_le_left (by positivity) hr
    _ ≤ R * X * (c * (aux_sym_3874 A B : ℝ) ^ (-(1 : ℝ) / 6)) := hrs
    _ ≤ R * X * (auxDef_12659 K * X ^ 8 * 1) := by
        gcongr
        exact Real.rpow_le_one_of_one_le_of_nonpos h_step_6656 (by norm_num)
    _ = R * auxDef_12659 K * X ^ 9 := by ring

private theorem log_le_lem_858 {P X : ℝ} (hP : 1 ≤ P) (hX : 1 ≤ X) (n : ℕ) :
    1 + Real.log ⌊P * X ^ 9⌋₊ ≤
      (1 + P + 36 * ((n : ℝ) + 1)) * X ^ (1 / (2 * ((n : ℝ) + 1))) := by
  set ε : ℝ := 1 / (2 * ((n : ℝ) + 1)) with h_step_37050
  have hε : 0 < ε := by positivity
  have h_step_54353 : 0 < X := one_pos.trans_le hX
  have h_step_55405 : 1 ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have h_step_43411 : 1 ≤ P * X ^ 9 := one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ hX)
  have h_step_972 : Real.log ⌊P * X ^ 9⌋₊ ≤ Real.log (P * X ^ 9) := by
    rcases Nat.eq_zero_or_pos ⌊P * X ^ 9⌋₊ with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]; exact Real.log_nonneg h_step_43411
    · exact Real.log_le_log (by exact_mod_cast h) (Nat.floor_le (by linarith))
  have aux_sym_5417 : Real.log (P * X ^ 9) = Real.log P + 9 * Real.log X := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
  have h_step_19400 : Real.log X ≤ 2 * ((n : ℝ) + 1) * X ^ ε := by
    have h := Real.log_le_rpow_div h_step_54353.le hε
    rwa [h_step_37050, div_div_eq_mul_div, div_one, mul_comm, ← h_step_37050] at h
  have h_step_660 : Real.log P ≤ P := Real.log_le_self (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h_step_55405 (by linarith : (0 : ℝ) ≤ 1 + P),
    mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (by positivity : (0 : ℝ) ≤ X ^ ε)]

theorem aux_lem_4884 : auxDef_8509 := by
  intro hPR K C hK hT n X Z hX aux_sym_5944 S hS
  set ε : ℝ := 1 / (2 * ((n : ℝ) + 1)) with h_step_37050
  set P : ℝ := (auxDef_6670 : ℝ) * auxDef_12659 K with h_step_27095
  set N := ⌊P * X ^ 9⌋₊
  set T : ℝ := (auxDef_8017 K C n : ℝ) * X ^ (1 + ε) * Z ^ (-(1 : ℝ) / 6) with h_step_51921
  have hP : 1 ≤ P := by
    refine one_le_mul_of_one_le_of_one_le (by simp [auxDef_6670]) ?_
    exact_mod_cast one_le_two.trans (le_max_left 2 _)
  have h_step_54353 : 0 < X := one_pos.trans_le hX
  have hmaps : (S : Set (ℤ × ℤ)).MapsTo (fun q ↦ aux_sym_8484 q.1 q.2) (Icc 1 N) := fun q hq ↦
    Finset.mem_Icc.mpr ⟨aux_le_lem_8216 _ _, Nat.le_floor (aux_le_lem_10283 hPR hK hX aux_sym_5944 (hS q hq))⟩
  have h_step_23817 (s : ℕ) (hs : s ∈ Icc 1 N) :
      ((S.filter (fun q ↦ aux_sym_8484 q.1 q.2 = s)).card : ℝ) ≤ T / s :=
    hT n X Z hX aux_sym_5944 s (Finset.mem_Icc.mp hs).1 _ fun q hq ↦
      ⟨hS q (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
  have aux_sym_4786 : 0 ≤ T := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg h_step_54353.le _))
    (Real.rpow_nonneg (zero_le_one.trans aux_sym_5944) _)
  have aux_sym_4200 : X ^ (1 + 1 / ((n : ℝ) + 1)) = X ^ (1 + ε) * X ^ ε := by
    rw [← Real.rpow_add h_step_54353, h_step_37050]; congr 1; field_simp; ring
  calc (S.card : ℝ)
      = ∑ s ∈ Icc 1 N, ((S.filter (fun q ↦ aux_sym_8484 q.1 q.2 = s)).card : ℝ) := by
        rw [card_eq_sum_card_fiberwise hmaps]; push_cast; rfl
    _ ≤ ∑ s ∈ Icc 1 N, T / s := Finset.sum_le_sum h_step_23817
    _ = T * harmonic N := by
        rw [harmonic_eq_sum_Icc]; push_cast; simp only [div_eq_mul_inv, Finset.mul_sum]
    _ ≤ T * (1 + Real.log N) := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) aux_sym_4786
    _ ≤ T * ((1 + P + 36 * ((n : ℝ) + 1)) * X ^ ε) :=
        mul_le_mul_of_nonneg_left (log_le_lem_858 hP hX n) aux_sym_4786
    _ = auxDef_11723 K C n * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by
        rw [aux_sym_4200, auxDef_11723, h_step_51921, h_step_27095]; push_cast; ring

end AuxNs3019.AuxNs2509

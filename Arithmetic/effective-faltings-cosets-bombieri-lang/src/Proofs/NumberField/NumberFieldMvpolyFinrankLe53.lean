import Proofs.NumberField.NumberFieldPlaceMvpoly19

noncomputable section
namespace aux_sym_5167.AuxNs477
open NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.F
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

namespace AuxNs4885

theorem aux_le_lem_4573 (F : Type) [Field F] [NumberField F] : 1 ≤ aux_sym_7133 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold aux_sym_7133
  linarith

theorem aux_le_lem_3950 (d q r : ℕ) :
    2 * (q + 1) * (d + q + 2) ≤ auxDef_4765 d q r ∧ d + auxDef_12330 d ≤ auxDef_4765 d q r ∧
      r ^ 4 * d ≤ auxDef_4765 d q r := by
  have h1 : 1 ≤ (q + 1) ^ 2 * (d + q + 2) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : 2 * (q + 1) * (d + q + 2) ≤ 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 := by
    have e : 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 =
        100 * ((q + 1) * (d + q + 2)) * ((q + 1) ^ 2 * (d + q + 2)) := by ring
    rw [e]
    nlinarith
  have h3 : 1 ≤ (r + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos r)
  have h4 : r ^ 4 ≤ (r + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ r) 4
  have h5 : d ≤ 100 * d * (r + 1) ^ 4 := by nlinarith
  have aux_sym_10106 : r ^ 4 * d ≤ 100 * d * (r + 1) ^ 4 := by nlinarith
  unfold auxDef_4765
  exact ⟨h2.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    Nat.add_le_add_right (h5.trans (Nat.le_add_left _ _)) _,
    aux_sym_10106.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))⟩

theorem aux_le_lem_5683 {C m : ℕ} {L B h : ℝ} (hm : m ≤ C) (aux_sym_9197 : 1 ≤ C) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hC : (C : ℝ) * (L + B) ≤ h) : B + m * L ≤ h := by
  have e1 : (m : ℝ) ≤ C := by exact_mod_cast hm
  have e2 : (1 : ℝ) ≤ C := by exact_mod_cast aux_sym_9197
  nlinarith

theorem log_eq_lem_14 {n : ℤ} (hn : n ≠ 0) : aux_sym_17 n = Real.log |(n : ℝ)| := by
  have h : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  unfold aux_sym_17
  rw [max_eq_right h]

theorem aux_le_lem_2234 (h_step_52281 : auxDef_4380) {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (n : ℕ) :
    aux_sym_2211 (x ^ n) ≤ n * aux_sym_2211 x := by
  induction n with
  | zero =>
    have h := ((h_step_52281 F 1 1).2.2.2.2.2.2.2 1).1
    simp only [Int.cast_one] at h
    simp [h, aux_sym_17]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [(h_step_52281 F (x ^ n) x).1]

theorem finrank_le_of_number_field_lem_14 {F : Type} [Field F] [NumberField F] {q r : ℕ} {B h : ℝ} (hB : 0 ≤ B)
    (hC : (auxDef_4765 (finrank ℚ F) q r : ℝ) * (aux_sym_7133 F + B) ≤ h) :
    1 ≤ aux_sym_7133 F ∧ aux_sym_7133 F ≤ h ∧ 1 ≤ h ∧ B + 2 * (q + 1) * (finrank ℚ F + q + 2) * aux_sym_7133 F ≤ h ∧ r * aux_sym_7133 F ≤ h ∧
      (r : ℝ) ^ 4 * finrank ℚ F * aux_sym_7133 F ≤ h ∧ finrank ℚ F * aux_sym_7133 F + auxDef_12330 (finrank ℚ F) * aux_sym_7133 F ≤ h := by
  have aux_sym_1538 : 1 ≤ finrank ℚ F := Module.finrank_pos
  have aux_sym_9303 : 1 ≤ aux_sym_7133 F := aux_le_lem_4573 F
  obtain ⟨hK1, hK2, h_step_2971⟩ := aux_le_lem_3950 (finrank ℚ F) q r
  have h_step_9145 : 1 ≤ auxDef_4765 (finrank ℚ F) q r := le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) hK1
  have key : ∀ m : ℕ, m ≤ auxDef_4765 (finrank ℚ F) q r → B + m * aux_sym_7133 F ≤ h :=
    fun m hm => aux_le_lem_5683 hm h_step_9145 (by linarith) hB hC
  have h1 := key 1 h_step_9145
  have h2 := key _ hK1
  have h3 := key r (le_trans (Nat.le_self_pow (by norm_num) r) (le_trans (Nat.le_mul_of_pos_right _ aux_sym_1538) h_step_2971))
  have h4 := key _ h_step_2971
  have h5 := key _ hK2
  push_cast at h1 h2 h4 h5
  refine ⟨aux_sym_9303, by linarith, by linarith, h2, by linarith, by linarith, by linarith⟩

theorem le_of_mvpoly_lem_166 (h_step_41594 : AuxNs1152) {F : Type} [Field F] [NumberField F] {q r : ℕ}
    {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} {a b : 𝓞 F} {R : AuxNs5792 F r} (hB : 0 ≤ B) (hR : R.aux_sym_8606 q G a b B)
    (hC : (auxDef_4765 (finrank ℚ F) q r : ℝ) * (aux_sym_7133 F + B) ≤ aux_sym_4157.ht ((a : F) / b)) :
    aux_sym_2211 R.num ≤ 2 * aux_sym_4157.ht ((a : F) / b) ∧ aux_sym_2211 R.den ≤ 2 * aux_sym_4157.ht ((a : F) / b) ∧
      aux_sym_2211 (R.aux_sym_42 G) ≤ (2 * q + 1) * aux_sym_4157.ht ((a : F) / b) := by
  set d : ℕ := finrank ℚ F with h_step_42880
  set h : ℝ := aux_sym_4157.ht ((a : F) / b) with h_step_20419
  set L : ℝ := aux_sym_7133 F with h_step_16739
  obtain ⟨aux_sym_9303, h_step_56133, -, hk, -, -, -⟩ := finrank_le_of_number_field_lem_14 hB hC
  have hnum : aux_sym_2211 R.num ≤ 2 * h := by
    have h1 : aux_sym_2211 R.num ≤ h + L + Real.log ((d : ℝ) + q + 1) := hR.finrank_log_fld
    have h2 : Real.log ((d : ℝ) + q + 1) ≤ (d : ℝ) + q + 1 := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < d + q + 1)
      linarith
    have h3 : (d : ℝ) + q + 2 ≤ 2 * (q + 1) * (d + q + 2) := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ L)
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ d + q + 1) (sub_nonneg.mpr aux_sym_9303)]
  have hden : aux_sym_2211 R.den ≤ 2 * h := by
    have h1 : aux_sym_2211 R.den ≤ h + L := hR.fld_848
    linarith
  refine ⟨hnum, hden, ?_⟩
  have hB' : 0 ≤ B + q * Real.log (2 * ((d : ℝ) + q + 1)) + Real.log ((q : ℝ) + 1) := by
    have l1 : 0 ≤ Real.log (2 * ((d : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
    have aux_sym_1247 : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
    have := mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) l1
    linarith
  have h0 := h_step_41594 F q (R.aux_sym_198 G) _ R.num R.den hR.aux_sym_5556 hB' hR.coeff
  have hmax : max (aux_sym_2211 R.num) (aux_sym_2211 R.den) ≤ 2 * h := max_le hnum hden
  have l1 : Real.log (2 * ((d : ℝ) + q + 1)) ≤ 2 * ((d : ℝ) + q + 1) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * ((d : ℝ) + q + 1))
    linarith
  have aux_sym_1247 : Real.log ((q : ℝ) + 1) ≤ q + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (q : ℝ) + 1)
    linarith
  have e1 := mul_le_mul_of_nonneg_left l1 (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have e2 := mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have aux_sym_7858 : (q : ℝ) * (2 * ((d : ℝ) + q + 1)) + 2 * (q + 1) ≤ 2 * (q + 1) * (d + q + 2) := by nlinarith
  have aux_sym_755 : (2 * (q + 1) * (d + q + 2) : ℝ) ≤ 2 * (q + 1) * (d + q + 2) * L :=
    le_mul_of_one_le_right (by positivity) aux_sym_9303
  show aux_sym_2211 (auxDef_426 (R.aux_sym_198 G) R.num R.den) ≤ _
  linarith

end AuxNs4885

open AuxNs4885 in
theorem aux_lem_2942 : AuxNs4885 := by
  intro h_step_41594 h_step_52281 F _ _ q r K' G B a b R hq hr hB hR hC x
  set d : ℕ := finrank ℚ F with h_step_42880
  set h : ℝ := aux_sym_4157.ht ((a : F) / b) with h_step_20419
  set L : ℝ := aux_sym_7133 F with h_step_16739
  have aux_sym_1538 : 1 ≤ d := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast aux_sym_1538
  have aux_sym_6653 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have h_step_14299 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨aux_sym_9303, h_step_56133, h_step_23650, -, h_step_54832, h_step_15655, h_step_44651⟩ := finrank_le_of_number_field_lem_14 hB hC
  obtain ⟨hnum, hden, hV⟩ := le_of_mvpoly_lem_166 h_step_41594 hB hR hC
  have aux_sym_8602 : 0 ≤ h := by linarith
  have h_step_2204 : 0 ≤ (d : ℝ) * L := by positivity
  have h_step_1230 : 0 ≤ (auxDef_12330 d : ℝ) * L := by positivity
  have h_step_40507 : (d : ℝ) * L ≤ h := by linarith
  have h_step_45546 : (r : ℝ) ^ 4 * L ≤ h := by
    have : (r : ℝ) ^ 4 * L ≤ (r : ℝ) ^ 4 * d * L := by
      have := mul_le_mul_of_nonneg_left hdR (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 4)
      nlinarith
    linarith
  have hV0 : 0 ≤ aux_sym_2211 (R.aux_sym_42 G) := (h_step_52281 F (R.aux_sym_42 G) 1).2.2.2.1
  have aux_sym_6804 : 0 ≤ aux_sym_4393 (R.aux_sym_42 G) := ((h_step_52281 F (R.aux_sym_42 G) 1).2.2.2.2.2.1 hR.aux_sym_6685).1
  have h_step_44478 : aux_sym_4393 (R.aux_sym_42 G) ≤ d * aux_sym_2211 (R.aux_sym_42 G) := ((h_step_52281 F (R.aux_sym_42 G) 1).2.2.2.2.2.1 hR.aux_sym_6685).2
  have hr0 : (0 : ℝ) < r := by linarith
  have h_step_29826 : aux_sym_2211 R.beta ≤ (2 * q + 2) * h := by
    have h1 : aux_sym_2211 R.beta ≤ (aux_sym_2211 (R.aux_sym_42 G) - aux_sym_4393 (R.aux_sym_42 G) / d) / r + d * L := hR.finrank_fld_3
    have h2 : (aux_sym_2211 (R.aux_sym_42 G) - aux_sym_4393 (R.aux_sym_42 G) / d) / r ≤ aux_sym_2211 (R.aux_sym_42 G) := by
      rw [div_le_iff₀ hr0]
      have : 0 ≤ aux_sym_4393 (R.aux_sym_42 G) / d := div_nonneg aux_sym_6804 (by positivity)
      nlinarith
    linarith
  have h_step_20283 : aux_sym_2211 (R.aux_sym_42 G * R.zeta ^ r) ≤ (2 * q + 2) * h := by
    have h1 : aux_sym_2211 (R.aux_sym_42 G * R.zeta ^ r) ≤ aux_sym_4393 (R.aux_sym_42 G) / d + r * L := hR.finrank_fld
    have h2 : aux_sym_4393 (R.aux_sym_42 G) / d ≤ aux_sym_2211 (R.aux_sym_42 G) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have h_step_42851 : R.beta ≠ 0 := by
    intro h0
    have e := hR.aux_sym_3679
    rw [h0, mul_zero] at e
    exact hR.fld_798.1 (Int.cast_eq_zero.mp e.symm)
  have h_step_1297 : aux_sym_2211 R.zeta ≤ (1 + ((d : ℝ) - 1) * (2 * q + 2)) * h := by
    have h1 := (h_step_52281 F R.zeta R.beta).2.2.2.2.1 h_step_42851
    rw [hR.aux_sym_3679, ((h_step_52281 F 0 0).2.2.2.2.2.2.2 _).1, log_eq_lem_14 hR.fld_798.1] at h1
    have h2 : Real.log |(R.fld_1189 : ℝ)| ≤ d * L := hR.aux_sym_9106
    have h3 := mul_le_mul_of_nonneg_left h_step_29826 aux_sym_6653
    linarith
  have hP : (∏ j, R.part j ^ ex r j) ≠ 0 := by
    intro h0
    have e := hR.split
    rw [h0, zero_mul] at e
    exact mul_ne_zero (Int.cast_ne_zero.mpr hR.fld_798.2.1) hR.aux_sym_6685 e
  have hPs : aux_sym_2211 (∏ j, R.part j ^ ex r j) ≤ (2 * q + 2) * h := by
    have h1 : aux_sym_2211 (∏ j, R.part j ^ ex r j) ≤ aux_sym_2211 (R.aux_sym_42 G) + (r : ℝ) ^ 4 * L :=
      hR.fld_2691 _ (fun _ => le_rfl)
    linarith
  have h_step_12352 : aux_sym_2211 R.aux_sym_5108 ≤ (d * (2 * q + 2)) * h := by
    have h1 := (h_step_52281 F R.aux_sym_5108 _).2.2.2.2.1 hP
    rw [show R.aux_sym_5108 * ∏ j, R.part j ^ ex r j = R.aux_sym_8073 * R.aux_sym_42 G by
      rw [mul_comm]; exact hR.split.symm] at h1
    have h2 := (h_step_52281 F (R.aux_sym_8073 : 𝓞 F) (R.aux_sym_42 G)).1
    rw [((h_step_52281 F 0 0).2.2.2.2.2.2.2 _).1, log_eq_lem_14 hR.fld_798.2.1] at h2
    have h3 : Real.log |(R.aux_sym_8073 : ℝ)| ≤ (r : ℝ) ^ 4 * d * L := hR.finrank_log_fld_2
    have h5 := mul_le_mul_of_nonneg_left hPs aux_sym_6653
    linarith
  have aux_sym_11019 : ∀ j, aux_sym_2211 (R.part j) ≤ (2 * q + 2) * h := by
    intro j
    have hk : ∀ i, (Pi.single j 1 : Fin (r ^ 2 + 1) → ℕ) i ≤ ex r i := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp only [Pi.single_eq_same, ex]
        split_ifs with hj0
        · omega
        · exact Nat.one_le_iff_ne_zero.mpr (fun e => hj0 (Fin.ext (by simp [e])))
      · simp [hij]
    have h1 := hR.fld_2691 _ hk
    have e : ∏ i, R.part i ^ (Pi.single j 1 : Fin (r ^ 2 + 1) → ℕ) i = R.part j := by
      simp [Pi.single_apply, pow_ite]
    rw [e] at h1
    linarith
  have hlead : aux_sym_2211 (R.num ^ K' * R.aux_sym_5421) ≤ (2 * K' + (2 * q + 2)) * h := by
    have h1 := (h_step_52281 F (R.num ^ K') R.aux_sym_5421).1
    have h2 := aux_le_lem_2234 h_step_52281 R.num K'
    have h3 := mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg K' : (0 : ℝ) ≤ K')
    have h4 : aux_sym_2211 R.aux_sym_5421 ≤ aux_sym_2211 (R.aux_sym_42 G) + (r : ℝ) ^ 4 * L :=
      hR.fld_2691 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    linarith
  have h_step_19997 : aux_sym_2211 R.aux_sym_1180 ≤ (2 * d + 1) * h := by
    have h1 : aux_sym_2211 R.aux_sym_1180 ≤ d * aux_sym_2211 R.den + auxDef_12330 d * L := hR.finrank_fld_2
    have h2 := mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    linarith
  have h_step_38858 : aux_sym_2211 R.aux_sym_2686 ≤ (4 * d + 3) * h := by
    have e : R.aux_sym_2686 * R.den = R.fld_1899 + -(R.aux_sym_1180 * R.num) := by
      rw [← hR.aux_sym_1393]
      ring
    have h1 := (h_step_52281 F R.aux_sym_2686 R.den).2.2.2.2.1 hR.aux_sym_3930
    rw [e] at h1
    have h2 := (h_step_52281 F (R.fld_1899 : 𝓞 F) (-(R.aux_sym_1180 * R.num))).2.1
    rw [(h_step_52281 F (R.aux_sym_1180 * R.num) 0).2.2.1, ((h_step_52281 F 0 0).2.2.2.2.2.2.2 _).1,
      log_eq_lem_14 hR.fld_798.2.2.1] at h2
    have h3 := (h_step_52281 F R.aux_sym_1180 R.num).1
    have h4 : Real.log |(R.fld_1899 : ℝ)| ≤
        Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) + auxDef_12330 d * L := hR.log_fld_6
    have h5 : Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) ≤ d * L := hR.finrank_ideal_fld
    have hm0 : 0 ≤ aux_sym_2211 (R.aux_sym_1180 * R.num) := (h_step_52281 F (R.aux_sym_1180 * R.num) 1).2.2.2.1
    have h_step_46413 : 0 ≤ Real.log |(R.fld_1899 : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs hR.fld_798.2.2.1)
    have aux_sym_10106 := max_le_add_of_nonneg h_step_46413 hm0
    have h7 := mul_le_mul_of_nonneg_left hden aux_sym_6653
    linarith
  have h_step_49406 : 3 * (d : ℝ) ≤ d * q := by nlinarith
  have h_step_8192 : (q : ℝ) ≤ d * q := by nlinarith
  have hK0 : (0 : ℝ) ≤ K' := Nat.cast_nonneg K'
  have bound : ∀ y : 𝓞 F, ∀ c : ℝ, aux_sym_2211 y ≤ c * h → c ≤ 2 * K' + 9 * d * q →
      aux_sym_2211 y ≤ (2 * K' + 9 * d * q) * h :=
    fun y c hy hc => hy.trans (mul_le_mul_of_nonneg_right hc aux_sym_8602)
  rcases x with i | j
  · fin_cases i
    · exact bound _ _ hnum (by nlinarith only [h_step_49406, h_step_8192, hK0, h_step_14299, hdR])
    · exact bound _ _ hden (by nlinarith only [h_step_49406, h_step_8192, hK0, h_step_14299, hdR])
    · exact bound _ _ h_step_29826 (by nlinarith only [h_step_49406, h_step_8192, hK0, h_step_14299, hdR])
    · exact bound _ _ h_step_20283 (by nlinarith only [h_step_49406, h_step_8192, hK0, h_step_14299, hdR])
    · exact bound _ _ h_step_1297 (by nlinarith only [h_step_49406, h_step_8192, hK0, h_step_14299, hdR])
    · exact bound _ _ h_step_12352 (by nlinarith only [h_step_49406, h_step_8192, hK0, h_step_14299, hdR])
    · exact bound _ _ hlead (by nlinarith only [h_step_49406, h_step_8192, hK0, h_step_14299, hdR])
    · exact bound _ _ h_step_19997 (by nlinarith only [h_step_49406, h_step_8192, hK0, h_step_14299, hdR])
    · exact bound _ _ h_step_38858 (by nlinarith only [h_step_49406, h_step_8192, hK0, h_step_14299, hdR])
  · exact bound _ _ (aux_sym_11019 j) (by nlinarith only [h_step_49406, h_step_8192, hK0, h_step_14299, hdR])

end aux_sym_5167.AuxNs477

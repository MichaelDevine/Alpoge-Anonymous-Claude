module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Measure.MeasurableGaloisNumberField
public import Proofs.Galois.GaloisNumberFieldAlgHomLe47
public import Proofs.Galois.GaloisNumberFieldFinrank2
public import Proofs.Galois.GaloisNumberFieldNnreal14
public import Proofs.Galois.GaloisNumberFieldZmodLe4
public import Proofs.Measure.MeasureGaloisNumberFieldLe179

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem AuxNs3715.aux_eq_zero_lem_1461 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 →
      (R.auxDef_9476 X).aux_sym_181 = 0 ∧ (R.aux_sym_4146 X aux_sym_7894).aux_sym_181 = 0 ∧ (R.aux_sym_4354 X aux_sym_7894).aux_sym_181 = 0 ∧
      (∀ v : R.supp → Fin AuxStruct101.I → AuxNs3964.AuxNs4072 L, (∀ p b, (R.L' p).auxDef_13387 AuxStruct101.aux_sym_3042 (AuxStruct101.aux_sym_2818 p.1) (v p b)) →
        ∀ p : R.supp, (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894).aux_sym_181 = 0) ∧
      aux_sym_2804 (R.auxDef_9476 X ⊞₂ R.aux_sym_4146 X aux_sym_7894) ^ 2 ≤ AuxStruct101.I * AuxStruct101.x ^ 4 ∧ aux_sym_2804 (R.aux_sym_4354 X aux_sym_7894) ^ 2 ≤ AuxStruct101.I * AuxStruct101.x ^ 4 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hc₁⟩ := AuxNs1279.aux_sym_939 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, hc₂⟩ := AuxNs1279.aux_sym_244 (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun h_step_22687 h_step_21470 aux_sym_10075 aux_sym_1105 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₁ h_step_22687 (le_of_max_le_left h_step_21470) aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₂, hx₂⟩ := hc₂ h_step_22687 (le_of_max_le_right h_step_21470) aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₃, hx₃⟩ := Filter.eventually_atTop.1
    ((Real.isLittleO_pow_log_id_atTop (n := 3)).bound (c := 1 / (3 * |B| + 1)) (by positivity))
  obtain ⟨x₄, h_step_11152⟩ := Filter.eventually_atTop.1
    ((Real.isLittleO_pow_log_id_atTop (n := 3)).bound (c := 1 / (32 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * aux_sym_10075 *
      |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))| *
      |6 + 2 * ((a + 12) * cH + 10 * (a + 8))| + 1)) (by positivity))
  refine ⟨max (max x₄ (16 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * |6 + 2 * ((a + 12) * cH + 10 * (a + 8))|))
    (max (max x₁ x₂) (max (max 3 x₃) (2 * Fintype.card (L ≃ₐ[ℚ] L) * (6 + 2 * ((a + 12) * cH + 10 * (a + 8)))))),
    fun AuxStruct101 R hx X aux_sym_7894 h_step_4137 => ?_⟩
  have h_step_14239 := le_of_max_le_left hx
  replace hx := le_of_max_le_right hx
  have hxd : 2 * Fintype.card (L ≃ₐ[ℚ] L) * (6 + 2 * ((a + 12) * cH + 10 * (a + 8))) ≤ AuxStruct101.x :=
    le_trans (le_max_right _ _) (le_of_max_le_right hx)
  replace hx : max (max x₁ x₂) (max 3 x₃) ≤ AuxStruct101.x :=
    max_le (le_of_max_le_left hx) (le_trans (le_max_left _ _) (le_of_max_le_right hx))
  have hx3 : (3 : ℝ) ≤ AuxStruct101.x := le_trans (le_max_left _ _) (le_of_max_le_right hx)
  have h_step_47863 : x₃ ≤ AuxStruct101.x := le_trans (le_max_right _ _) (le_of_max_le_right hx)
  have hT := hx₁ AuxStruct101 R (le_trans (le_max_left _ _) (le_of_max_le_left hx))
  have hS := hx₂ AuxStruct101 R (le_trans (le_max_right _ _) (le_of_max_le_left hx))
  have hx1 : (1 : ℝ) ≤ AuxStruct101.x := by linarith
  have aux_sym_5417 : 0 ≤ Real.log AuxStruct101.x := Real.log_nonneg hx1
  have h_step_51966 : Real.log AuxStruct101.x ≤ AuxStruct101.x := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
  have aux_sym_1714 : AuxStruct101.x * Real.log AuxStruct101.x ^ 2 ≤ AuxStruct101.x ^ 3 := by
    have : Real.log AuxStruct101.x ^ 2 ≤ AuxStruct101.x ^ 2 := pow_le_pow_left₀ aux_sym_5417 h_step_51966 2
    nlinarith
  have h1 : 1 ≤ AuxStruct101.aux_sym_3042 := by
    show 1 ≤ ⌈AuxStruct101.x * Real.log AuxStruct101.x ^ 2⌉₊
    have hl : 0 < Real.log AuxStruct101.x := Real.log_pos (by linarith)
    exact Nat.one_le_iff_ne_zero.2 (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  have h2 : AuxStruct101.aux_sym_3042 ≤ R.sc'.n := by
    rw [R.n'_eq]
    apply Nat.ceil_mono
    have aux_sym_2439 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.prime_fld_3.one_lt.le)
    have hxp : AuxStruct101.x ^ (3 : ℝ) ≤ AuxStruct101.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.fld_404])
    have h3 : AuxStruct101.x ^ (3 : ℝ) = AuxStruct101.x ^ 3 := by exact_mod_cast Real.rpow_natCast AuxStruct101.x 3
    have hpos : 0 ≤ AuxStruct101.x ^ (4 * (a + 30)) := Real.rpow_nonneg (by linarith) _
    calc AuxStruct101.x * Real.log AuxStruct101.x ^ 2 ≤ AuxStruct101.x ^ 3 := aux_sym_1714
      _ = AuxStruct101.x ^ (3 : ℝ) := h3.symm
      _ ≤ AuxStruct101.x ^ (4 * (a + 30)) := hxp
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * AuxStruct101.x ^ (4 * (a + 30)) := le_mul_of_one_le_left hpos aux_sym_2439
      _ ≤ R.Z := R.alg_hom_card_fld
  have hlo : (1 : ℝ) ≤ AuxStruct101.sc.lo := by
    have aux_sym_1266 : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.aux_sym_5516
    have hh : (1 : ℝ) ≤ AuxStruct101.h := le_trans (one_le_pow₀ aux_sym_1266) R.fld_2191
    have aux_sym_9572 : (1 : ℝ) ≤ AuxStruct101.sc.T := le_trans (by norm_num) AuxStruct101.sc.aux_sym_5686
    exact le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hh aux_sym_9572)) AuxStruct101.aux_sym_4392.aux_sym_4805
  have h_step_22689 : (R.q' : ℝ) ≤ AuxStruct101.q := by
    have hc : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ AuxStruct101.sc.n := by simp [AuxNs3715.q']
    have h_step_53183 : (0 : ℝ) ≤ R.q' := Nat.cast_nonneg _
    have h_step_27671 : (1 : ℝ) ≤ AuxStruct101.sc.lo ^ 3 := one_le_pow₀ hlo
    calc (R.q' : ℝ) ≤ R.q' * AuxStruct101.sc.lo ^ 3 := le_mul_of_one_le_right h_step_53183 h_step_27671
      _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ AuxStruct101.sc.n * AuxStruct101.sc.lo ^ 3 := by rw [hc]
      _ ≤ AuxStruct101.q := R.fld_1505
  have aux_sym_1266 : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.aux_sym_5516
  have hZT : R.Z ≤ R.sc'.T := by
    rw [R.fld_380]
    rcases Nat.eq_zero_or_pos aux_sym_10075 with h0 | h0
    · subst h0
      have := R.sc'.aux_sym_5686
      rw [R.fld_380, pow_zero] at this
      norm_num at this
    · exact le_self_pow₀ aux_sym_1266 h0.ne'
  have h_step_29461 : (Fintype.card AuxStruct101.w.D : ℝ) * (2 * AuxStruct101.x ^ 2) ≤ R.Z := by
    have hd : Fintype.card AuxStruct101.w.D = Fintype.card (L ≃ₐ[ℚ] L) := AuxNs6602.alg_hom_card_eq_lem_2 AuxStruct101.w.toAuxStruct6
    rw [hd]
    set d := Fintype.card (L ≃ₐ[ℚ] L)
    have aux_sym_5488 : (d : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * d) := by
      have h2 : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast (Nat.lt_two_pow_self).le
      have aux_sym_5010 : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_3.two_le
      calc (d : ℝ) ≤ (2 : ℝ) ^ d := h2
        _ ≤ (2 : ℝ) ^ (10 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (R.q₀ : ℝ) ^ (10 * d) := pow_le_pow_left₀ (by norm_num) aux_sym_5010 _
    have hx2 : 2 * AuxStruct101.x ^ 2 ≤ AuxStruct101.x ^ (4 * (a + 30)) := by
      have hxp : AuxStruct101.x ^ (3 : ℝ) ≤ AuxStruct101.x ^ (4 * (a + 30)) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.fld_404])
      have h3 : AuxStruct101.x ^ (3 : ℝ) = AuxStruct101.x ^ 3 := by exact_mod_cast Real.rpow_natCast AuxStruct101.x 3
      have h23 : 2 * AuxStruct101.x ^ 2 ≤ AuxStruct101.x ^ 3 := by nlinarith
      calc 2 * AuxStruct101.x ^ 2 ≤ AuxStruct101.x ^ 3 := h23
        _ = AuxStruct101.x ^ (3 : ℝ) := h3.symm
        _ ≤ AuxStruct101.x ^ (4 * (a + 30)) := hxp
    calc (d : ℝ) * (2 * AuxStruct101.x ^ 2) ≤ (R.q₀ : ℝ) ^ (10 * d) * AuxStruct101.x ^ (4 * (a + 30)) :=
          mul_le_mul aux_sym_5488 hx2 (by positivity) (by positivity)
      _ ≤ R.Z := R.alg_hom_card_fld
  have hlq : Real.log AuxStruct101.q ≤ 2 * AuxStruct101.x ^ 2 := AuxStruct101.aux_sym_1894
  have hA2 : (Fintype.card AuxStruct101.w.D : ℝ) * Real.log AuxStruct101.q ≤ R.sc'.T := by
    have : (Fintype.card AuxStruct101.w.D : ℝ) * Real.log AuxStruct101.q ≤ (Fintype.card AuxStruct101.w.D : ℝ) * (2 * AuxStruct101.x ^ 2) :=
      mul_le_mul_of_nonneg_left hlq (Nat.cast_nonneg _)
    linarith
  have hA' : ∀ p : R.supp, aux_sym_7570 AuxStruct101.w R.sc' AuxStruct101.aux_sym_3042 R.q' := by
    intro p
    refine ⟨?_, ?_⟩
    · have hSd := (hS.1 p).2.1.1
      have h_step_42166 : (1 : ℝ) ≤ ((R.L' p).Υ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have aux_sym_7560 : R.sc'.lo ^ 2 ≤ ((R.L' p).Υ : ℝ) := by
        have := (R.pl p.1 p.2).fld_1571
        simpa [AuxNs3964.Υ, AuxNs3715.L', AuxNs3715.aux_decl_367, AuxNs1355.logSqrtDef_10] using this
      have h_step_50089 : (1 : ℝ) ≤ R.sc'.lo := by rw [R.fld_2492]; exact hlo
      have h_step_55298 : R.sc'.lo ≤ ((R.L' p).Υ : ℝ) ^ 2 := by nlinarith
      rcases le_or_gt 0 (R.sc'.Y ^ AuxStruct101.aux_sym_3042) with hY | hY
      · exact le_trans (mul_le_mul_of_nonneg_left h_step_55298 hY) hSd
      · have : R.sc'.Y ^ AuxStruct101.aux_sym_3042 * R.sc'.lo ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hY.le (by linarith)
        exact le_trans this (Nat.cast_nonneg _)
    · have hpos : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have : Real.log R.q' ≤ Real.log AuxStruct101.q := Real.log_le_log hpos h_step_22689
      have : (Fintype.card AuxStruct101.w.D : ℝ) * Real.log R.q' ≤ (Fintype.card AuxStruct101.w.D : ℝ) * Real.log AuxStruct101.q :=
        mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
      linarith
  have hA : aux_sym_7570 AuxStruct101.w R.sc' AuxStruct101.aux_sym_3042 AuxStruct101.q := by
    refine ⟨?_, hA2⟩
    rw [R.Y'_eq, R.fld_2492]
    set m := AuxStruct101.aux_sym_3042
    set Y := AuxStruct101.sc.Y
    set lo := AuxStruct101.sc.lo
    have aux_sym_2439 : (0 : ℝ) ≤ AuxStruct101.q := Nat.cast_nonneg _
    have h_step_2772 : lo ^ 3 ≤ AuxStruct101.q := by
      have h_step_48525 : (1 : ℝ) ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ AuxStruct101.sc.n :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast R.prime_fld.one_lt.le))
          (one_le_pow₀ (by exact_mod_cast R.prime_fld_3.one_lt.le))
      have h_step_17229 : 0 ≤ lo ^ 3 := by positivity
      calc lo ^ 3 ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ AuxStruct101.sc.n * lo ^ 3 := le_mul_of_one_le_left h_step_17229 h_step_48525
        _ ≤ AuxStruct101.q := R.fld_1505
    have h_step_2030 : 3 * B * Real.log AuxStruct101.x ^ 3 ≤ AuxStruct101.x := by
      have h := hx₃ AuxStruct101.x h_step_47863
      simp only [Real.norm_eq_abs, id] at h
      rw [abs_of_nonneg (show 0 ≤ Real.log AuxStruct101.x ^ 3 by positivity),
        abs_of_nonneg (show (0 : ℝ) ≤ AuxStruct101.x by linarith)] at h
      have hB : 3 * B ≤ 3 * |B| := by linarith [le_abs_self B]
      have h_step_27671 : 0 ≤ Real.log AuxStruct101.x ^ 3 := by positivity
      have hc : 3 * |B| * (1 / (3 * |B| + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      calc 3 * B * Real.log AuxStruct101.x ^ 3 ≤ 3 * |B| * Real.log AuxStruct101.x ^ 3 := mul_le_mul_of_nonneg_right hB h_step_27671
        _ ≤ 3 * |B| * (1 / (3 * |B| + 1) * AuxStruct101.x) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = (3 * |B| * (1 / (3 * |B| + 1))) * AuxStruct101.x := by ring
        _ ≤ 1 * AuxStruct101.x := mul_le_mul_of_nonneg_right hc (by linarith)
        _ = AuxStruct101.x := one_mul _
    have aux_sym_2961 : 1 ≤ Real.log AuxStruct101.x := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hm : (m : ℝ) ≤ 2 * AuxStruct101.x * Real.log AuxStruct101.x ^ 2 := by
      have hc := Nat.ceil_lt_add_one (show 0 ≤ AuxStruct101.x * Real.log AuxStruct101.x ^ 2 by positivity)
      have : 1 ≤ AuxStruct101.x * Real.log AuxStruct101.x ^ 2 := by nlinarith
      show ((⌈AuxStruct101.x * Real.log AuxStruct101.x ^ 2⌉₊ : ℕ) : ℝ) ≤ _
      linarith
    have h_step_7959 : AuxStruct101.x ^ 2 ≤ Real.log AuxStruct101.q := AuxStruct101.log_fld_26
    have aux_sym_4200 : 3 * (m : ℝ) * Real.log |Y| ≤ 2 * Real.log AuxStruct101.q := by
      rw [Real.log_abs]
      have hY := AuxStruct101.aux_sym_4392.log_fld_51
      rcases le_or_gt B 0 with hB | hB
      · have : Real.log Y ≤ 0 := le_trans hY (mul_nonpos_of_nonpos_of_nonneg hB aux_sym_5417)
        have : 3 * (m : ℝ) * Real.log Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) this
        nlinarith
      · calc 3 * (m : ℝ) * Real.log Y ≤ 3 * (m : ℝ) * (B * Real.log AuxStruct101.x) :=
              mul_le_mul_of_nonneg_left hY (by positivity)
          _ ≤ 3 * (2 * AuxStruct101.x * Real.log AuxStruct101.x ^ 2) * (B * Real.log AuxStruct101.x) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 2 * AuxStruct101.x * (3 * B * Real.log AuxStruct101.x ^ 3) := by ring
          _ ≤ 2 * AuxStruct101.x * AuxStruct101.x := mul_le_mul_of_nonneg_left h_step_2030 (by positivity)
          _ ≤ 2 * Real.log AuxStruct101.q := by nlinarith
    rcases le_or_gt (Y ^ m * lo) 0 with hneg | hpos
    · exact le_trans hneg aux_sym_2439
    · have h_step_33655 : Y ≠ 0 := by
        rintro h0
        rw [h0, zero_pow (by omega), zero_mul] at hpos
        exact lt_irrefl _ hpos
      have h_step_46113 : |Y| ^ (3 * m) ≤ (AuxStruct101.q : ℝ) ^ 2 := by
        have h_step_27044 : (0 : ℝ) < AuxStruct101.q := by
          have : (1 : ℝ) ≤ AuxStruct101.q := by
            have := Real.add_one_le_exp (Real.log AuxStruct101.q)
            have aux_sym_1386 : (0 : ℝ) < Real.log AuxStruct101.q := by nlinarith
            exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h => by simp [h] at aux_sym_1386)
          linarith
        rw [← Real.exp_log (pow_pos (abs_pos.2 h_step_33655) _), ← Real.exp_log (pow_pos h_step_27044 2)]
        apply Real.exp_le_exp.2
        rw [Real.log_pow, Real.log_pow]
        push_cast
        linarith
      have h_step_32201 : (Y ^ m * lo) ^ 3 ≤ (AuxStruct101.q : ℝ) ^ 3 := by
        have h_step_48525 : (Y ^ m) ^ 3 ≤ |Y| ^ (3 * m) := by
          rw [← pow_mul, mul_comm m 3]
          exact le_trans (le_abs_self _) (by rw [abs_pow])
        have h_step_54627 : 0 ≤ lo := by linarith
        calc (Y ^ m * lo) ^ 3 = (Y ^ m) ^ 3 * lo ^ 3 := by ring
          _ ≤ |Y| ^ (3 * m) * lo ^ 3 := mul_le_mul_of_nonneg_right h_step_48525 (by positivity)
          _ ≤ (AuxStruct101.q : ℝ) ^ 2 * AuxStruct101.q := mul_le_mul h_step_46113 h_step_2772 (by positivity) (by positivity)
          _ = (AuxStruct101.q : ℝ) ^ 3 := by ring
      exact le_of_pow_le_pow_left₀ (by norm_num) aux_sym_2439 h_step_32201
  have aux_sym_4641 : aux_sym_2804 (R.aux_sym_4354 X aux_sym_7894) ^ 2 ≤ AuxStruct101.I * AuxStruct101.x ^ 4 := by
    have hQq : (Q : ℝ) ^ R.r' ≤ AuxStruct101.q := by
      have h_step_48525 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ AuxStruct101.sc.n * AuxStruct101.sc.lo ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast R.prime_fld_3.one_lt.le)) (one_le_pow₀ hlo)
      have h_step_17208 : (0 : ℝ) ≤ (Q : ℝ) ^ R.r' := by positivity
      calc (Q : ℝ) ^ R.r' ≤ (Q : ℝ) ^ R.r' * ((R.q₀ : ℝ) ^ AuxStruct101.sc.n * AuxStruct101.sc.lo ^ 3) := le_mul_of_one_le_right h_step_17208 h_step_48525
        _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ AuxStruct101.sc.n * AuxStruct101.sc.lo ^ 3 := by ring
        _ ≤ AuxStruct101.q := R.fld_1505
    set k := (a + 12) * cH + 10 * (a + 8) with hk
    have aux_sym_6142 : 0 ≤ k := by have := R.fld_404; positivity
    have hpc := R.aux_lem_18852 aux_sym_6142 hx1 R.fld_2985
    have hN : (AuxStruct101.N : ℝ) ≤ AuxStruct101.I * AuxStruct101.x := AuxNs3715.aux_le_lem_3559
    have hP : (Fintype.card R.AuxStruct203 : ℝ) = AuxStruct101.N + AuxStruct101.I * R.aux_decl_444 := by
      rw [show Fintype.card R.AuxStruct203 = AuxStruct101.N + AuxStruct101.I * R.aux_decl_444 by simp [AuxNs3715.AuxStruct203]]; push_cast; ring
    have hd : (Fintype.card AuxStruct101.w.D : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
      exact_mod_cast AuxNs6602.alg_hom_card_eq_lem_2 AuxStruct101.w.toAuxStruct6
    have hI : (1 : ℝ) ≤ AuxStruct101.I := by exact_mod_cast R.I_pos
    set d : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)
    have aux_sym_6653 : 0 ≤ d := Nat.cast_nonneg _
    have hsum : (AuxStruct101.I : ℝ) + Fintype.card R.AuxStruct203 ≤ AuxStruct101.I * ((6 + 2 * k) * AuxStruct101.x) := by
      rw [hP]
      have : (AuxStruct101.I : ℝ) * R.aux_decl_444 ≤ AuxStruct101.I * (2 * k * AuxStruct101.x + 4) := mul_le_mul_of_nonneg_left hpc (by linarith)
      linarith [mul_le_mul_of_nonneg_left hx1 (show (0 : ℝ) ≤ AuxStruct101.I by linarith)]
    have h_step_49658 : 0 ≤ Real.log AuxStruct101.q := le_trans (by positivity) AuxStruct101.log_fld_26
    calc aux_sym_2804 (R.aux_sym_4354 X aux_sym_7894) ^ 2 ≤ ((AuxStruct101.I : ℝ) + Fintype.card R.AuxStruct203) * Fintype.card AuxStruct101.w.D * Real.log AuxStruct101.q :=
          R.log_card_le_lem_62 h_step_4137 hQq
      _ ≤ (AuxStruct101.I * ((6 + 2 * k) * AuxStruct101.x)) * d * (2 * AuxStruct101.x ^ 2) := by
          rw [hd]
          apply mul_le_mul (mul_le_mul_of_nonneg_right hsum aux_sym_6653) hlq h_step_49658 (by positivity)
      _ = AuxStruct101.I * AuxStruct101.x ^ 3 * (2 * d * (6 + 2 * k)) := by ring
      _ ≤ AuxStruct101.I * AuxStruct101.x ^ 3 * AuxStruct101.x := mul_le_mul_of_nonneg_left hxd (by positivity)
      _ = AuxStruct101.I * AuxStruct101.x ^ 4 := by ring
  refine ⟨R.aux_eq_zero_lem_333 h_step_4137 hT hA, R.aux_eq_zero_lem_1838 h_step_4137, R.aux_eq_zero_lem_1629 h_step_4137,
    fun v aux_sym_6589 p => R.aux_eq_zero_lem_1595 h_step_4137 h1 h2 (hA' p) p (v p) (aux_sym_6589 p), ?_, ?_⟩
  · have h_step_28230 : x₄ ≤ AuxStruct101.x := le_trans (le_max_left _ _) h_step_14239
    have h_step_49250 : 16 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * |6 + 2 * ((a + 12) * cH + 10 * (a + 8))| ≤ AuxStruct101.x :=
      le_trans (le_max_right _ _) h_step_14239
    have hx0 : (0 : ℝ) < AuxStruct101.x := by linarith
    have hI : (0 : ℝ) ≤ AuxStruct101.I := Nat.cast_nonneg _
    have h_step_1054 : (0 : ℝ) < R.Z := by linarith [R.aux_sym_5516]
    have h_step_55398 : Real.log R.Z ≤
        40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) * Real.log AuxStruct101.x := by
      have := Real.log_le_log h_step_1054 R.aux_sym_3820
      rwa [Real.log_rpow hx0] at this
    have hY := R.alg_hom_log_le_lem_4 h_step_4137 hT hA
    have h_step_44322 := R.log_card_le_lem_77 h_step_4137
    have h_step_45764 : (Fintype.card AuxStruct101.w.D : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
      exact_mod_cast AuxNs6602.alg_hom_card_eq_lem_2 AuxStruct101.w.toAuxStruct6
    rw [h_step_45764] at h_step_44322
    have ha0 := R.fld_404
    set k := (a + 12) * cH + 10 * (a + 8) with hk
    have aux_sym_6142 : 0 ≤ k := by positivity
    have hpc := R.aux_lem_18852 aux_sym_6142 hx1 R.fld_2985
    have hN : (AuxStruct101.N : ℝ) ≤ AuxStruct101.I * AuxStruct101.x := AuxNs3715.aux_le_lem_3559
    have hP : (Fintype.card R.AuxStruct203 : ℝ) = AuxStruct101.N + AuxStruct101.I * R.aux_decl_444 := by
      rw [show Fintype.card R.AuxStruct203 = AuxStruct101.N + AuxStruct101.I * R.aux_decl_444 by simp [AuxNs3715.AuxStruct203]]; push_cast; ring
    have h_step_39703 : (Fintype.card R.AuxStruct203 : ℝ) ≤ AuxStruct101.I * ((6 + 2 * k) * AuxStruct101.x) := by
      rw [hP]
      have : (AuxStruct101.I : ℝ) * R.aux_decl_444 ≤ AuxStruct101.I * (2 * k * AuxStruct101.x + 4) := mul_le_mul_of_nonneg_left hpc hI
      linarith [mul_le_mul_of_nonneg_left hx1 hI]
    set d : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with h_step_14440
    have aux_sym_1538 : (1 : ℝ) ≤ d := by rw [h_step_14440]; exact_mod_cast Fintype.card_pos
    set M := 40 * d * ((a + 12) * cH + 11 * (a + 31)) with hM
    have aux_sym_6653 : (0 : ℝ) ≤ d := by linarith
    have aux_sym_7333 : 0 ≤ M := by rw [hM]; positivity
    set aux_sym_10357 := 6 + 2 * k with h_step_16383
    have h_step_12190 : 0 ≤ aux_sym_10357 := by linarith
    rw [abs_of_nonneg h_step_12190] at h_step_49250
    have aux_sym_2961 : 1 ≤ Real.log AuxStruct101.x := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have aux_sym_1714 : (AuxStruct101.aux_sym_3042 : ℝ) ≤ 2 * AuxStruct101.x * Real.log AuxStruct101.x ^ 2 := by
      have hc := Nat.ceil_lt_add_one (show 0 ≤ AuxStruct101.x * Real.log AuxStruct101.x ^ 2 by positivity)
      have : 1 ≤ AuxStruct101.x * Real.log AuxStruct101.x ^ 2 := one_le_mul_of_one_le_of_one_le hx1 (one_le_pow₀ aux_sym_2961)
      show ((⌈AuxStruct101.x * Real.log AuxStruct101.x ^ 2⌉₊ : ℕ) : ℝ) ≤ _
      linarith
    have h_step_8625 : Real.log R.sc'.T ≤ aux_sym_10075 * M * Real.log AuxStruct101.x := by
      rw [R.fld_380, Real.log_pow]
      calc (aux_sym_10075 : ℝ) * Real.log R.Z ≤ aux_sym_10075 * (M * Real.log AuxStruct101.x) := mul_le_mul_of_nonneg_left h_step_55398 (Nat.cast_nonneg _)
        _ = _ := by ring
    have h_step_9145 : 0 < 32 * d * aux_sym_10075 * M * aux_sym_10357 + 1 := by
      have : 0 ≤ 32 * d * aux_sym_10075 * M * aux_sym_10357 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) aux_sym_7333) h_step_12190
      linarith
    have aux_sym_2909 : (32 * d * aux_sym_10075 * M * aux_sym_10357 + 1) * Real.log AuxStruct101.x ^ 3 ≤ AuxStruct101.x := by
      have h := h_step_11152 AuxStruct101.x h_step_28230
      simp only [Real.norm_eq_abs, id] at h
      rw [abs_of_nonneg (show 0 ≤ Real.log AuxStruct101.x ^ 3 by positivity), abs_of_nonneg hx0.le, abs_of_nonneg aux_sym_7333,
        abs_of_nonneg h_step_12190] at h
      have h' : Real.log AuxStruct101.x ^ 3 ≤ 1 / (32 * d * aux_sym_10075 * M * aux_sym_10357 + 1) * AuxStruct101.x := h
      calc (32 * d * aux_sym_10075 * M * aux_sym_10357 + 1) * Real.log AuxStruct101.x ^ 3
          ≤ (32 * d * aux_sym_10075 * M * aux_sym_10357 + 1) * (1 / (32 * d * aux_sym_10075 * M * aux_sym_10357 + 1) * AuxStruct101.x) :=
            mul_le_mul_of_nonneg_left h' h_step_9145.le
        _ = AuxStruct101.x := by rw [← mul_assoc, mul_one_div_cancel h_step_9145.ne', one_mul]
    have h_step_37385 : 0 ≤ Real.log R.sc'.T := Real.log_nonneg R.aux_le_lem_6728
    have hu : 16 * aux_sym_10357 * (d * AuxStruct101.aux_sym_3042 * Real.log R.sc'.T) ≤ AuxStruct101.x ^ 2 := by
      have e1 : d * AuxStruct101.aux_sym_3042 * Real.log R.sc'.T ≤ d * (2 * AuxStruct101.x * Real.log AuxStruct101.x ^ 2) * (aux_sym_10075 * M * Real.log AuxStruct101.x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left aux_sym_1714 (by linarith)) h_step_8625 h_step_37385
          (mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (by norm_num) hx0.le) (sq_nonneg _)))
      have h_step_37854 : 0 ≤ 2 * d * aux_sym_10075 * M * AuxStruct101.x :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Nat.cast_nonneg _)) aux_sym_7333) hx0.le
      have aux_sym_7858 : (32 * d * aux_sym_10075 * M * aux_sym_10357 + 1) * (d * AuxStruct101.aux_sym_3042 * Real.log R.sc'.T) ≤ 2 * d * aux_sym_10075 * M * AuxStruct101.x ^ 2 := by
        calc (32 * d * aux_sym_10075 * M * aux_sym_10357 + 1) * (d * AuxStruct101.aux_sym_3042 * Real.log R.sc'.T)
            ≤ (32 * d * aux_sym_10075 * M * aux_sym_10357 + 1) * (2 * d * aux_sym_10075 * M * AuxStruct101.x * Real.log AuxStruct101.x ^ 3) :=
              mul_le_mul_of_nonneg_left (e1.trans_eq (by ring)) h_step_9145.le
          _ = 2 * d * aux_sym_10075 * M * AuxStruct101.x * ((32 * d * aux_sym_10075 * M * aux_sym_10357 + 1) * Real.log AuxStruct101.x ^ 3) := by ring
          _ ≤ 2 * d * aux_sym_10075 * M * AuxStruct101.x * AuxStruct101.x := mul_le_mul_of_nonneg_left aux_sym_2909 h_step_37854
          _ = _ := by ring
      have aux_sym_755 : (32 * d * aux_sym_10075 * M * aux_sym_10357 + 1) * (16 * aux_sym_10357 * (d * AuxStruct101.aux_sym_3042 * Real.log R.sc'.T)) ≤
          (32 * d * aux_sym_10075 * M * aux_sym_10357 + 1) * AuxStruct101.x ^ 2 := by
        have := mul_le_mul_of_nonneg_left aux_sym_7858 (show 0 ≤ 16 * aux_sym_10357 by linarith)
        linarith [sq_nonneg AuxStruct101.x]
      exact le_of_mul_le_mul_left aux_sym_755 h_step_9145
    have h_step_17156 : 16 * aux_sym_10357 ≤ AuxStruct101.x := by linarith [mul_nonneg (sub_nonneg.2 aux_sym_1538) h_step_12190]
    have h_step_23391 : AuxStruct101.x ^ 2 ≤ AuxStruct101.x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
    have h_step_33420 : AuxStruct101.x ^ 3 ≤ AuxStruct101.x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
    have h_step_30466 : aux_sym_10357 * AuxStruct101.x ≤ AuxStruct101.x ^ 4 / 16 := by linarith [mul_le_mul_of_nonneg_right h_step_17156 hx0.le]
    have h_step_36684 : aux_sym_2804 (R.auxDef_9476 X) ^ 2 ≤ AuxStruct101.I * AuxStruct101.x ^ 4 / 8 := by
      calc aux_sym_2804 (R.auxDef_9476 X) ^ 2 ≤ Fintype.card R.AuxStruct203 * (d * AuxStruct101.aux_sym_3042 * Real.log R.sc'.T + 1) := hY
        _ ≤ (AuxStruct101.I * (aux_sym_10357 * AuxStruct101.x)) * (d * AuxStruct101.aux_sym_3042 * Real.log R.sc'.T + 1) :=
            mul_le_mul_of_nonneg_right h_step_39703
              (add_nonneg (mul_nonneg (mul_nonneg aux_sym_6653 (Nat.cast_nonneg _)) h_step_37385) zero_le_one)
        _ = AuxStruct101.I * AuxStruct101.x * (aux_sym_10357 * (d * AuxStruct101.aux_sym_3042 * Real.log R.sc'.T)) + AuxStruct101.I * (aux_sym_10357 * AuxStruct101.x) := by ring
        _ ≤ AuxStruct101.I * AuxStruct101.x * (AuxStruct101.x ^ 2 / 16) + AuxStruct101.I * (AuxStruct101.x ^ 4 / 16) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hI hx0.le)
            · exact mul_le_mul_of_nonneg_left h_step_30466 hI
        _ ≤ AuxStruct101.I * AuxStruct101.x ^ 4 / 8 := by linarith [mul_le_mul_of_nonneg_left h_step_33420 hI]
    have h_step_49658 : 0 ≤ Real.log AuxStruct101.q := le_trans (by positivity) AuxStruct101.log_fld_26
    have h_step_17478 : aux_sym_2804 (R.aux_sym_4146 X aux_sym_7894) ^ 2 ≤ AuxStruct101.I * AuxStruct101.x ^ 4 / 8 := by
      calc aux_sym_2804 (R.aux_sym_4146 X aux_sym_7894) ^ 2 ≤ Fintype.card R.AuxStruct203 * d * Real.log AuxStruct101.q := h_step_44322
        _ ≤ (AuxStruct101.I * (aux_sym_10357 * AuxStruct101.x)) * d * (2 * AuxStruct101.x ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h_step_39703 (by linarith)) hlq h_step_49658
            (mul_nonneg (mul_nonneg hI (mul_nonneg h_step_12190 hx0.le)) (by linarith))
        _ = AuxStruct101.I * AuxStruct101.x ^ 3 * (2 * d * aux_sym_10357) := by ring
        _ ≤ AuxStruct101.I * AuxStruct101.x ^ 3 * (AuxStruct101.x / 8) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hI (pow_nonneg hx0.le 3))
        _ = AuxStruct101.I * AuxStruct101.x ^ 4 / 8 := by ring
    calc aux_sym_2804 (R.auxDef_9476 X ⊞₂ R.aux_sym_4146 X aux_sym_7894) ^ 2 ≤ (aux_sym_2804 (R.auxDef_9476 X) + aux_sym_2804 (R.aux_sym_4146 X aux_sym_7894)) ^ 2 :=
          pow_le_pow_left₀ (aux_sym_6881 _) (aux_sym_10207.AuxNs5123.aux_le_lem_3726 _ _) 2
      _ ≤ 2 * (aux_sym_2804 (R.auxDef_9476 X) ^ 2 + aux_sym_2804 (R.aux_sym_4146 X aux_sym_7894) ^ 2) := by
          linarith [sq_nonneg (aux_sym_2804 (R.auxDef_9476 X) - aux_sym_2804 (R.aux_sym_4146 X aux_sym_7894))]
      _ ≤ AuxStruct101.I * AuxStruct101.x ^ 4 := by linarith [h_step_36684, h_step_17478, mul_nonneg hI (pow_nonneg hx0.le 4)]
  · exact aux_sym_4641

end aux_sym_10207

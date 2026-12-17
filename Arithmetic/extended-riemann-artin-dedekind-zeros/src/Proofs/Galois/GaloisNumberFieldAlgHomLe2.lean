module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Galois.GaloisNumberFieldLog6
public import Proofs.Galois.GaloisNumberFieldAlgHomLe21

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs4097

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem aux_sym_288 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ p : R.supp,
      haveI := AuxStruct101.fld_337
      (∀ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 →
        (R.L' p).cardDef_121 3 R.auxDef_8728 AuxStruct101.aux_sym_3042 AuxStruct101.q R.q' X aux_sym_7894) ∧
      (R.L' p).AuxNs421 AuxStruct101.aux_sym_3042 (AuxStruct101.aux_sym_3042 / 2) AuxStruct101.q ∧ (R.L' p).AuxNs421 AuxStruct101.aux_sym_3042 (AuxStruct101.aux_sym_3042 / 2) R.q' ∧
      ((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℝ) ≤ (R.L' p).Z ^ 3 ∧ AuxStruct101.aux_sym_2818 p.1 ≤ ((R.L' p).A : ℝ) ∧ (R.L' p).g.β ≤ AuxStruct101.aux_sym_2818 p.1 ∧
      (Fintype.card R.AuxStruct203 : ℝ) * ((R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹) ≤ AuxStruct101.aux_sym_2818 p.1 * AuxStruct101.x ^ (-8 : ℝ) / 2 ∧
      0 ≤ AuxStruct101.aux_sym_2818 p.1 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hF⟩ := AuxNs3715.aux_lem_53 (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun h_step_22687 hc aux_sym_10075 aux_sym_1105 c B => ?_⟩
  obtain ⟨x₀, h_step_36299⟩ := hF h_step_22687 hc aux_sym_10075 aux_sym_1105 c B
  refine ⟨max x₀ 3, fun AuxStruct101 R hx p => ?_⟩
  have hx0 : x₀ ≤ AuxStruct101.x := le_trans (le_max_left _ _) hx
  have hx3 : (3 : ℝ) ≤ AuxStruct101.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, -, h_step_37499, h_step_50795, hSd, -, -, h_step_49406, hcard, h_step_27513⟩ := h_step_36299 AuxStruct101 R hx0
  obtain ⟨h4, hS', h_step_29836, h_step_43747⟩ := hSd p
  haveI := AuxStruct101.fld_337
  have aux_sym_1266 : (1 : ℝ) ≤ R.Z := by linarith [R.aux_sym_5516]
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have h_step_33325 : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_3.two_le
  have ha := R.fld_404
  have hx1 : (1 : ℝ) ≤ AuxStruct101.x := by linarith
  have hxpos : (0 : ℝ) < AuxStruct101.x := by linarith
  have h_step_34326 : AuxStruct101.x ^ (120 : ℝ) ≤ AuxStruct101.x ^ (4 * (a + 30)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_step_16703 : AuxStruct101.x ^ a ≤ AuxStruct101.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_step_42549 : AuxStruct101.x ^ (120 : ℝ) = AuxStruct101.x ^ (120 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  have h_step_28835 : (R.q₀ : ℝ) ^ 10 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have h_step_3038 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 10 := one_le_pow₀ (by linarith)
  have h_step_51894 : (R.q₀ : ℝ) ^ 10 * AuxStruct101.x ^ (120 : ℕ) ≤ R.Z := by
    calc (R.q₀ : ℝ) ^ 10 * AuxStruct101.x ^ (120 : ℕ)
        ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * AuxStruct101.x ^ (4 * (a + 30)) := by
          rw [← h_step_42549]; exact mul_le_mul h_step_28835 h_step_34326 (by positivity) (by positivity)
      _ ≤ R.Z := R.alg_hom_card_fld
  have h_step_48626 : AuxStruct101.x ^ a ≤ R.Z := by
    calc AuxStruct101.x ^ a ≤ AuxStruct101.x ^ (4 * (a + 30)) := h_step_16703
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * AuxStruct101.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hxpos.le _) (h_step_3038.trans h_step_28835)
      _ ≤ R.Z := R.alg_hom_card_fld
  have h_step_46413 : 0 < Real.log AuxStruct101.x := Real.log_pos (by linarith)
  have aux_sym_5417 : Real.log AuxStruct101.x ≤ AuxStruct101.x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have h_step_14225 : 1 ≤ AuxStruct101.aux_sym_3042 := Nat.one_le_ceil_iff.2 (by positivity)
  have h_step_42211 : (AuxStruct101.aux_sym_3042 : ℝ) ≤ 2 * AuxStruct101.x ^ 3 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ AuxStruct101.x * Real.log AuxStruct101.x ^ 2 by positivity)
    have aux_sym_7560 : Real.log AuxStruct101.x ^ 2 ≤ AuxStruct101.x ^ 2 := pow_le_pow_left₀ h_step_46413.le aux_sym_5417 2
    have hm : (AuxStruct101.aux_sym_3042 : ℝ) = (⌈AuxStruct101.x * Real.log AuxStruct101.x ^ 2⌉₊ : ℝ) := rfl
    have h_step_26044 : (1 : ℝ) ≤ AuxStruct101.x ^ 3 := one_le_pow₀ hx1
    nlinarith
  have h_step_37894 : AuxStruct101.x ^ 3 ≤ AuxStruct101.x ^ (120 : ℕ) := pow_le_pow_right₀ hx1 (by norm_num)
  have h_step_11111 : AuxStruct101.x ^ 8 ≤ AuxStruct101.x ^ (120 : ℕ) := pow_le_pow_right₀ hx1 (by norm_num)
  have h_step_54743 : (R.q₀ : ℝ) ^ 3 * 2 ≤ (R.q₀ : ℝ) ^ 10 := by
    have h7 : (2 : ℝ) ^ 7 ≤ (R.q₀ : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) h_step_33325 7
    have h3 : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by positivity
    rw [show (10 : ℕ) = 3 + 7 from rfl, pow_add]; nlinarith
  have h_step_39320 : (AuxStruct101.aux_sym_3042 : ℝ) * (R.q₀ : ℝ) ^ 3 ≤ R.Z := by
    have h3 : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by positivity
    have h_step_54125 : (0 : ℝ) ≤ AuxStruct101.x ^ (120 : ℕ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h_step_54743 h_step_54125]
  have h_step_22225 : 2 * AuxStruct101.x ^ 8 ≤ R.Z := by
    have h_step_54125 : (0 : ℝ) ≤ AuxStruct101.x ^ (120 : ℕ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h_step_54743 h_step_54125, one_le_pow₀ (M₀ := ℝ) (show (1:ℝ) ≤ R.q₀ by linarith) (n := 3)]
  have h_step_9870 : (AuxStruct101.aux_sym_3042 : ℝ) ≤ R.Z := by
    have : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have h_step_52626 : R.Z ≤ R.Z ^ 3 := le_self_pow₀ aux_sym_1266 (by norm_num)
  have h_step_25930 := (R.pl p.1 p.2).aux_sym_10850
  have h_step_8840 : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by
    have aux_sym_1386 : (1 : ℝ) ≤ R.q₀ := by linarith
    rcases (R.mem_supp p.1).1 p.2 with ⟨-, h⟩ | h
    · have : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by exact_mod_cast h
      exact this.trans (pow_le_pow_right₀ aux_sym_1386 (by norm_num))
    · have hQ : ((p.1.1.P : ℕ) : ℝ) ≤ R.q₀ := by
        have h1 : (p.1.1.P : ℕ) ≤ R.q₀ := by
          rw [h]; exact le_of_lt (lt_of_le_of_lt R.fld_1327 R.fld_321)
        exact_mod_cast h1
      exact hQ.trans (le_self_pow₀ aux_sym_1386 (by norm_num))
  have h_step_5230 : (0 : ℝ) < ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < (p.1.1.P : ℕ))
  have hP1 : (1 : ℝ) ≤ ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (p.1.1.P : ℕ))
  have hh : 0 < AuxStruct101.h := lt_of_lt_of_le (pow_pos (by linarith) _) R.fld_2191
  have ha₀ : 0 < AuxStruct101.a₀ := mul_pos hh hxpos
  have hβ : (R.L' p).g.β = AuxStruct101.a₀ / (R.q₀ : ℝ) ^ 3 := by
    rw [show (R.L' p).g.β = R.β from R.fld_551 p.1 p.2, R.β_eq]; rfl
  have h_step_27993 : AuxStruct101.aux_sym_2818 p.1 = AuxStruct101.aux_sym_3042 * AuxStruct101.a₀ / ((p.1.1.P : ℕ) : ℝ) := rfl
  have h_step_14106 : 0 ≤ AuxStruct101.aux_sym_2818 p.1 := by rw [h_step_27993]; positivity
  have hq3 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
  have h_step_22831 : (R.L' p).g.β ≤ AuxStruct101.aux_sym_2818 p.1 := by
    rw [hβ, h_step_27993]
    calc AuxStruct101.a₀ / (R.q₀ : ℝ) ^ 3 ≤ AuxStruct101.a₀ / ((p.1.1.P : ℕ) : ℝ) := div_le_div_of_nonneg_left ha₀.le h_step_5230 h_step_8840
      _ ≤ AuxStruct101.aux_sym_3042 * AuxStruct101.a₀ / ((p.1.1.P : ℕ) : ℝ) := by
          gcongr; exact le_mul_of_one_le_left ha₀.le (by exact_mod_cast h_step_14225)
  have h_step_27301 : AuxStruct101.aux_sym_2818 p.1 ≤ ((R.L' p).A : ℝ) := by
    have hA : ((R.L' p).A : ℝ) = (R.L' p).g.β * R.Z := by
      show (((R.L' p).g.β * (R.L' p).Z).toNNReal : ℝ) = _
      rw [Real.coe_toNNReal _ (by rw [hβ]; positivity)]; rfl
    rw [hA, hβ, h_step_27993]
    calc AuxStruct101.aux_sym_3042 * AuxStruct101.a₀ / ((p.1.1.P : ℕ) : ℝ) ≤ AuxStruct101.aux_sym_3042 * AuxStruct101.a₀ := div_le_self (by positivity) hP1
      _ = (AuxStruct101.aux_sym_3042 * (R.q₀ : ℝ) ^ 3) * (AuxStruct101.a₀ / (R.q₀ : ℝ) ^ 3) := by field_simp
      _ ≤ R.Z * (AuxStruct101.a₀ / (R.q₀ : ℝ) ^ 3) := mul_le_mul_of_nonneg_right h_step_39320 (by positivity)
      _ = AuxStruct101.a₀ / (R.q₀ : ℝ) ^ 3 * R.Z := by ring
  refine ⟨fun X aux_sym_7894 h_step_4137 => ?_, ?_, hS', ?_, h_step_27301, h_step_22831, ?_, h_step_14106⟩
  · have aux_sym_1538 : (Fintype.card AuxStruct101.w.D : ℝ) ≤ R.Z := by
      have hP := (R.pl p.1 p.2).pow_le
      have h5 : (Fintype.card AuxStruct101.w.D : ℝ) < (5 : ℝ) ^ Fintype.card AuxStruct101.w.D := by
        exact_mod_cast Nat.lt_pow_self (by norm_num)
      have h_step_5302 : (5 : ℝ) ^ Fintype.card AuxStruct101.w.D ≤ ((p.1.1.P : ℕ) : ℝ) ^ Fintype.card AuxStruct101.w.D :=
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h_step_25930) _
      linarith
    have aux_sym_2439 : (0 : ℝ) < AuxStruct101.q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne AuxStruct101.q)
    have h_step_53183 : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R.q')
    have hlq : 0 ≤ Real.log AuxStruct101.q := by linarith [AuxStruct101.log_fld_26, sq_nonneg AuxStruct101.x]
    have h_step_14398 : Real.log AuxStruct101.q ≤ R.Z := by
      have h2 : AuxStruct101.x ^ 2 ≤ AuxStruct101.x ^ (120 : ℕ) := pow_le_pow_right₀ hx1 (by norm_num)
      have hq3 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      have aux_sym_5010 : (2 : ℝ) ≤ (R.q₀ : ℝ) ^ 10 := by linarith
      have h3 : 2 * AuxStruct101.x ^ (120 : ℕ) ≤ (R.q₀ : ℝ) ^ 10 * AuxStruct101.x ^ (120 : ℕ) :=
        mul_le_mul_of_nonneg_right aux_sym_5010 (by positivity)
      linarith [AuxStruct101.aux_sym_1894]
    have h_step_5212 : (AuxStruct101.I : ℝ) ≤ R.Z := AuxStruct101.aux_sym_4974.trans h_step_48626
    have hτ1 : R.sc'.τ ≤ 1 := by
      have h1 := R.sc'.fld_2523
      have he := R.sc'.aux_sym_2272
      have hT := R.sc'.aux_sym_5686
      have he0 := R.sc'.aux_sym_1729
      have h2 : R.sc'.e / R.sc'.T ≤ 1 := by
        rw [div_le_one (by linarith)]
        have : 1 / R.sc'.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      have h3 : (R.sc'.e / R.sc'.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) h2
      linarith
    have h_step_12648 : Real.log R.q' ≤ Real.log AuxStruct101.q ∨ Fintype.card AuxStruct101.w.D = 0 := by
      rcases Nat.eq_zero_or_pos (Fintype.card AuxStruct101.w.D) with h0 | h0
      · exact Or.inr h0
      · left
        apply Real.log_le_log h_step_53183
        have h_step_49433 : (Fintype.card AuxStruct101.w.D : ℝ) * R.q' ≤ AuxStruct101.q := by
          have h1 : R.sc'.τ * AuxStruct101.q / 32 ≤ AuxStruct101.q := by
            have := mul_le_mul_of_nonneg_right hτ1 aux_sym_2439.le
            linarith
          exact h_step_49406.trans h1
        have : (1 : ℝ) ≤ Fintype.card AuxStruct101.w.D := by exact_mod_cast h0
        exact (le_mul_of_one_le_left h_step_53183.le this).trans h_step_49433
    have htop : Real.exp (R.Z ^ 2) ≤ ((R.L' p).top : ℝ) := by
      unfold AuxNs3964.top
      push_cast
      have h_step_41528 : R.Z ^ 2 ≤ (⌈R.Z ^ 5⌉₊ : ℝ) :=
        (pow_le_pow_right₀ aux_sym_1266 (by norm_num)).trans (Nat.le_ceil _)
      calc Real.exp (R.Z ^ 2) ≤ Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) := Real.exp_le_exp.2 h_step_41528
        _ = Real.exp 1 ^ ⌈R.Z ^ 5⌉₊ := (Real.exp_one_pow _).symm
        _ ≤ (((R.L' p).P : ℕ) : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
          apply pow_le_pow_left₀ (Real.exp_pos 1).le
          have he := Real.exp_one_lt_d9
          have : (5 : ℝ) ≤ (((R.L' p).P : ℕ) : ℝ) := by exact_mod_cast h_step_25930
          linarith
    refine ⟨h_step_14225, h_step_9870, h_step_4137, ?_, ?_, ?_, ?_, h_step_37499, h_step_50795, h_step_49406, ?_, h_step_29836⟩
    · show ((Fintype.card (Fin AuxStruct101.I) : ℕ) : ℝ) ≤ R.Z ^ 3
      rw [Fintype.card_fin]; linarith
    · exact hcard.trans h_step_52626
    · exact h_step_27513.trans h_step_52626
    · show (Fintype.card (Fin AuxStruct101.I) : ℝ) * Fintype.card AuxStruct101.w.D * Real.log R.q' ≤ R.Z ^ 3
      simp only [Fintype.card_fin]
      rcases h_step_12648 with h | h
      · have key : ∀ i aux_sym_4684 l l' z : ℝ, 0 ≤ i → 0 ≤ aux_sym_4684 → 0 ≤ l → l' ≤ l → i ≤ z → aux_sym_4684 ≤ z → l ≤ z →
            i * aux_sym_4684 * l' ≤ z ^ 3 := by
          intro i aux_sym_4684 l l' z hi h_step_12493 hl hll h_step_42376 h_step_24935 h_step_26775
          have hz : 0 ≤ z := le_trans hi h_step_42376
          have h1 : i * aux_sym_4684 * l' ≤ i * aux_sym_4684 * l := mul_le_mul_of_nonneg_left hll (mul_nonneg hi h_step_12493)
          have h2 : i * aux_sym_4684 ≤ z * z := mul_le_mul h_step_42376 h_step_24935 h_step_12493 hz
          have h3 : i * aux_sym_4684 * l ≤ z * z * z := mul_le_mul h2 h_step_26775 hl (mul_nonneg hz hz)
          calc i * aux_sym_4684 * l' ≤ z * z * z := h1.trans h3
            _ = z ^ 3 := by ring
        exact key _ _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hlq h h_step_5212 aux_sym_1538 h_step_14398
      · have h0 : (Fintype.card AuxStruct101.w.D : ℝ) = 0 := Nat.cast_eq_zero.2 h
        calc (AuxStruct101.I : ℝ) * Fintype.card AuxStruct101.w.D * Real.log R.q' = 0 := by rw [h0]; ring
          _ ≤ R.Z ^ 3 := pow_nonneg (zero_le_one.trans aux_sym_1266) 3
    · have h1 : ((AuxStruct101.q * (R.L' p).Υ : ℕ) : ℝ) ≤ ((R.L' p).top : ℝ) := by
        push_cast; exact h_step_43747.trans htop
      exact_mod_cast h1
  · obtain ⟨s1, s2, aux_sym_7098⟩ := h4
    have h_step_35663 : 5 ≤ (R.L' p).P := h_step_25930
    have h_step_2954 : 1 ≤ (R.L' p).Υ := Nat.one_le_pow _ _ (by omega)
    refine ⟨?_, ?_, aux_sym_7098⟩
    · have h_step_44419 : (1 : ℝ) ≤ ((R.L' p).Υ : ℝ) := by exact_mod_cast h_step_2954
      have aux_sym_2439 : (0 : ℝ) ≤ AuxStruct101.q := Nat.cast_nonneg _
      rcases le_or_gt 0 ((R.L' p).sc.Y ^ AuxStruct101.aux_sym_3042) with hY | hY
      · have : ((R.L' p).Υ : ℝ) ^ 2 ≤ ((R.L' p).Υ :    ℝ) ^ 4 := pow_le_pow_right₀ h_step_44419 (by norm_num)
        nlinarith
      · nlinarith [sq_nonneg ((R.L' p).Υ : ℝ)]
    · have hP1 : 1 ≤ (R.L' p).P := by omega
      calc (R.L' p).P ^ (AuxStruct101.aux_sym_3042 / 2) * (R.L' p).Υ ^ 2 ≤ (R.L' p).P ^ AuxStruct101.aux_sym_3042 * (R.L' p).Υ ^ 4 :=
            Nat.mul_le_mul (Nat.pow_le_pow_right hP1 (Nat.div_le_self _ _)) (Nat.pow_le_pow_right h_step_2954 (by norm_num))
        _ ≤ AuxStruct101.q := s2
  · have : (((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℕ) : ℝ) ≤ AuxStruct101.aux_sym_3042 := by exact_mod_cast Nat.div_le_self _ _
    change (((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℕ) : ℝ) ≤ R.Z ^ 3
    linarith
  · have h_step_23563 : AuxStruct101.x ^ (-8 : ℝ) = (AuxStruct101.x ^ 8)⁻¹ := by
      rw [Real.rpow_neg hxpos.le]; norm_cast
    have h_step_13827 : 0 < R.Z := by linarith
    change (Fintype.card R.AuxStruct203 : ℝ) * ((R.L' p).g.β * (R.Z ^ 2)⁻¹) ≤ _
    rw [h_step_23563]
    calc (Fintype.card R.AuxStruct203 : ℝ) * ((R.L' p).g.β * (R.Z ^ 2)⁻¹)
        ≤ R.Z * (AuxStruct101.aux_sym_2818 p.1 * (R.Z ^ 2)⁻¹) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_right h_step_22831 (by positivity)) (by rw [hβ]; positivity)
            (by linarith)
      _ = AuxStruct101.aux_sym_2818 p.1 / R.Z := by field_simp
      _ ≤ AuxStruct101.aux_sym_2818 p.1 / (2 * AuxStruct101.x ^ 8) := div_le_div_of_nonneg_left h_step_14106 (by positivity) h_step_22225
      _ = AuxStruct101.aux_sym_2818 p.1 * (AuxStruct101.x ^ 8)⁻¹ / 2 := by field_simp

end aux_sym_10207.AuxNs4097

end

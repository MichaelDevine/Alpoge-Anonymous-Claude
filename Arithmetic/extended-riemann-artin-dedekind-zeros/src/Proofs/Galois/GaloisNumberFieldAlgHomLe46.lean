module

public import Proofs.Galois.GaloisNumberFieldAlgHomLe21
public import Proofs.Galois.GaloisNumberFieldAlgHomEqZero7
public import Proofs.Galois.GaloisNumberFieldCoprimeNeZero
public import Proofs.Measure.MeasurableMeasureGalois3
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Measure.MeasureGaloisNumberFieldEq2
public import Proofs.Galois.GaloisNumberFieldIdealEq3
public import Proofs.Galois.GaloisNumberFieldAlgHomLe4
public import Proofs.Galois.GaloisNumberFieldAlgHomEqZero2
public import Proofs.General.AuxLeLemmas177
public import Proofs.Galois.GaloisNumberFieldAlgHomLe19

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem AuxNs3715.aux_sym_84 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 →
      aux_sym_6129 (R.auxDef_9476 X ⊞₂ R.aux_sym_4146 X aux_sym_7894) (R.aux_sym_4354 X aux_sym_7894) ≤ R.logCardDef_2 + AuxStruct101.I * AuxStruct101.x ^ (-9 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := AuxNs3715.aux_lem_53 (L := L) β₀ A a K₀ Q cH
  obtain ⟨cN, hN⟩ := AuxNs3715.aux_eq_zero_lem_1461 (L := L) β₀ A a K₀ Q cH
  obtain ⟨aux_sym_9065, hL⟩ := AuxNs3964.coprime_finset_ne_zero_lem (L := L) hH 4 1
  obtain ⟨h_step_35227, hB⟩ := GaloisNumberFieldNs132.aux_sym_5639 (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max cF cN) (max aux_sym_9065 8), fun h_step_22687 hc aux_sym_10075 aux_sym_1105 c B => ?_⟩
  have hcF : cF ≤ h_step_22687 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have h_step_7475 : cN ≤ h_step_22687 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have aux_sym_10160 : aux_sym_9065 ≤ h_step_22687 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h_step_7795 : 8 ≤ h_step_22687 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  obtain ⟨aux_sym_10451, hxF⟩ := hF h_step_22687 hcF aux_sym_10075 aux_sym_1105 c B
  obtain ⟨h_step_43117, h_step_14239⟩ := hN h_step_22687 h_step_7475 aux_sym_10075 aux_sym_1105 c B
  refine ⟨max (max aux_sym_10451 h_step_43117) (max h_step_35227 (100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1))),
    fun AuxStruct101 R hx X aux_sym_7894 h_step_4137 => ?_⟩
  have h_step_9102 : aux_sym_10451 ≤ AuxStruct101.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h_step_15462 : h_step_43117 ≤ AuxStruct101.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h_step_31201 : h_step_35227 ≤ AuxStruct101.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have h_step_6518 : 100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1) ≤ AuxStruct101.x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by
    have : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    exact_mod_cast this
  have h_step_35057 : 100 ≤ AuxStruct101.x := by nlinarith
  have hx0 : 0 < AuxStruct101.x := by linarith
  have hx1 : 1 ≤ AuxStruct101.x := by linarith
  haveI := AuxStruct101.fld_337
  obtain ⟨h_step_18674, h_step_27016, h_step_3912, h_step_32598, h_step_49819, h_step_12972, h_step_52301, -, h_step_31003, h_step_49406, h_step_32987, h_step_27513⟩ := hxF AuxStruct101 R h_step_9102
  obtain ⟨-, -, -, -, -, h_step_35626⟩ := h_step_14239 AuxStruct101 R h_step_15462 X aux_sym_7894 h_step_4137
  have hX1 := hB aux_sym_10075 h_step_22687 aux_sym_1105 c B AuxStruct101 R h_step_31201
  have h_step_52168 : aux_sym_8606 L ⟨R.q₀, R.prime_fld_3⟩ := by
    show ¬ ((R.q₀ : ℕ) : ℤ) ∣ NumberField.discr L
    intro hdvd
    have aux_sym_8036 : NumberField.discr L ≠ 0 := NumberField.discr_ne_zero L
    have h1 : R.q₀ ≤ (NumberField.discr L).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      rw [Int.natAbs_natCast] at this
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr aux_sym_8036) this
    have h2 : ((NumberField.discr L).natAbs : ℤ) ≤ K₀ := by
      rw [Int.natCast_natAbs]; exact R.aux_sym_2048
    have h3 := R.fld_321
    omega
  obtain ⟨p₀, hp₀⟩ := GaloisNumberFieldNs104.aux_eq_lem_1345 ⟨R.q₀, R.prime_fld_3⟩ h_step_52168
  have hP : (p₀.1.P : ℕ) = R.q₀ := by rw [hp₀]
  have hmem : p₀ ∈ R.supp := (R.mem_supp p₀).2 (Or.inl ⟨by rw [hP]; exact R.fld_321,
    by rw [hP]; exact Nat.le_self_pow two_ne_zero _⟩)
  set p : R.supp := ⟨p₀, hmem⟩ with h_step_493
  have hPp : (p.1.1.P : ℕ) = R.q₀ := hP
  set E : AuxNs3964 L := R.L' p with hE
  have h_step_1921 : E.AuxNs149 h_step_22687 := R.fld_1504 p₀ hmem
  have h_step_11403 : E.P = R.q₀ := hP
  set f : R.AuxStruct203 → AuxNs3964.AuxNs2220 L := fun k => E.flat AuxStruct101.a₀ (R.S k) with h_step_3303
  have h_step_7389 : ∀ (b : Fin AuxStruct101.I) τ u, ∑ i ∈ Finset.range (E.aux_sym_7328 + 1), ∑ k : {k : R.AuxStruct203 // R.auxDef_8728 k = b},
      R.S k.1 (E.aux_sym_2504 ^ i * τ) (u + i * Real.log E.P) ≤ (AuxStruct101.aux_sym_3042 : ℝ) / 2 := by
    intro b τ u
    have := h_step_27016 p b τ u
    simpa only [GaloisNumberFieldNs48.finset_sum_eq_lem_28 R.auxDef_8728 b] using this
  have h_step_37689 : ∀ (b : Fin AuxStruct101.I) τ u, ∑ i ∈ Finset.range (E.aux_sym_7328 + 1), ∑ k : {k : R.AuxStruct203 // R.auxDef_8728 k = b},
      R.S k.1 (E.aux_sym_2504 ^ i * τ) (u + i * Real.log E.P) ≤ AuxStruct101.sc.n := by
    intro b τ u
    have := h_step_3912 p hPp b τ u
    simpa only [GaloisNumberFieldNs48.finset_sum_eq_lem_28 R.auxDef_8728 b] using this
  have h_step_33743 : (0 : ℝ) ≤ AuxStruct101.aux_sym_3042 / 2 := by positivity
  have h_step_48416 : ∀ k τ j, f k τ j ≤ AuxStruct101.aux_sym_3042 := fun k τ j => by
    have h1 : (f k τ j : ℝ) ≤ AuxStruct101.aux_sym_3042 / 2 :=
      GaloisNumberFieldNs48.le_of_alg_hom_log_lem (h_step_18674 p (R.auxDef_8728 k)) h_step_33743 (h_step_7389 (R.auxDef_8728 k)) ⟨k, rfl⟩ τ j
    have h2 : (f k τ j : ℝ) ≤ AuxStruct101.aux_sym_3042 := by linarith [show (0 : ℝ) ≤ AuxStruct101.aux_sym_3042 from Nat.cast_nonneg _]
    exact_mod_cast h2
  have hdisj : ∀ k k', k ≠ k' → R.auxDef_8728 k = R.auxDef_8728 k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0 :=
    fun k k' h_step_3248 hb τ j h0 => GaloisNumberFieldNs48.eq_zero_of_alg_hom_lem_13 (h_step_18674 p (R.auxDef_8728 k))
      (k := ⟨k, rfl⟩) (k' := ⟨k', hb.symm⟩) (fun h => h_step_3248 (congrArg Subtype.val h)) τ j h0
  have h_step_41141 : ∀ b V, E.algHomFinsetSumDef_4 (fun τ j => ∑ k₁ ∈ Finset.univ.filter (fun k₁ => R.auxDef_8728 k₁ = b), f k₁ τ j) V ≤
      AuxStruct101.sc.n := by
    intro b V
    have h := GaloisNumberFieldNs48.aux_sym_2897 (h_step_18674 p b) (h_step_37689 b) V
    have he : (fun τ j => ∑ k₁ ∈ Finset.univ.filter (fun k₁ => R.auxDef_8728 k₁ = b), f k₁ τ j) =
        (fun τ j => ∑ k : {k : R.AuxStruct203 // R.auxDef_8728 k = b}, E.flat AuxStruct101.a₀ (R.S k.1) τ j) := by
      funext τ j; exact GaloisNumberFieldNs48.finset_sum_eq_lem_28 R.auxDef_8728 b (fun k => f k τ j)
    rw [he]; exact_mod_cast h
  have ha := R.fld_404
  have aux_sym_1266 : (1 : ℝ) ≤ R.Z := by linarith [R.aux_sym_5516]
  have h_step_30075 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_3.one_lt.le
  have h_step_48626 : AuxStruct101.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ h_step_30075
    have h3 : 0 ≤ AuxStruct101.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    nlinarith [R.alg_hom_card_fld]
  have h_step_48475 : AuxStruct101.x ^ (120 : ℕ) ≤ R.Z := by
    refine le_trans ?_ h_step_48626
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have h_step_28230 : AuxStruct101.x ^ (4 : ℕ) ≤ R.Z := (pow_le_pow_right₀ hx1 (by norm_num)).trans h_step_48475
  have h_step_1067 : R.Z ≤ R.Z ^ 4 := le_self_pow₀ aux_sym_1266 (by norm_num)
  have h_step_5212 : (AuxStruct101.I : ℝ) ≤ R.Z := by
    refine AuxStruct101.aux_sym_4974.trans (le_trans ?_ h_step_48626)
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_step_13038 : 0 < Real.log AuxStruct101.x := Real.log_pos (by linarith)
  have h_step_13788 : Real.log AuxStruct101.x ≤ AuxStruct101.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have h_step_14225 : 1 ≤ AuxStruct101.aux_sym_3042 := by
    unfold aux_sym_2318.aux_sym_3042; exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have h_step_9870 : (AuxStruct101.aux_sym_3042 : ℝ) ≤ R.Z := by
    have h1 : (AuxStruct101.aux_sym_3042 : ℝ) < AuxStruct101.x * Real.log AuxStruct101.x ^ 2 + 1 := by
      unfold aux_sym_2318.aux_sym_3042; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : AuxStruct101.x * Real.log AuxStruct101.x ^ 2 ≤ AuxStruct101.x * AuxStruct101.x ^ 2 := by gcongr
    have h3 : AuxStruct101.x * AuxStruct101.x ^ 2 + 1 ≤ AuxStruct101.x ^ 4 := by nlinarith
    linarith
  have h_step_18776 : (100 : ℝ) ≤ R.q₀ := by
    have h1 : AuxStruct101.x ≤ AuxStruct101.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8)) := by
      conv_lhs => rw [← Real.rpow_one AuxStruct101.x]
      exact Real.rpow_le_rpow_of_exponent_le hx1
        (by have : (0 : ℝ) ≤ (a + 12) * cH := by positivity
            linarith)
    linarith [R.fld_986]
  have hτ : R.sc'.τ ≤ 1 := aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs73.aux_sym_10950 R.sc'
  have hD1 : (1 : ℝ) ≤ Fintype.card AuxStruct101.w.D := by rw [← aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs73.alg_hom_card_eq_lem AuxStruct101.w]; exact aux_sym_1538
  have h_step_27720 : (0 : ℝ) < R.q' := by exact_mod_cast NeZero.pos R.q'
  have h_step_22689 : (R.q' : ℝ) ≤ AuxStruct101.q := by
    have aux_sym_2439 : (0 : ℝ) ≤ AuxStruct101.q := Nat.cast_nonneg _
    have h1 : (R.q' : ℝ) ≤ Fintype.card AuxStruct101.w.D * R.q' := le_mul_of_one_le_left h_step_27720.le hD1
    have h2 : R.sc'.τ * AuxStruct101.q ≤ 1 * AuxStruct101.q := mul_le_mul_of_nonneg_right hτ aux_sym_2439
    linarith [h_step_49406]
  have h_step_51065 : (Fintype.card (Fin AuxStruct101.I) : ℝ) ≤ E.Z ^ 4 := by rw [Fintype.card_fin]; exact h_step_5212.trans h_step_1067
  have h_step_48520 : (Fintype.card R.AuxStruct203 : ℝ) ≤ E.Z ^ 4 := h_step_32987.trans h_step_1067
  have h_step_43303 : E.logCardDef_10 R.AuxStruct203 AuxStruct101.q ≤ E.Z ^ 4 := h_step_27513.trans h_step_1067
  have h_step_29385 : E.logCardDef_10 (Fin AuxStruct101.I) R.q' ≤ E.Z ^ 4 := by
    show (Fintype.card (Fin AuxStruct101.I) : ℝ) * Fintype.card AuxStruct101.w.D * Real.log R.q' ≤ R.Z ^ 4
    rw [Fintype.card_fin, ← aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs73.alg_hom_card_eq_lem AuxStruct101.w]
    have hl : Real.log R.q' ≤ 2 * AuxStruct101.x ^ 2 := (Real.log_le_log h_step_27720 h_step_22689).trans AuxStruct101.aux_sym_1894
    have h_step_17229 : 0 ≤ Real.log R.q' := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne R.q'))
    have hdx : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ AuxStruct101.x := by nlinarith
    have h_step_55483 : 2 * AuxStruct101.x ^ 3 ≤ R.Z := by nlinarith
    calc (AuxStruct101.I : ℝ) * Fintype.card (L ≃ₐ[ℚ] L) * Real.log R.q' ≤ R.Z * AuxStruct101.x * (2 * AuxStruct101.x ^ 2) := by gcongr
      _ = R.Z * (2 * AuxStruct101.x ^ 3) := by ring
      _ ≤ R.Z * R.Z := mul_le_mul_of_nonneg_left h_step_55483 (by linarith)
      _ ≤ R.Z ^ 4 := by rw [← sq]; exact pow_le_pow_right₀ aux_sym_1266 (by norm_num)
  have h_step_4337 : AuxStruct101.q * E.Υ ≤ E.top := by
    have h1 : (AuxStruct101.q : ℝ) * E.Υ ≤ Real.exp (R.Z ^ 2) := (h_step_52301 p).2.2.2
    have h2 : Real.exp (R.Z ^ 2) ≤ Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) :=
      Real.exp_le_exp.2 ((pow_le_pow_right₀ aux_sym_1266 (by norm_num)).trans (Nat.le_ceil _))
    have h3 : Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) ≤ (E.P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by rw [h_step_11403]; linarith [Real.exp_one_lt_d9]) _
    have h4 : ((AuxStruct101.q * E.Υ : ℕ) : ℝ) ≤ (E.top : ℝ) := by
      have ht : (E.top : ℝ) = (E.P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
        show ((E.P ^ ⌈R.Z ^ 5⌉₊ : ℕ) : ℝ) = _
        exact Nat.cast_pow _ _
      rw [ht]; push_cast; linarith
    exact_mod_cast h4
  have h_step_42902 : E.cardDef_121 4 R.auxDef_8728 AuxStruct101.aux_sym_3042 AuxStruct101.q R.q' X aux_sym_7894 :=
    ⟨h_step_14225, h_step_9870, h_step_4137, h_step_51065, h_step_48520, h_step_43303, h_step_29385, h_step_49819, h_step_12972, h_step_49406, h_step_4337, (h_step_52301 p).2.2.1⟩
  have h_step_52402 : E.AuxNs421 AuxStruct101.aux_sym_3042 AuxStruct101.sc.n R.q' := h_step_31003 p hPp
  have hnx : (AuxStruct101.sc.n : ℝ) ≤ 2 * AuxStruct101.x ^ 2 := by
    have h1 : R.q₀ ^ AuxStruct101.sc.n ≤ R.q' := by
      have := h_step_52402.2.1
      rw [h_step_11403] at this
      exact le_trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) this
    have h_step_48525 : ((R.q₀ ^ AuxStruct101.sc.n : ℕ) : ℝ) ≤ R.q' := by exact_mod_cast h1
    push_cast at h_step_48525
    have h2 : (R.q₀ : ℝ) ^ AuxStruct101.sc.n ≤ AuxStruct101.q := h_step_48525.trans h_step_22689
    have aux_sym_2961 : 1 ≤ Real.log R.q₀ := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1)
        ((Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 100)).trans h_step_18776)
    have h3 : (AuxStruct101.sc.n : ℝ) * Real.log R.q₀ ≤ Real.log AuxStruct101.q := by
      rw [← Real.log_pow]; exact Real.log_le_log (pow_pos (by linarith only [h_step_18776]) _) h2
    have h4 : (AuxStruct101.sc.n : ℝ) ≤ AuxStruct101.sc.n * Real.log R.q₀ := le_mul_of_one_le_right (Nat.cast_nonneg _) aux_sym_2961
    linarith only [h3, h4, AuxStruct101.aux_sym_1894]
  have h_step_13948 : (AuxStruct101.sc.n : ℝ) ≤ E.Z ^ 3 := by
    have h1 : 2 * AuxStruct101.x ^ 2 ≤ R.Z := by
      have h_step_53569 : (2 : ℝ) ≤ AuxStruct101.x ^ 2 := by nlinarith only [h_step_35057]
      calc 2 * AuxStruct101.x ^ 2 ≤ AuxStruct101.x ^ 2 * AuxStruct101.x ^ 2 := mul_le_mul_of_nonneg_right h_step_53569 (sq_nonneg _)
        _ = AuxStruct101.x ^ 4 := by ring
        _ ≤ R.Z := h_step_28230
    have h_step_52626 : R.Z ≤ R.Z ^ 3 := le_self_pow₀ aux_sym_1266 (by norm_num)
    show (AuxStruct101.sc.n : ℝ) ≤ R.Z ^ 3
    linarith
  have hq' : R.q' = Q ^ R.r' * E.P ^ AuxStruct101.sc.n := by
    show Q ^ R.r' * R.q₀ ^ AuxStruct101.sc.n = Q ^ R.r' * E.P ^ AuxStruct101.sc.n
    rw [h_step_11403]
  have hcop : (Q ^ R.r').Coprime E.P := by
    rw [h_step_11403]
    exact Nat.Coprime.pow_left _ ((Nat.coprime_primes R.prime_fld R.prime_fld_3).2
      (by have := R.fld_1327; have := R.fld_321; omega))
  have h_step_19489 := hL E (h_step_1921.mono aux_sym_10160) R.auxDef_8728 AuxStruct101.aux_sym_3042 AuxStruct101.q R.q' X aux_sym_7894 h_step_42902 f h_step_48416 hdisj AuxStruct101.sc.n (Q ^ R.r')
    h_step_41141 h_step_13948 h_step_52402 hq' hcop
  have h_step_1054 : 0 < R.Z := by linarith
  have hcR : 8 ≤ R.aux_sym_2847 := le_trans h_step_7795 h_step_1921.1
  have hU : AuxNs2909 (fun o (k : R.AuxStruct203) => X k o) :=
    aux_sym_1069.aux_sym_9113 (E := fun o (k : R.AuxStruct203) => X k o) (E' := fun o (b : Fin AuxStruct101.I) => aux_sym_7894 b o) h_step_4137
  have h_step_22528 : ∀ k, AuxNs2909 (X k) := fun k => (aux_iff_lem_1763.mp hU).1 k
  have h_step_13241 : ∀ k, AuxNs5212 AuxStruct101.w R.sc' R.aux_sym_2847 R.B' AuxStruct101.aux_sym_3042 (E.aux_sym_205 (f k)) := fun k =>
    ⟨(h_step_32598 k).1, (h_step_32598 k).2.1, E.g, E.aux_sym_7415, E.fld_2971, AuxNs3964.AuxNs3630.aux_sym_7704 E (fun τ j => h_step_48416 k τ j)⟩
  set aux_sym_7049 : R.AuxStruct203 → AuxStruct101.w.W.M.F := fun k => R.ℛ.aux_sym_3555 (algHomDef_93 AuxStruct101.a₀ (R.S k)) AuxStruct101.q (X k) with h_step_241
  set aux_sym_3429 : R.AuxStruct203 → AuxStruct101.w.W.M.F := fun k => R.ℛ.aux_sym_3555 (E.aux_sym_205 (f k)) AuxStruct101.q (X k) with hyc
  have h_step_35965 : R.auxDef_9476 X = aux_sym_4518 Finset.univ aux_sym_7049 := rfl
  have h_step_28296 : dist (R.auxDef_9476 X) (aux_sym_4518 Finset.univ aux_sym_3429) ^ 2 = ∑ k, dist (aux_sym_7049 k) (aux_sym_3429 k) ^ 2 := by
    rw [h_step_35965]
    exact AuxNs205.dist_finset_eq_lem_5 (w := AuxStruct101.w) hU aux_sym_7049 aux_sym_3429
      (fun k => R.ℛ.aux_sym_3123 (X k) (h_step_32598 k) h_step_49819 (h_step_22528 k)) (fun k => R.ℛ.aux_sym_3123 (X k) (h_step_13241 k) h_step_49819 (h_step_22528 k))
      (fun k => R.ℛ.fix (X k) (h_step_32598 k) h_step_49819 (h_step_22528 k)) (fun k => R.ℛ.fix (X k) (h_step_13241 k) h_step_49819 (h_step_22528 k))
  have hk : ∀ k, dist (aux_sym_7049 k) (aux_sym_3429 k) ^ 2 ≤
      auxDef_1180 AuxStruct101.aux_sym_3042 (algHomDef_93 AuxStruct101.a₀ (R.S k)) (E.aux_sym_205 (f k)) + R.sc'.e * R.sc'.T ^ 2 :=
    fun k => R.ℛ.dist_le_lem_383 (by omega) (by omega) (h_step_32598 k) (h_step_13241 k) h_step_49819 (h_step_22528 k)
  have h_step_26231 : ∀ b : Fin AuxStruct101.I, ∑ k : {k : R.AuxStruct203 // R.auxDef_8728 k = b},
      auxDef_1180 AuxStruct101.aux_sym_3042 (algHomDef_93 AuxStruct101.a₀ (R.S k.1)) (E.aux_sym_205 (f k.1)) ≤
        Fintype.card (L ≃ₐ[ℚ] L) * AuxStruct101.sc.n * (8 * AuxStruct101.x ^ (-27 : ℝ)) := by
    intro b
    refine le_trans (AuxNs3964.alg_hom_card_le_lem_14 (h_step_18674 p b) AuxStruct101.aux_sym_3042) ?_
    exact mul_le_mul_of_nonneg_left (hX1 p hPp) (by positivity)
  have h_step_10244 : ∑ k, auxDef_1180 AuxStruct101.aux_sym_3042 (algHomDef_93 AuxStruct101.a₀ (R.S k)) (E.aux_sym_205 (f k)) ≤
      AuxStruct101.I * (Fintype.card (L ≃ₐ[ℚ] L) * AuxStruct101.sc.n * (8 * AuxStruct101.x ^ (-27 : ℝ))) := by
    rw [← Fintype.sum_fiberwise R.auxDef_8728 (fun k => auxDef_1180 AuxStruct101.aux_sym_3042 (algHomDef_93 AuxStruct101.a₀ (R.S k)) (E.aux_sym_205 (f k)))]
    calc _ ≤ ∑ _b : Fin AuxStruct101.I, (Fintype.card (L ≃ₐ[ℚ] L) * AuxStruct101.sc.n * (8 * AuxStruct101.x ^ (-27 : ℝ)) : ℝ) :=
          Finset.sum_le_sum fun b _ => h_step_26231 b
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have aux_sym_9572 : (1 : ℝ) ≤ R.sc'.T := le_trans (by norm_num) R.sc'.aux_sym_5686
  have aux_sym_4786 : 0 < R.sc'.T := by linarith
  have h_step_14050 : R.sc'.e * R.sc'.T ^ 2 ≤ (R.Z ^ 2)⁻¹ := by
    have he : R.sc'.e ≤ (R.sc'.T ^ R.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
    have h_step_44833 : R.sc'.T ^ 8 ≤ R.sc'.T ^ R.aux_sym_2847 := pow_le_pow_right₀ aux_sym_9572 hcR
    have hZT : R.Z ^ 8 ≤ R.sc'.T := le_trans (pow_le_pow_right₀ aux_sym_1266 h_step_7795) h_step_1921.2.1
    calc R.sc'.e * R.sc'.T ^ 2 ≤ (R.sc'.T ^ 8)⁻¹ * R.sc'.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans (inv_anti₀ (pow_pos aux_sym_4786 8) h_step_44833)) (sq_nonneg _)
      _ = (R.sc'.T ^ 6)⁻¹ := by
          rw [show R.sc'.T ^ 8 = R.sc'.T ^ 6 * R.sc'.T ^ 2 by ring, mul_inv, mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero 2 aux_sym_4786.ne'), mul_one]
      _ ≤ (R.sc'.T)⁻¹ := inv_anti₀ aux_sym_4786 (le_self_pow₀ aux_sym_9572 (by norm_num))
      _ ≤ (R.Z ^ 8)⁻¹ := inv_anti₀ (pow_pos h_step_1054 8) hZT
      _ ≤ (R.Z ^ 2)⁻¹ := inv_anti₀ (pow_pos h_step_1054 2) (pow_le_pow_right₀ aux_sym_1266 (by norm_num))
  have h_step_50338 : (Fintype.card R.AuxStruct203 : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z⁻¹ := by
    calc (Fintype.card R.AuxStruct203 : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z * (R.Z ^ 2)⁻¹ :=
          mul_le_mul h_step_32987 h_step_14050 (mul_nonneg R.sc'.aux_sym_1729.le (sq_nonneg _)) h_step_1054.le
      _ = R.Z⁻¹ := by rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ h_step_1054.ne', one_mul]
  have h_step_19903 : AuxStruct101.x ^ (-27 : ℝ) = (AuxStruct101.x ^ 27)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have h_step_14082 : (AuxStruct101.sc.n : ℝ) * (AuxStruct101.x ^ 27)⁻¹ ≤ 2 * (AuxStruct101.x ^ 25)⁻¹ := by
    have hx2 : AuxStruct101.x ^ 2 ≠ 0 := pow_ne_zero 2 hx0.ne'
    have h_step_24191 : (0 : ℝ) ≤ (AuxStruct101.x ^ 25)⁻¹ := inv_nonneg.2 (pow_nonneg hx0.le _)
    rw [show AuxStruct101.x ^ 27 = AuxStruct101.x ^ 25 * AuxStruct101.x ^ 2 by ring, mul_inv, ← mul_assoc]
    calc (AuxStruct101.sc.n : ℝ) * (AuxStruct101.x ^ 25)⁻¹ * (AuxStruct101.x ^ 2)⁻¹ ≤ 2 * AuxStruct101.x ^ 2 * (AuxStruct101.x ^ 25)⁻¹ * (AuxStruct101.x ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnx h_step_24191) (inv_nonneg.2 (sq_nonneg _))
      _ = 2 * (AuxStruct101.x ^ 25)⁻¹ * (AuxStruct101.x ^ 2 * (AuxStruct101.x ^ 2)⁻¹) := by ring
      _ = 2 * (AuxStruct101.x ^ 25)⁻¹ := by rw [mul_inv_cancel₀ hx2, mul_one]
  have hS2 : dist (R.auxDef_9476 X) (aux_sym_4518 Finset.univ aux_sym_3429) ^ 2 ≤
      16 * AuxStruct101.I * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (AuxStruct101.x ^ 25)⁻¹ + R.Z⁻¹ := by
    rw [h_step_28296]
    have hs1 : ∑ k, dist (aux_sym_7049 k) (aux_sym_3429 k) ^ 2 ≤ ∑ k, auxDef_1180 AuxStruct101.aux_sym_3042 (algHomDef_93 AuxStruct101.a₀ (R.S k)) (E.aux_sym_205 (f k)) +
        Fintype.card R.AuxStruct203 * (R.sc'.e * R.sc'.T ^ 2) := by
      calc _ ≤ ∑ k, (auxDef_1180 AuxStruct101.aux_sym_3042 (algHomDef_93 AuxStruct101.a₀ (R.S k)) (E.aux_sym_205 (f k)) + R.sc'.e * R.sc'.T ^ 2) :=
            Finset.sum_le_sum fun k _ => hk k
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hI0 : (0 : ℝ) ≤ AuxStruct101.I := Nat.cast_nonneg _
    have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
    have h_step_7688 : (AuxStruct101.I : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) * AuxStruct101.sc.n * (8 * AuxStruct101.x ^ (-27 : ℝ))) ≤
        16 * AuxStruct101.I * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (AuxStruct101.x ^ 25)⁻¹ := by
      rw [h_step_19903]
      have h_step_21241 : (0 : ℝ) ≤ 8 * AuxStruct101.I * Fintype.card (L ≃ₐ[ℚ] L) := by positivity
      calc (AuxStruct101.I : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) * AuxStruct101.sc.n * (8 * (AuxStruct101.x ^ 27)⁻¹)) =
            8 * AuxStruct101.I * Fintype.card (L ≃ₐ[ℚ] L) * ((AuxStruct101.sc.n : ℝ) * (AuxStruct101.x ^ 27)⁻¹) := by ring
        _ ≤ 8 * AuxStruct101.I * Fintype.card (L ≃ₐ[ℚ] L) * (2 * (AuxStruct101.x ^ 25)⁻¹) := mul_le_mul_of_nonneg_left h_step_14082 h_step_21241
        _ = _ := by ring
    linarith
  have h_step_25505 : aux_sym_6129 (aux_sym_4518 Finset.univ aux_sym_3429 ⊞₂ R.aux_sym_4146 X aux_sym_7894) (R.aux_sym_4354 X aux_sym_7894) ≤ R.logCardDef_2 + (R.Z ^ 1)⁻¹ := h_step_19489
  have hlip : aux_sym_6129 (R.auxDef_9476 X ⊞₂ R.aux_sym_4146 X aux_sym_7894) (R.aux_sym_4354 X aux_sym_7894) - aux_sym_6129 (aux_sym_4518 Finset.univ aux_sym_3429 ⊞₂ R.aux_sym_4146 X aux_sym_7894) (R.aux_sym_4354 X aux_sym_7894) ≤
      aux_sym_2804 (R.aux_sym_4354 X aux_sym_7894) * dist (R.auxDef_9476 X ⊞₂ R.aux_sym_4146 X aux_sym_7894) (aux_sym_4518 Finset.univ aux_sym_3429 ⊞₂ R.aux_sym_4146 X aux_sym_7894) := by
    rw [aux_sym_10020.aux_sym_876 (R.auxDef_9476 X ⊞₂ R.aux_sym_4146 X aux_sym_7894), aux_sym_10020.aux_sym_876 (aux_sym_4518 Finset.univ aux_sym_3429 ⊞₂ R.aux_sym_4146 X aux_sym_7894)]
    exact aux_sym_10020.dist_le_lem_5 _ _ _
  have hdb : dist (R.auxDef_9476 X ⊞₂ R.aux_sym_4146 X aux_sym_7894) (aux_sym_4518 Finset.univ aux_sym_3429 ⊞₂ R.aux_sym_4146 X aux_sym_7894) ≤
      dist (R.auxDef_9476 X) (aux_sym_4518 Finset.univ aux_sym_3429) := by
    have h := aux_sym_10020.dist_lem_19 (R.auxDef_9476 X) (R.aux_sym_4146 X aux_sym_7894) (aux_sym_4518 Finset.univ aux_sym_3429) (R.aux_sym_4146 X aux_sym_7894)
    rwa [dist_self, add_zero] at h
  have aux_sym_6804 : 0 ≤ aux_sym_2804 (R.aux_sym_4354 X aux_sym_7894) := dist_nonneg
  have hfin := AuxNs2789.aux_lem_324 h_step_6518 aux_sym_1538 (by exact_mod_cast R.I_pos) h_step_48475 h_step_35626 aux_sym_6804 dist_nonneg hS2
  have h_step_12450 : (R.Z ^ 1)⁻¹ ≤ R.Z⁻¹ := by rw [pow_one]
  have h_step_256 : AuxStruct101.x ^ (-9 : ℝ) = (AuxStruct101.x ^ 9)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have hmul := mul_le_mul_of_nonneg_left hdb aux_sym_6804
  rw [h_step_256]
  linarith

end aux_sym_10207

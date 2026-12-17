module

public import Proofs.Galois.GaloisNumberFieldAlgHomLe21
public import Proofs.Finset.LogFinsetCardNonempty
public import Proofs.General.ExpLogSqrtLe7

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.GaloisNumberFieldNs3

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_sym_5205 : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
      AuxStruct101.sc.n ≤ R.r' ∧ (R.r' : ℝ) ≤ R.Z ∧ (AuxStruct101.sc.n : ℝ) ≤ R.Z ∧ aux_sym_7570 AuxStruct101.w R.sc' AuxStruct101.sc.n AuxStruct101.q ∧
      0 ≤ AuxStruct101.aux_sym_2363 ∧ AuxStruct101.aux_sym_2363 ≤ R.β * R.Z ∧ (R.r' : ℝ) * AuxStruct101.a₀ ≤ AuxStruct101.aux_sym_2363 ∧
      2 * (R.β * (R.Z ^ 2)⁻¹) ≤ AuxStruct101.I * AuxStruct101.a₀ * AuxStruct101.x ^ (-8 : ℝ) / (4 * (Fintype.card R.AuxStruct203 : ℝ)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hF⟩ := AuxNs3715.aux_lem_53 (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun h_step_22687 h_step_21470 aux_sym_10075 aux_sym_1105 c B => ?_⟩
  obtain ⟨aux_sym_10451, hF⟩ := hF h_step_22687 h_step_21470 aux_sym_10075 aux_sym_1105 c B
  obtain ⟨h_step_35227, h_step_3616, hB⟩ := ExpLogNs35.aux_sym_7269 ((a + 12) * cH + 10 * (a + 8)) B K₀
  refine ⟨max aux_sym_10451 h_step_35227, fun AuxStruct101 R hx => ?_⟩
  have hxF : aux_sym_10451 ≤ AuxStruct101.x := le_trans (le_max_left _ _) hx
  have hxB : h_step_35227 ≤ AuxStruct101.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, -, h_step_12497, -, -, -, -, -, hP, -⟩ := hF AuxStruct101 R hxF
  obtain ⟨h_step_6107, h_step_32021⟩ := hB AuxStruct101.x hxB
  have hx3 : (3 : ℝ) ≤ AuxStruct101.x := le_trans h_step_3616 hxB
  have hx0 : (0 : ℝ) < AuxStruct101.x := by linarith
  have hx1 : (1 : ℝ) ≤ AuxStruct101.x := by linarith
  have h_step_51966 : 0 ≤ Real.log AuxStruct101.x := Real.log_nonneg hx1
  have hS := AuxStruct101.aux_sym_4392
  have aux_sym_9572 : (1 : ℝ) ≤ AuxStruct101.sc.T := by linarith [AuxStruct101.sc.aux_sym_5686]
  have h_step_23650 : (1 : ℝ) ≤ AuxStruct101.h := le_trans (one_le_pow₀ aux_sym_9572) hS.fld_2143
  have h_step_11548 : (1 : ℝ) ≤ AuxStruct101.sc.lo :=
    le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572)) hS.aux_sym_4805
  have h_step_40926 : AuxStruct101.sc.lo ≤ AuxStruct101.sc.Y := AuxStruct101.sc.aux_le_lem_5434
  have h_step_8188 : Real.log AuxStruct101.sc.Y ≤ B * Real.log AuxStruct101.x := hS.log_fld_51
  have hn : AuxStruct101.sc.n = ⌈AuxStruct101.x⌉₊ := hS.n_eq
  have hnx : (AuxStruct101.sc.n : ℝ) ≤ AuxStruct101.x + 1 := by rw [hn]; exact (Nat.ceil_lt_add_one hx0.le).le
  have h_step_30660 : (5 : ℝ) ≤ Q := by exact_mod_cast R.fld_645
  have h_step_21179 : (Q : ℝ) ≤ K₀ := by exact_mod_cast R.fld_1327
  have h_step_36884 : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h_step_22044 : Real.log Q ≤ Real.log K₀ := Real.log_le_log (by linarith) h_step_21179
  have hK0 : 0 ≤ Real.log K₀ := by linarith
  have h_step_33325 : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_3.two_le
  have h_step_34688 : Real.log R.q₀ ≤ Real.log 2 + ((a + 12) * cH + 10 * (a + 8)) * Real.log AuxStruct101.x := by
    have h1 := Real.log_le_log (by linarith) R.fld_2985
    rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h1
  have h_step_16607 : 0 ≤ Real.log R.q₀ := Real.log_nonneg (by linarith)
  have h_step_46418 := AuxStruct101.log_fld_26
  have h_step_18359 := AuxStruct101.aux_sym_1894
  have h_step_27044 : (0 : ℝ) < AuxStruct101.q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero AuxStruct101.fld_337.out)
  have h_step_31835 : Real.log AuxStruct101.q < (R.r' + 1) * Real.log Q + AuxStruct101.sc.n * Real.log R.q₀ + 3 * Real.log AuxStruct101.sc.lo := by
    have h := Real.log_lt_log h_step_27044 R.fld_747
    have h_step_42869 : ((Q : ℝ) ^ (R.r' + 1)) ≠ 0 := pow_ne_zero _ (by linarith : (0 : ℝ) < Q).ne'
    have h_step_38578 : ((R.q₀ : ℝ) ^ AuxStruct101.sc.n) ≠ 0 := pow_ne_zero _ (by linarith : (0 : ℝ) < R.q₀).ne'
    have h_step_20607 : (AuxStruct101.sc.lo ^ 3) ≠ 0 := pow_ne_zero _ (by linarith)
    rw [Real.log_mul (mul_ne_zero h_step_42869 h_step_38578) h_step_20607, Real.log_mul h_step_42869 h_step_38578, Real.log_pow, Real.log_pow,
      Real.log_pow] at h
    push_cast at h
    linarith
  have h_step_35126 : Real.log AuxStruct101.sc.lo ≤ B * Real.log AuxStruct101.x :=
    le_trans (Real.log_le_log (by linarith) h_step_40926) h_step_8188
  have e1 : (AuxStruct101.sc.n : ℝ) * Real.log Q ≤ (AuxStruct101.x + 1) * Real.log K₀ :=
    mul_le_mul hnx h_step_22044 (by linarith) (by linarith)
  have e2 : (AuxStruct101.sc.n : ℝ) * Real.log R.q₀ ≤ (AuxStruct101.x + 1) * (Real.log 2 + ((a + 12) * cH + 10 * (a + 8)) * Real.log AuxStruct101.x) :=
    mul_le_mul hnx h_step_34688 h_step_16607 (by linarith)
  have aux_sym_7858 : Real.log K₀ ≤ (AuxStruct101.x + 1) * Real.log K₀ := le_mul_of_one_le_left hK0 (by linarith)
  have h_step_37341 : (AuxStruct101.sc.n : ℝ) * Real.log Q ≤ R.r' * Real.log Q := by
    linarith [e1, e2, aux_sym_7858, h_step_35126, h_step_6107, h_step_46418, h_step_31835, h_step_22044]
  have hnr : AuxStruct101.sc.n ≤ R.r' := by
    have : (AuxStruct101.sc.n : ℝ) ≤ R.r' := le_of_mul_le_mul_right h_step_37341 (by linarith)
    exact_mod_cast this
  have h_step_18664 : (0 : ℝ) < Q := by linarith
  have h_step_5426 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ AuxStruct101.sc.n * AuxStruct101.sc.lo ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ h_step_11548)
  have h_step_37700 : (Q : ℝ) ^ R.r' ≤ AuxStruct101.q :=
    calc (Q : ℝ) ^ R.r' = (Q : ℝ) ^ R.r' * 1 := (mul_one _).symm
      _ ≤ (Q : ℝ) ^ R.r' * ((R.q₀ : ℝ) ^ AuxStruct101.sc.n * AuxStruct101.sc.lo ^ 3) :=
          mul_le_mul_of_nonneg_left h_step_5426 (pow_pos h_step_18664 _).le
      _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ AuxStruct101.sc.n * AuxStruct101.sc.lo ^ 3 := by ring
      _ ≤ AuxStruct101.q := R.fld_1505
  have h_step_28407 : (R.r' : ℝ) * Real.log Q ≤ Real.log AuxStruct101.q := by
    rw [← Real.log_pow]; exact Real.log_le_log (pow_pos h_step_18664 _) h_step_37700
  have h_step_15027 : (R.r' : ℝ) ≤ 2 * AuxStruct101.x ^ 2 := by
    have : (R.r' : ℝ) ≤ R.r' * Real.log Q := le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_36884
    linarith
  have aux_sym_1538 : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have ha0 := R.fld_404
  have h_step_42549 : AuxStruct101.x ^ (120 : ℕ) ≤ AuxStruct101.x ^ (4 * (a + 30)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have h_step_40725 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have aux_sym_1266 : (R.q₀ : ℝ) ^ 3 * AuxStruct101.x ^ 120 ≤ R.Z :=
    le_trans (mul_le_mul h_step_40725 h_step_42549 (by positivity) (by positivity)) R.alg_hom_card_fld
  have h_step_22925 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have h_step_52480 : AuxStruct101.x ^ 120 ≤ R.Z := le_trans (le_mul_of_one_le_left (by positivity) h_step_22925) aux_sym_1266
  have h_step_43663 : (8 : ℝ) ≤ AuxStruct101.x ^ 112 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ AuxStruct101.x) 112)
  have h_step_23563 : 8 * AuxStruct101.x ^ 8 ≤ AuxStruct101.x ^ 120 := by
    have h1 : AuxStruct101.x ^ 120 = AuxStruct101.x ^ 8 * AuxStruct101.x ^ 112 := by ring
    rw [h1, mul_comm]
    exact mul_le_mul_of_nonneg_left h_step_43663 (by positivity)
  have h_step_35744 : AuxStruct101.x ^ 2 ≤ AuxStruct101.x ^ 8 := pow_le_pow_right₀ hx1 (by norm_num)
  have h_step_53569 : 2 * AuxStruct101.x ^ 2 ≤ AuxStruct101.x ^ 120 := by linarith [h_step_23563, h_step_35744, sq_nonneg AuxStruct101.x]
  have h_step_27059 : 3 * AuxStruct101.x ≤ AuxStruct101.x ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hx3 hx0.le
  have h_step_24270 : AuxStruct101.x + 1 ≤ 2 * AuxStruct101.x ^ 2 := by linarith
  have ha₀ : AuxStruct101.a₀ = AuxStruct101.h * AuxStruct101.x := rfl
  have h_step_19783 : AuxStruct101.aux_sym_2363 = 2 * AuxStruct101.x ^ 2 * AuxStruct101.a₀ := rfl
  have h_step_52179 : 0 ≤ AuxStruct101.a₀ := by rw [ha₀]; positivity
  have h_step_31928 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
  have h_step_14378 : AuxStruct101.sc.n ≤ AuxStruct101.aux_sym_3042 := by
    rw [hn]
    exact Nat.ceil_mono (by linarith)
  have h_step_40752 : (1 : ℝ) ≤ R.sc'.Y := by linarith [R.Y'_eq, AuxStruct101.sc.aux_le_lem_6323]
  obtain ⟨hA1, hA2⟩ := h_step_12497
  have h_step_49871 : (0 : ℝ) ≤ R.sc'.lo := by linarith [R.fld_2492]
  have hZ2 : (R.q₀ : ℝ) ^ 3 * (2 * AuxStruct101.x ^ 2) ≤ R.Z :=
    le_trans (mul_le_mul_of_nonneg_left h_step_53569 h_step_31928.le) aux_sym_1266
  have hP1 : (1 : ℝ) ≤ Fintype.card R.AuxStruct203 := by
    have : 0 < Fintype.card R.AuxStruct203 := by
      have : 0 < R.aux_decl_444 := by unfold AuxNs3715.aux_decl_444 auxDef_2439; omega
      have : 0 < AuxStruct101.I := R.I_pos
      simp only [AuxNs3715.AuxStruct203, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      positivity
    exact_mod_cast this
  have hI1 : (1 : ℝ) ≤ AuxStruct101.I := by exact_mod_cast R.I_pos
  refine ⟨hnr, le_trans h_step_15027 (le_trans h_step_53569 h_step_52480), le_trans hnx (le_trans h_step_24270 (le_trans h_step_53569 h_step_52480)),
    And.intro (le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_step_40752 h_step_14378) h_step_49871) hA1) hA2,
    by rw [h_step_19783]; positivity, ?_, ?_, ?_⟩
  · rw [h_step_19783, R.β_eq, ← ha₀, div_mul_eq_mul_div, le_div_iff₀ h_step_31928]
    have := mul_le_mul_of_nonneg_left hZ2 h_step_52179
    linarith
  · rw [h_step_19783]
    exact mul_le_mul_of_nonneg_right h_step_15027 h_step_52179
  · have h_step_50234 : AuxStruct101.x ^ (-8 : ℝ) = (AuxStruct101.x ^ 8)⁻¹ := by
      rw [Real.rpow_neg hx0.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h_step_1054 : (0 : ℝ) < R.Z := by linarith [R.aux_sym_5516]
    have key : 8 * (Fintype.card R.AuxStruct203 : ℝ) * AuxStruct101.x ^ 8 ≤ AuxStruct101.I * (R.q₀ : ℝ) ^ 3 * R.Z ^ 2 := by
      have h1 : (Fintype.card R.AuxStruct203 : ℝ) * (8 * AuxStruct101.x ^ 8) ≤ R.Z * R.Z :=
        mul_le_mul hP (le_trans h_step_23563 h_step_52480) (by positivity) h_step_1054.le
      have h2 : (1 : ℝ) ≤ AuxStruct101.I * (R.q₀ : ℝ) ^ 3 := one_le_mul_of_one_le_of_one_le hI1 h_step_22925
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg R.Z)
      linarith
    rw [h_step_50234, R.β_eq, ← ha₀, le_div_iff₀ (by positivity)]
    have h_step_53264 : (0 : ℝ) < AuxStruct101.x ^ 8 := by positivity
    have lhs : 2 * (AuxStruct101.a₀ / (R.q₀ : ℝ) ^ 3 * (R.Z ^ 2)⁻¹) * (4 * (Fintype.card R.AuxStruct203 : ℝ)) =
        AuxStruct101.a₀ * (8 * Fintype.card R.AuxStruct203) / ((R.q₀ : ℝ) ^ 3 * R.Z ^ 2) := by
      ring
    have rhs : AuxStruct101.I * AuxStruct101.a₀ * (AuxStruct101.x ^ 8)⁻¹ = AuxStruct101.a₀ * AuxStruct101.I / AuxStruct101.x ^ 8 := by
      ring
    rw [lhs, rhs, div_le_div_iff₀ (by positivity) h_step_53264]
    have := mul_le_mul_of_nonneg_left key h_step_52179
    linarith

end aux_sym_10207.GaloisNumberFieldNs3

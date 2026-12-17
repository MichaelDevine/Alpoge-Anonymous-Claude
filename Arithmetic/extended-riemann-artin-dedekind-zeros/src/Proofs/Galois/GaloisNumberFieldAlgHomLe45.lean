module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Galois.GaloisNumberFieldRingHomLt2
public import Proofs.General.ExpLogSqrtLe5

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs3715.sum_le_lem_98 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
      ∑ p ∈ R.aux_sym_910, AuxStruct101.w.logCardDef_9 p * AuxStruct101.aux_sym_2818 p ≤ AuxStruct101.a₀ * AuxStruct101.x ^ 2 := by
  intro β₀ A a K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 c B
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 2 + 2 * (|G| + 1) := ⟨_, rfl⟩
  have aux_sym_6142 : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨x₁, hx₁⟩ := exp_log_le_lem_93 (2 * k * (1 + k))
  refine ⟨x₁, fun AuxStruct101 R hx => ?_⟩
  obtain ⟨he, hK⟩ := hx₁ AuxStruct101.x hx
  have hx0 : 0 < AuxStruct101.x := lt_of_lt_of_le (Real.exp_pos 1) he
  have hx1 : 1 ≤ AuxStruct101.x := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) he
  have aux_sym_2961 : 1 ≤ Real.log AuxStruct101.x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have aux_sym_8602 : 0 ≤ AuxStruct101.h := le_trans (pow_nonneg (by linarith [R.aux_sym_5516]) _) R.fld_2191
  have ha₀ : 0 ≤ AuxStruct101.a₀ := mul_nonneg aux_sym_8602 hx0.le
  have hsum : ∑ p ∈ R.aux_sym_910, AuxStruct101.w.logCardDef_9 p * AuxStruct101.aux_sym_2818 p =
      ((AuxStruct101.aux_sym_3042 : ℝ) * AuxStruct101.a₀) * ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P := by
    calc ∑ p ∈ R.aux_sym_910, AuxStruct101.w.logCardDef_9 p * AuxStruct101.aux_sym_2818 p =
        ∑ p ∈ R.aux_sym_910, AuxStruct101.w.logCardDef_9 p * (fun n : ℕ => (AuxStruct101.aux_sym_3042 : ℝ) * AuxStruct101.a₀ / n) (p.1.P : ℕ) := rfl
      _ = ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
          Real.log P * (fun n : ℕ => (AuxStruct101.aux_sym_3042 : ℝ) * AuxStruct101.a₀ / n) P :=
            R.prime_log_lt_lem (fun n : ℕ => (AuxStruct101.aux_sym_3042 : ℝ) * AuxStruct101.a₀ / n)
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun P _ => by beta_reduce; ring
  have h_step_30075 : 1 ≤ R.q₀ ^ 2 := Nat.one_le_pow _ _ R.prime_fld_3.pos
  have hS := prime_log_le_lem_3 (R.q₀ ^ 2) K₀ h_step_30075
  have hS0 : 0 ≤ ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P :=
    Finset.sum_nonneg fun P _ => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have h_step_8977 : Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) ≤ k * Real.log AuxStruct101.x := by
    have h_step_54865 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.prime_fld_3.pos
    have hlq : Real.log R.q₀ ≤ 1 + |G| * Real.log AuxStruct101.x := by
      have hle : (R.q₀ : ℝ) ≤ 2 * AuxStruct101.x ^ G := by rw [hG]; exact R.fld_2985
      calc Real.log R.q₀ ≤ Real.log (2 * AuxStruct101.x ^ G) := Real.log_le_log h_step_54865 hle
        _ = Real.log 2 + G * Real.log AuxStruct101.x := by
            rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0]
        _ ≤ 1 + |G| * Real.log AuxStruct101.x := by
            have h2 : Real.log 2 ≤ 1 := by
              have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
            have h3 : G * Real.log AuxStruct101.x ≤ |G| * Real.log AuxStruct101.x :=
              mul_le_mul_of_nonneg_right (le_abs_self G) (by linarith)
            linarith
    rw [Nat.cast_pow, Real.log_pow]
    have : 0 ≤ |G| * Real.log AuxStruct101.x := mul_nonneg (abs_nonneg G) (by linarith)
    rw [hk]; push_cast; nlinarith
  have h_step_24873 : 0 ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have h_step_49971 : ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P ≤
      k * (1 + k) * Real.log AuxStruct101.x ^ 2 := by
    have h_step_37625 : 0 ≤ k * Real.log AuxStruct101.x := mul_nonneg aux_sym_6142 (by linarith)
    calc _ ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ)) := hS
      _ ≤ (k * Real.log AuxStruct101.x) * (1 + k * Real.log AuxStruct101.x) :=
          mul_le_mul h_step_8977 (by linarith) (by linarith) h_step_37625
      _ ≤ k * (1 + k) * Real.log AuxStruct101.x ^ 2 := by
          have t : k * Real.log AuxStruct101.x ≤ k * Real.log AuxStruct101.x ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith) aux_sym_6142
          nlinarith
  have aux_sym_1714 : (AuxStruct101.aux_sym_3042 : ℝ) ≤ 2 * AuxStruct101.x * Real.log AuxStruct101.x ^ 2 := by
    have h0 : 0 ≤ AuxStruct101.x * Real.log AuxStruct101.x ^ 2 := by positivity
    have h1 : 1 ≤ AuxStruct101.x * Real.log AuxStruct101.x ^ 2 :=
      one_le_mul_of_one_le_of_one_le hx1 (one_le_pow₀ aux_sym_2961)
    have := Nat.ceil_lt_add_one h0
    unfold aux_sym_2318.aux_sym_3042
    linarith
  calc ∑ p ∈ R.aux_sym_910, AuxStruct101.w.logCardDef_9 p * AuxStruct101.aux_sym_2818 p
      = ((AuxStruct101.aux_sym_3042 : ℝ) * AuxStruct101.a₀) * ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P := hsum
    _ ≤ (2 * AuxStruct101.x * Real.log AuxStruct101.x ^ 2 * AuxStruct101.a₀) * (k * (1 + k) * Real.log AuxStruct101.x ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right aux_sym_1714 ha₀) h_step_49971 hS0
          (mul_nonneg (by positivity) ha₀)
    _ = AuxStruct101.a₀ * AuxStruct101.x * (2 * k * (1 + k) * Real.log AuxStruct101.x ^ 4) := by ring
    _ ≤ AuxStruct101.a₀ * AuxStruct101.x * AuxStruct101.x := mul_le_mul_of_nonneg_left hK (mul_nonneg ha₀ hx0.le)
    _ = AuxStruct101.a₀ * AuxStruct101.x ^ 2 := by ring

theorem AuxNs3715.log_sqrt_le_lem_8 :
    ∀ (C : ℝ) (β₀ A a : ℝ) (K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
      C * AuxStruct101.w.aux_sym_9065 * R.Z ^ 20 * Real.log (R.Z ^ 20 * (1 + aux_sym_153 R.fld_382 R.supp +
          AuxStruct101.a₀ * AuxStruct101.x ^ 5 * Real.sqrt AuxStruct101.I) / (AuxStruct101.x * (1 + aux_sym_153 R.fld_382 R.supp))⁻¹) ^ 2 + 10 ≤ AuxStruct101.h := by
  intro C β₀ A a K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 c B
  refine ⟨6000 * |C| + 2, fun AuxStruct101 R hx => ?_⟩
  have hx1 : 1 ≤ AuxStruct101.x := by have := abs_nonneg C; linarith
  have hx0 : 0 < AuxStruct101.x := by linarith
  have h_step_15935 : 1 ≤ 4 * (a + 30) := by linarith [R.fld_404]
  have aux_sym_1386 : 1 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    one_le_pow₀ (by exact_mod_cast R.prime_fld_3.one_lt.le)
  have h_step_25315 : AuxStruct101.x ^ (4 * (a + 30)) ≤ R.Z :=
    le_trans (le_mul_of_one_le_left (Real.rpow_nonneg hx0.le _) aux_sym_1386) R.alg_hom_card_fld
  have h_step_48475 : AuxStruct101.x ≤ R.Z := by
    calc AuxStruct101.x = AuxStruct101.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ AuxStruct101.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 h_step_15935
      _ ≤ R.Z := h_step_25315
  have h_step_48370 : 6000 * |C| + 2 ≤ R.Z := le_trans hx h_step_48475
  have h_step_54337 : 0 ≤ aux_sym_153 R.fld_382 R.supp := by
    unfold aux_sym_153
    exact Finset.sum_nonneg fun p _ =>
      mul_nonneg (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) (R.fld_382 p).aux_sym_596
  have aux_sym_1266 : 1 ≤ R.Z := by linarith [R.aux_sym_5516]
  have aux_sym_10160 : |AuxStruct101.w.aux_sym_9065| ≤ R.Z := by
    rcases le_or_gt |AuxStruct101.w.aux_sym_9065| 1 with h | h
    · linarith
    · calc |AuxStruct101.w.aux_sym_9065| = |AuxStruct101.w.aux_sym_9065| ^ 1 := (pow_one _).symm
        _ ≤ |AuxStruct101.w.aux_sym_9065| ^ 10 := pow_le_pow_right₀ h.le (by norm_num)
        _ = AuxStruct101.w.aux_sym_9065 ^ 10 := Even.pow_abs (by decide) _
        _ ≤ R.Z := R.aux_sym_5715
  have hh : R.Z ^ (10 * aux_sym_1105 + 100) ≤ AuxStruct101.h :=
    le_trans (pow_le_pow_right₀ aux_sym_1266 (by omega)) R.fld_2191
  have hI1 : (1 : ℝ) ≤ AuxStruct101.I := by exact_mod_cast R.I_pos
  have h_step_52889 : Real.sqrt AuxStruct101.I ≤ AuxStruct101.I := by
    calc Real.sqrt AuxStruct101.I ≤ Real.sqrt ((AuxStruct101.I : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = AuxStruct101.I := Real.sqrt_sq (by linarith)
  have aux_sym_6589 : AuxStruct101.x ^ 6 * Real.sqrt AuxStruct101.I ≤ R.Z := by
    calc AuxStruct101.x ^ 6 * Real.sqrt AuxStruct101.I ≤ AuxStruct101.x ^ 6 * AuxStruct101.x ^ a :=
          mul_le_mul_of_nonneg_left (le_trans h_step_52889 AuxStruct101.aux_sym_4974) (by positivity)
      _ = AuxStruct101.x ^ ((6 : ℝ) + a) := by
          rw [Real.rpow_add hx0, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ ≤ AuxStruct101.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.fld_404])
      _ ≤ R.Z := h_step_25315
  exact log_le_of_exp_lem_5 C R.Z AuxStruct101.h (aux_sym_153 R.fld_382 R.supp) AuxStruct101.x (Real.sqrt AuxStruct101.I) AuxStruct101.w.aux_sym_9065 aux_sym_1105 R.aux_sym_5516 h_step_48370 hx1 h_step_48475
    h_step_54337 R.aux_sym_1081 aux_sym_10160 hh (Real.sqrt_nonneg _) aux_sym_6589

end aux_sym_10207

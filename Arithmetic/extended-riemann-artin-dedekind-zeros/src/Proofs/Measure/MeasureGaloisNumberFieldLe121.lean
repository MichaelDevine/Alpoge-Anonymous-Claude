module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasurableMeasureIntegrableMem4

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs1747
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_le_lem_24 (E : AuxNs3964 L) : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
  have h5 : (2 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by
    have := E.aux_sym_10850
    exact_mod_cast (by omega : 2 ≤ (E.p.1.P : ℕ))
  have h1 : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by exact_mod_cast Nat.lt_two_pow_self
  have h2 := pow_le_pow_left₀ (by norm_num) h5 (Fintype.card E.w.D)
  linarith [E.pow_le]

theorem alg_hom_card_le_lem_9 (E : AuxNs3964 L) : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z := by
  have h1 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, ← NumberField.RingOfIntegers.rank,
      Module.finrank_eq_card_basis (E.w.aux_decl_33 1)]
  rw [h1]
  exact card_le_lem_24 E

theorem aux_le_lem_9199 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m : ℕ) (a : aux_sym_4209 L), aux_sym_4209.aux_sym_7508 E.g m a → (m : ℝ) ≤ E.Z → aux_sym_10827 m a a ≤ E.Z ^ 3 := by
  refine ⟨0, fun E _ m a ha hm => ?_⟩
  have h_step_27655 : (E.g.K : ℝ) * E.g.η ≤ E.Z := by
    have := Real.add_one_le_exp ((E.g.K : ℝ) * E.g.η)
    linarith [E.aux_sym_4968]
  have h_step_45364 : 0 ≤ (E.g.K : ℝ) * E.g.η := mul_nonneg (Nat.cast_nonneg _) E.g.fld_2681.le
  have aux_sym_5944 : 0 ≤ E.Z := by linarith [E.aux_sym_5516]
  calc aux_sym_10827 m a a = ∑ τ, integralNnrealFinsetDef m (a τ) (a τ) := rfl
    _ ≤ ∑ h_step_19962 : L ≃ₐ[ℚ] L, (m : ℝ) * (E.g.K * E.g.η) :=
        Finset.sum_le_sum fun τ _ => le_of_measurable_nnreal_lem_7 (ha τ).2.1 (ha τ).2.2 (ha τ).1.1
    _ = Fintype.card (L ≃ₐ[ℚ] L) * ((m : ℝ) * (E.g.K * E.g.η)) := by simp
    _ ≤ E.Z * (E.Z * E.Z) :=
        mul_le_mul (alg_hom_card_le_lem_9 E) (mul_le_mul hm h_step_27655 h_step_45364 aux_sym_5944) (mul_nonneg (Nat.cast_nonneg _) h_step_45364) aux_sym_5944
    _ = E.Z ^ 3 := by ring

theorem exp_sqrt_le_of_log_lem {x Z : ℝ} (h : Real.log x ≤ Real.sqrt Z) : |x| ≤ Real.exp (Real.sqrt Z) := by
  rcases eq_or_ne x 0 with hx | hx
  · rw [hx, abs_zero]
    exact (Real.exp_pos _).le
  · rw [← Real.exp_log (abs_pos.2 hx), Real.log_abs]
    exact Real.exp_le_exp.2 h

theorem aux_sym_10919 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m : ℕ) (a : aux_sym_4209 L), 1 ≤ m → m ≤ E.sc.n → (m : ℝ) ≤ E.Z → aux_sym_4209.aux_sym_7508 E.g m a → E.AuxNs2627 m a E.top := by
  refine ⟨8, fun E hE m a h1 h2 h3 ha => ⟨h1, h2, h3, ha, ?_, ?_⟩⟩
  · have aux_sym_5944 : 100 ≤ E.Z := E.aux_sym_5516
    have hY := exp_sqrt_le_of_log_lem E.aux_sym_433
    have hlo := exp_sqrt_le_of_log_lem E.aux_sym_8071
    have hs : Real.sqrt E.Z ≤ E.Z := by
      calc Real.sqrt E.Z ≤ Real.sqrt (E.Z ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = E.Z := Real.sqrt_sq (by linarith)
    have hle : E.sc.Y ^ m * E.sc.lo ≤ Real.exp ((m + 1) * Real.sqrt E.Z) := by
      calc E.sc.Y ^ m * E.sc.lo ≤ |E.sc.Y ^ m * E.sc.lo| := le_abs_self _
        _ = |E.sc.Y| ^ m * |E.sc.lo| := by rw [abs_mul, abs_pow]
        _ ≤ Real.exp (Real.sqrt E.Z) ^ m * Real.exp (Real.sqrt E.Z) :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hY m) hlo (abs_nonneg _) (by positivity)
        _ = Real.exp ((m + 1) * Real.sqrt E.Z) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            ring_nf
    have aux_sym_4200 : (m + 1) * Real.sqrt E.Z ≤ ⌈2 * E.Z ^ 2⌉₊ := by
      have := Real.sqrt_nonneg E.Z
      calc (m + 1) * Real.sqrt E.Z ≤ (E.Z + E.Z) * E.Z := mul_le_mul (by linarith) hs this (by linarith)
        _ = 2 * E.Z ^ 2 := by ring
        _ ≤ ⌈2 * E.Z ^ 2⌉₊ := Nat.le_ceil _
    have hN : ⌈2 * E.Z ^ 2⌉₊ ≤ ⌈E.Z ^ 5⌉₊ := by
      apply Nat.ceil_mono
      have h_step_54981 : E.Z ^ 2 * 2 ≤ E.Z ^ 2 * E.Z ^ 3 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      nlinarith
    have hP : (3 : ℝ) ≤ (E.P : ℝ) := by
      have h5 : 5 ≤ E.P := E.aux_sym_10850
      exact_mod_cast (by omega : 3 ≤ E.P)
    calc E.sc.Y ^ m * E.sc.lo ≤ Real.exp ((m + 1) * Real.sqrt E.Z) := hle
      _ ≤ Real.exp (⌈2 * E.Z ^ 2⌉₊ : ℕ) := Real.exp_le_exp.2 aux_sym_4200
      _ = Real.exp 1 ^ ⌈2 * E.Z ^ 2⌉₊ := (Real.exp_one_pow _).symm
      _ ≤ 3 ^ ⌈2 * E.Z ^ 2⌉₊ := pow_le_pow_left₀ (Real.exp_pos _).le
          (Real.exp_one_lt_d9.le.trans (by norm_num)) _
      _ ≤ (E.P : ℝ) ^ ⌈2 * E.Z ^ 2⌉₊ := pow_le_pow_left₀ (by norm_num) hP _
      _ ≤ (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := pow_le_pow_right₀ (by linarith) hN
      _ = (E.top : ℝ) := by rw [AuxNs3964.top, Nat.cast_pow]
  · have aux_sym_5944 : 100 ≤ E.Z := E.aux_sym_5516
    have hT : E.Z ^ 8 ≤ E.sc.T := hE.2.1
    have h5 : 5 ≤ E.P := E.aux_sym_10850
    have hP0 : (0 : ℝ) < E.P := by exact_mod_cast (by omega : 0 < E.P)
    have hP1 : (1 : ℝ) ≤ E.P := by exact_mod_cast (by omega : 1 ≤ E.P)
    have h_step_55398 : Real.log E.Z ≤ E.Z := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < E.Z)
      linarith
    have h_step_34532 : 0 ≤ Real.log E.Z := Real.log_nonneg (by linarith)
    have hD : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos hP0 _) E.pow_le
    have hc : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have htop : Real.log (E.top : ℝ) = ⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ) := by
      rw [AuxNs3964.top, Nat.cast_pow, Real.log_pow]
    rw [htop]
    calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
        = ⌈E.Z ^ 5⌉₊ * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z :=
          mul_le_mul hc (hD.trans h_step_55398) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hP1))
            (by positivity)
      _ ≤ E.Z ^ 8 := by
          have e1 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
          have e0 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
          have e2 : E.Z ^ 2 * E.Z ^ 6 = E.Z ^ 8 := by ring
          have aux_sym_755 := mul_le_mul_of_nonneg_right e0 (by positivity : (0 : ℝ) ≤ E.Z ^ 6)
          have aux_sym_7858 : (E.Z ^ 5 + 1) * E.Z = E.Z ^ 6 + E.Z := by ring
          linarith
      _ ≤ E.sc.T := hT

end aux_sym_10207.AuxNs3964.AuxNs1747

end

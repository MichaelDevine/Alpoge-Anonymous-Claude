module

public import Proofs.Measure.MeasureExpLog5
public import Proofs.General.LogNnrealDefs4
public import Proofs.Measure.MeasurePrimeExpDefs
public import Proofs.Measure.MeasurableMeasureExpLe3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs5434

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.MeasurableMeasureNs82

set_option maxHeartbeats 800000 in
theorem log_nnreal_le_lem_48 : ∀ c' : ℕ, ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    {lo U zc Θ : ℝ} {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_43816]
    [Nonempty σ] {e : aux_sym_6449 Pl h_step_43816 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} (hH : AuxNs327 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    aux_sym_6649 c Θ sc h η (Fintype.card σ) → AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → 1 ≤ Hn →
    ∃ (g : aux_sym_6503) (Q : σ → ℕ) (_ : ∀ α, NeZero (Q α)), g.β = h ∧ g.η = η ∧ AuxNs1240 c' sc g ∧
      (g.β * sc.T) ^ c' ≤ sc.G ∧
      AuxNs124.AuxNs5511 c' sc g e (aux_sym_9581 h η (auxDef_10359 A f)) m 0 k₁.toNat 5 q Q
        (Hn + ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) ∧
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U ∧
        ∀ z : ℝ, (∀ α', Real.log (q α') ≤ z) → Real.log (Q α) ≤ z + Real.log Hn + 10 * Θ) ∧
      ∀ α, Nonempty (w.AuxNs3805 sc (Q α) (aux_sym_9581 h η (auxDef_10359 A f) α)) := by
  intro c'
  refine ⟨c' + 1, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc Θ σ Pl h_step_43816 _ _ _ _ _ _ e f A q _ a k ν Hn J ϖ lam t hH h_step_31412 hSup h_step_972 hlo
    hU hUT h_step_38948
  classical
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have h_step_13241 : 1 ≤ sc.T ^ (c' + 1) := one_le_pow₀ aux_sym_9572
  have h_step_23650 : 1 ≤ h := h_step_13241.trans h_step_31412.aux_sym_10381
  have aux_sym_8602 : 0 < h := by linarith
  have h_step_36435 : 1 ≤ h * sc.T := by nlinarith
  have h_step_31917 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have hΘ : Real.log sc.T ≤ Θ := h_step_31412.aux_sym_10458
  have h_step_23845 : 0 ≤ Θ := h_step_31917.trans hΘ
  have h_step_54713 : (h * sc.T) ^ (c' + 1) ≤ sc.lo := h_step_31412.aux_sym_4805
  have h_step_40752 : 1 ≤ sc.Y := ((one_le_pow₀ h_step_36435).trans h_step_54713).trans (aux_le_lem_5434 sc)
  have h_step_33655 : 0 < sc.Y := by linarith
  have h_step_17450 : (c' : ℝ) * Real.log (h * sc.T) ≤ Θ := by
    have h1 : ((c' + 1 : ℕ) : ℝ) * Real.log (h * sc.T) ≤ Real.log sc.Y := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (h_step_54713.trans (aux_le_lem_5434 sc))
    have h2 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg h_step_36435
    push_cast at h1
    nlinarith [h_step_31412.log_fld_49]
  have aux_sym_5406 : (h * sc.T) ^ c' ≤ Real.exp Θ := by
    calc (h * sc.T) ^ c' = Real.exp (c' * Real.log (h * sc.T)) := by
          rw [← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 h_step_17450
  have h_step_29079 : sc.Y ^ sc.n ≤ Real.exp Θ := by
    calc sc.Y ^ sc.n = Real.exp (sc.n * Real.log sc.Y) := by
          rw [← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 h_step_31412.log_fld_55
  have h_step_19766 : sc.T ^ (1 / 100 : ℝ) ≤ Real.exp Θ := by
    rw [Real.rpow_def_of_pos aux_sym_4786]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h_step_39840 : sc.T ≤ Real.exp Θ := by
    calc sc.T = Real.exp (Real.log sc.T) := (Real.exp_log aux_sym_4786).symm
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 hΘ
  have h_step_21241 : (8 : ℝ) ≤ Real.exp Θ := by linarith
  have h_step_31524 : 1 ≤ sc.T ^ (1 / 100 : ℝ) := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have hr : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  obtain ⟨α₀⟩ := (inferInstance : Nonempty σ)
  have aux_sym_1386 : ∀ α, (1 : ℝ) ≤ q α := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α))
  have h_step_7959 : ∀ α, 0 ≤ Real.log (q α) := fun α => Real.log_nonneg (aux_sym_1386 α)
  have h_step_14040 : 0 ≤ ((c' + 1 : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_step_31917
  have h_step_38067 : Real.log Hn ≤ U := by
    have := hU α₀
    have := h_step_7959 α₀
    linarith
  have hUle : U ≤ sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T := by linarith
  have h_step_41736 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 100 := by
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have h3 : (2 : ℝ) ^ (1000 : ℕ) ≤ sc.T := le_trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 1000).trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 1000 ≤ 5000))) h_step_31412.aux_sym_4140.1
      calc (2 : ℝ) = ((2 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h3 (by norm_num)
    have hTs : sc.T = (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
    have hs0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    generalize sc.T ^ (1 / 1000 : ℝ) = s at h2 hTs hs0 ⊢
    rw [hTs]
    have h4 : s * 100 ≤ s ^ 1000 := by
      have h5 : (100 : ℝ) ≤ 2 ^ 999 := by
        calc (100 : ℝ) ≤ 2 ^ 7 := by norm_num
          _ ≤ 2 ^ 999 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      calc s * 100 ≤ s * 2 ^ 999 := by gcongr
        _ ≤ s * s ^ 999 := by gcongr
        _ = s ^ 1000 := by ring
    linarith
  obtain ⟨H, h_step_41540⟩ : ∃ H : ℝ, H = Hn + (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) := ⟨_, rfl⟩
  have h_step_5161 : (0 : ℝ) ≤ (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) := Nat.cast_nonneg _
  have hfl : (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := Nat.floor_le (by positivity)
  have h_step_6656 : 1 ≤ H := by rw [h_step_41540]; linarith
  have h_step_789 : H ≤ 2 * Hn * sc.T ^ (1 / 100 : ℝ) := by rw [h_step_41540]; nlinarith
  have h_step_39491 : Real.log H ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h1 : Real.log H ≤ Real.log 2 + Real.log Hn + (1 / 100) * Real.log sc.T := by
      calc Real.log H ≤ Real.log (2 * Hn * sc.T ^ (1 / 100 : ℝ)) := Real.log_le_log (by linarith) h_step_789
        _ = _ := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
            Real.log_rpow aux_sym_4786]
    have h2 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
    linarith
  obtain ⟨E, h_step_41183⟩ : ∃ E : ℕ, E = ⌈H * (h * sc.T) ^ c'⌉₊ := ⟨_, rfl⟩
  have hp1 : 1 ≤ (h * sc.T) ^ c' := one_le_pow₀ h_step_36435
  have hB1 : 1 ≤ H * (h * sc.T) ^ c' := one_le_mul_of_one_le_of_one_le h_step_6656 hp1
  have aux_sym_4735 : H * (h * sc.T) ^ c' ≤ E := by rw [h_step_41183]; exact Nat.le_ceil _
  have aux_sym_2947 : (E : ℝ) ≤ 2 * (H * (h * sc.T) ^ c') := by
    have h1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ H * (h * sc.T) ^ c')
    rw [h_step_41183]
    linarith
  have h_step_29637 : (E : ℝ) ≤ 4 * Hn * (Real.exp Θ * Real.exp Θ) := by
    have h1 : H * (h * sc.T) ^ c' ≤ (2 * Hn * Real.exp Θ) * Real.exp Θ := by
      refine mul_le_mul (h_step_789.trans ?_) aux_sym_5406 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left h_step_19766 (by linarith)
    linarith
  obtain ⟨M, h_step_20107⟩ : ∃ M : ℕ, M = ⌈Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c'⌉₊ := ⟨_, rfl⟩
  have h_step_13406 : 1 ≤ Real.exp (max lo 0) := Real.one_le_exp (le_max_right _ _)
  have h_step_29851 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ h_step_40752
  have aux_sym_4104 : 1 ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_step_13406 h_step_29851) hp1
  have hM1 : Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' ≤ M := by rw [h_step_20107]; exact Nat.le_ceil _
  have hM2 : (M : ℝ) ≤ 2 * (Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c') := by
    have h1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c')
    rw [h_step_20107]
    linarith
  have h_step_35219 : (M : ℝ) ≤ 2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) := by
    have h1 : Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' ≤
        Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ :=
      mul_le_mul (mul_le_mul (Real.exp_le_exp.2 (max_le hlo (by linarith))) h_step_29079 (by positivity)
        (by positivity)) aux_sym_5406 (by positivity) (by positivity)
    linarith
  have h_step_23807 : (1 : ℝ) ≤ E := hB1.trans aux_sym_4735
  have h_step_3439 : 1 ≤ E := by exact_mod_cast h_step_23807
  have h_step_12118 : (1 : ℝ) ≤ M := aux_sym_4104.trans hM1
  have h_step_27414 : 1 ≤ M := by exact_mod_cast h_step_12118
  obtain ⟨F, h_step_29193⟩ : ∃ F : σ → ℕ, F = fun α => if e.auxDef_12998 α then E else 1 := ⟨_, rfl⟩
  have aux_sym_2568 : ∀ α, 1 ≤ F α := fun α => by rw [h_step_29193]; dsimp only; split_ifs <;> omega
  have hFE : ∀ α, F α ≤ E := fun α => by rw [h_step_29193]; dsimp only; split_ifs <;> omega
  have h_step_3750 : ∀ π, F (e.up π) = E := fun π => by
    have hu : e.auxDef_12998 (e.up π) := ⟨π, rfl⟩
    rw [h_step_29193]; simp [hu]
  have h_step_11922 : ∀ π, F (e.lo π) = 1 := fun π => by
    have hn : ¬ e.auxDef_12998 (e.lo π) := by
      rintro ⟨π', h'⟩
      simp [aux_sym_6449.up, aux_sym_6449.lo] at h'
    rw [h_step_29193]; simp [hn]
  have h_step_36696 : ∀ α, (1 : ℝ) ≤ F α := fun α => by exact_mod_cast aux_sym_2568 α
  have h_step_31135 : ∀ α, (F α : ℝ) ≤ E := fun α => by exact_mod_cast hFE α
  obtain ⟨Q, h_step_49587⟩ : ∃ Q : σ → ℕ, Q = fun α => q α * M * F α := ⟨_, rfl⟩
  have aux_sym_9943 : ∀ α, (Q α : ℝ) = q α * M * F α := fun α => by rw [h_step_49587]; push_cast; ring
  have h_step_14109 : ∀ α, NeZero (Q α) := fun α => ⟨by
    rw [h_step_49587]
    exact Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne _) (by omega)) (by have := aux_sym_2568 α; omega)⟩
  have h_step_4686 : ∀ α, (M : ℝ) ≤ Q α := fun α => by
    rw [aux_sym_9943]
    calc (M : ℝ) = 1 * M * 1 := by ring
      _ ≤ q α * M * F α :=
        mul_le_mul (mul_le_mul_of_nonneg_right (aux_sym_1386 α) (Nat.cast_nonneg M)) (h_step_36696 α) zero_le_one
          (by positivity)
  have h_step_18664 : ∀ α, (0 : ℝ) < Q α := fun α => by linarith [h_step_4686 α]
  have h_step_49834 : ∀ α, Real.log (Q α) ≤ Real.log (q α) + Real.log Hn + 8 * Θ := by
    intro α
    have hb : (Q α : ℝ) ≤ q α * Hn * Real.exp (8 * Θ) := by
      rw [aux_sym_9943]
      have h1 : (M : ℝ) * F α ≤
          2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (4 * Hn * (Real.exp Θ * Real.exp Θ)) :=
        mul_le_mul h_step_35219 ((h_step_31135 α).trans h_step_29637) (by positivity) (by positivity)
      have h2 : Real.exp (8 * Θ) =
          Real.exp Θ * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ)) := by
        simp only [← Real.exp_add]; ring_nf
      have h0 : 0 ≤ Hn * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ)) :=
        mul_nonneg (by linarith) (by positivity)
      have h3 : 2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (4 * Hn * (Real.exp Θ * Real.exp Θ)) ≤
          Hn * Real.exp (8 * Θ) := by
        rw [h2]
        calc 2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (4 * Hn * (Real.exp Θ * Real.exp Θ))
            = 8 * (Hn * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ))) := by ring
          _ ≤ Real.exp Θ * (Hn * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ))) :=
            mul_le_mul_of_nonneg_right h_step_21241 h0
          _ = _ := by ring
      calc (q α : ℝ) * M * F α = q α * (M * F α) := by ring
        _ ≤ q α * (Hn * Real.exp (8 * Θ)) :=
          mul_le_mul_of_nonneg_left (h1.trans h3) (by linarith [aux_sym_1386 α])
        _ = _ := by ring
    have aux_sym_2439 : (0 : ℝ) < q α := by linarith [aux_sym_1386 α]
    have h_step_4532 : (0 : ℝ) < Hn := by linarith
    calc Real.log (Q α) ≤ Real.log (q α * Hn * Real.exp (8 * Θ)) := Real.log_le_log (h_step_18664 α) hb
      _ = _ := by
        rw [Real.log_mul (mul_pos aux_sym_2439 h_step_4532).ne' (Real.exp_pos _).ne', Real.log_mul aux_sym_2439.ne' h_step_4532.ne',
          Real.log_exp]
  have h_step_7095 : ∀ α, Real.log (Q α) ≤ U := fun α => by linarith [h_step_49834 α, hU α]
  have h_step_18382 : ∀ α, max lo 0 ≤ Real.log (Q α) := fun α => by
    calc max lo 0 = Real.log (Real.exp (max lo 0)) := (Real.log_exp _).symm
      _ ≤ Real.log (Q α) := by
        refine Real.log_le_log (Real.exp_pos _) ?_
        have h1 : Real.exp (max lo 0) ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' := by
          rw [mul_assoc]
          exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h_step_29851 hp1)
        linarith [h_step_4686 α]
  have h_step_50662 : (50 : ℝ) ≤ Θ := by
    have h1 : (2 : ℝ) ^ (100 : ℕ) ≤ sc.T :=
      le_trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 100).trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 100 ≤ 5000))) h_step_31412.aux_sym_4140.1
    have h2 : Real.log ((2 : ℝ) ^ (100 : ℕ)) ≤ Real.log sc.T := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_two_gt_d9
    push_cast at h2
    linarith
  have h_step_25833 : 0 < η := h_step_31412.fld_2681
  have h_step_5704 : η ≤ 1 / 50 := by
    have h1 := h_step_31412.fld_1681
    have h2 : Θ ^ (-((c' + 1 : ℕ) : ℝ)) = (Θ ^ (c' + 1))⁻¹ := by
      rw [Real.rpow_neg h_step_23845, Real.rpow_natCast]
    have h3 : Θ ≤ Θ ^ (c' + 1) := by
      calc Θ = Θ ^ 1 := (pow_one Θ).symm
        _ ≤ Θ ^ (c' + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    rw [h2] at h1
    calc η ≤ (Θ ^ (c' + 1))⁻¹ := h1
      _ ≤ Θ⁻¹ := inv_anti₀ (by linarith) h3
      _ ≤ 1 / 50 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_step_50662
  have h_step_38017 : Real.exp ((k₁.toNat : ℕ) * η) ≤ 1.9 := by
    rcases le_or_gt 0 k₁ with hk | hk
    · have hc : ((k₁.toNat : ℕ) : ℝ) = (k₁ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk
      rw [hc]
      exact hH.ratio
    · have hc : k₁.toNat = 0 := Int.toNat_eq_zero.2 hk.le
      rw [hc]
      norm_num
  have h_step_27655 : ((k₁.toNat : ℕ) : ℝ) * η ≤ 1 := by
    have h1 := Real.add_one_le_exp (((k₁.toNat : ℕ) : ℝ) * η)
    linarith
  have h_step_39700 : sc.T⁻¹ ≤ η := by
    calc sc.T⁻¹ = sc.T ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
      _ ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ ≤ η := h_step_31412.fld_2507
  have h_step_2236 : ((k₁.toNat : ℕ) : ℝ) ≤ sc.T := by
    have h1 : ((k₁.toNat : ℕ) : ℝ) * sc.T⁻¹ ≤ 1 :=
      (mul_le_mul_of_nonneg_left h_step_39700 (Nat.cast_nonneg _)).trans h_step_27655
    calc ((k₁.toNat : ℕ) : ℝ) = (((k₁.toNat : ℕ) : ℝ) * sc.T⁻¹) * sc.T := by field_simp
      _ ≤ 1 * sc.T := mul_le_mul_of_nonneg_right h1 aux_sym_4786.le
      _ = sc.T := one_mul _
  have h_step_26039 : sc.T ^ c' ≤ sc.T ^ (c' + 1) := pow_le_pow_right₀ aux_sym_9572 (Nat.le_succ c')
  have h_step_41119 : (h * sc.T) ^ c' ≤ (h * sc.T) ^ (c' + 1) := pow_le_pow_right₀ h_step_36435 (Nat.le_succ c')
  have hinv : (sc.T ^ (c' + 1))⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) h_step_26039
  subst h_step_41540
  refine ⟨⟨h, η, k₁.toNat, aux_sym_8602, h_step_25833, h_step_5704⟩, Q, h_step_14109, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨⟨h_step_31412.aux_sym_2272.trans hinv, h_step_31412.fld_2017⟩, h_step_2236, h_step_38017.trans (by linarith), ?_, ?_, ?_, h_step_31412.fld_1650, ?_,
      h_step_31412.aux_sym_3345⟩
    · exact (pow_le_pow_right₀ aux_sym_9572 (Nat.le_succ c')).trans h_step_31412.aux_sym_10381
    · exact h_step_41119.trans h_step_31412.aux_sym_4805
    · exact h_step_41119.trans h_step_31412.fld_1990
    · intro P hP
      obtain ⟨p1, p2⟩ := h_step_31412.thin P hP
      refine ⟨p1, p2.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · exact h_step_41119.trans h_step_31412.fld_2759
  ·
    have h_step_38262 : (sc.T ^ c' : ℝ) ≤ M := by
      have h1 : sc.T ^ c' ≤ (h * sc.T) ^ c' := pow_le_pow_left₀ aux_sym_4786.le (le_mul_of_one_le_left aux_sym_4786.le h_step_23650) c'
      have h2 : (h * sc.T) ^ c' ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' :=
        le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h_step_13406 h_step_29851)
      linarith
    refine ⟨by norm_num, by norm_num; linarith, by simp, ?_, hH.aux_sym_2600, fun α => (aux_le_lem_7767 (hH.ok α)).1,
      fun α => (aux_le_lem_7767 (hH.ok α)).2, fun α => aux_lem_771 (hH.ok α) hH.fld_864 _ rfl rfl rfl,
      fun α j μ aux_sym_8036 => finset_mem_lem_8 (hH.ok α) hH.fld_864 _ rfl rfl aux_sym_8036,
      of_nnreal_lem_477 e hH.aux_sym_10029 hH.aux_sym_4136 hH.aux_sym_3472, ?_, ?_, ?_, ?_, ?_, h_step_6656, h_step_39491, h_step_31412.aux_sym_2731.trans hr⟩
    · have h1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_step_49552
      push_cast
      linarith
    · intro α
      have h1 : (m : ℝ) * Real.log 5 + c' * Real.log sc.T ≤ Real.log (q α) := by
        have h2 := h_step_972 α
        have h3 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
        push_cast at h2
        linarith
      calc ((5 : ℕ) : ℝ) ^ m * sc.T ^ c' = Real.exp (m * Real.log 5 + c' * Real.log sc.T) := by
            rw [Real.exp_add, ← Real.log_pow, ← Real.log_pow, Real.exp_log (by positivity),
              Real.exp_log (by positivity)]
            norm_num
        _ ≤ Real.exp (Real.log (q α)) := Real.exp_le_exp.2 h1
        _ = q α := Real.exp_log (by linarith [aux_sym_1386 α])
    · intro α
      rw [aux_sym_9943]
      calc (q α : ℝ) * sc.T ^ c' ≤ q α * M := mul_le_mul_of_nonneg_left h_step_38262 (by positivity)
        _ ≤ q α * M * F α := le_mul_of_one_le_right (by positivity) (h_step_36696 α)
    · intro α
      have h1 : sc.Y ^ sc.n * (h * sc.T) ^ c' ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) h_step_13406
      dsimp only
      linarith [h_step_4686 α]
    · intro α
      linarith [h_step_7095 α]
    · intro π
      dsimp only
      rw [aux_sym_9943, aux_sym_9943, h_step_3750, h_step_11922]
      have h_step_18431 : (q (e.lo π) : ℝ) ≤ q (e.up π) := by
        have h1 := hH.aux_sym_10411 π
        have h2 : (1 : ℝ) ≤ Hn * J := one_le_mul_of_one_le_of_one_le h_step_38948 (by linarith [hH.aux_sym_1946])
        have h3 := mul_le_mul_of_nonneg_right h2 (by linarith [aux_sym_1386 (e.lo π)] : (0 : ℝ) ≤ q (e.lo π))
        linarith
      push_cast
      calc (Hn + (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ)) * (h * sc.T) ^ c' * 1 * (q (e.lo π) * M * 1)
          = ((Hn + (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ)) * (h * sc.T) ^ c') * (q (e.lo π) * M) := by ring
        _ ≤ E * (q (e.up π) * M) :=
          mul_le_mul aux_sym_4735 (mul_le_mul_of_nonneg_right h_step_18431 (by positivity)) (by positivity) (by positivity)
        _ = q (e.up π) * M * E := by ring
  · exact fun α => ⟨(le_max_left _ _).trans (h_step_18382 α), h_step_7095 α, fun z hz => by linarith [h_step_49834 α, hz α]⟩
  · exact fun α => (hSup _ (hH.ok α)).1 (Q α) ((le_max_left _ _).trans (h_step_18382 α)) (by linarith [h_step_7095 α])

end aux_sym_10207.aux_sym_5838.AuxNs5434

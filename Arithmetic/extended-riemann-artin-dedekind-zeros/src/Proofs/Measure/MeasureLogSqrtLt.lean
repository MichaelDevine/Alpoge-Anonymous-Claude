module

public import Proofs.Measure.MeasureLogSqrt14
public import Proofs.Measure.MeasurableMeasureIntegrable100
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.Metric.ZmodDistLogEq7

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs386

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

private theorem aux_lt_lem_323 {n a : ℕ} (h : a < 2 ^ (n + 1)) : a / 2 < 2 ^ n := by
  rw [pow_succ] at h
  generalize 2 ^ n = N at h ⊢
  omega

private theorem aux_lt_lem_527 {n a b : ℕ} (h : a < 2 ^ n) (hb : b ≤ 1) : 2 * a + b < 2 ^ (n + 1) := by
  rw [pow_succ]
  generalize 2 ^ n = N at h ⊢
  omega

private theorem aux_lt_lem_1111 {n : ℕ} (l : Fin (2 ^ (n + 1))) : l.val / 2 < 2 ^ n := aux_lt_lem_323 l.isLt

private theorem aux_lt_lem_537 {n : ℕ} (i : Fin (2 ^ n)) : 2 * i.val < 2 ^ (n + 1) := aux_lt_lem_527 (b := 0) i.isLt (by norm_num)

private theorem aux_lt_lem_884 {n : ℕ} (i : Fin (2 ^ n)) : 2 * i.val + 1 < 2 ^ (n + 1) := aux_lt_lem_527 i.isLt le_rfl

private def auxDef_3287 (σ : Type) (n : ℕ) : σ × Fin (2 ^ (n + 1)) ≃ (σ × Fin (2 ^ n)) ⊕ (σ × Fin (2 ^ n)) where
  toFun x := if x.2.val % 2 = 0 then Sum.inl (x.1, ⟨x.2.val / 2, aux_lt_lem_1111 x.2⟩)
    else Sum.inr (x.1, ⟨x.2.val / 2, aux_lt_lem_1111 x.2⟩)
  invFun := Sum.elim (fun y => (y.1, ⟨2 * y.2.val, aux_lt_lem_537 y.2⟩))
    (fun y => (y.1, ⟨2 * y.2.val + 1, aux_lt_lem_884 y.2⟩))
  left_inv := by
    rintro ⟨a, l⟩
    by_cases hl : l.val % 2 = 0
    · simp only [hl, ite_true, Sum.elim_inl]
      exact Prod.ext rfl (Fin.ext (by simp only; omega))
    · simp only [hl, ite_false, Sum.elim_inr]
      exact Prod.ext rfl (Fin.ext (by simp only; omega))
  right_inv := by
    rintro (⟨a, i⟩ | ⟨a, i⟩)
    · have h1 : (2 * i.val) % 2 = 0 := by omega
      simp only [Sum.elim_inl, h1, ite_true]
      exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (by simp only; omega)))
    · have h1 : ¬ (2 * i.val + 1) % 2 = 0 := by omega
      simp only [Sum.elim_inr, h1, ite_false]
      exact congrArg Sum.inr (Prod.ext rfl (Fin.ext (by simp only; omega)))

private def auxDef_275 (σ : Type) : σ × Fin (2 ^ 0) ≃ σ where
  toFun := Prod.fst
  invFun x := (x, ⟨0, by norm_num⟩)
  left_inv := by
    rintro ⟨a, l⟩
    exact Prod.ext rfl (Fin.ext (by have := l.isLt; simp only [pow_zero] at this ⊢; omega))
  right_inv := fun _ => rfl

private theorem eq_of_nnreal_lem_255 (a b : ℝ≥0) : 2 * min (min 1 (a - b)) (1 / 2) = min 1 (2 * a - 2 * b) := by
  rw [← NNReal.coe_inj]
  simp only [NNReal.coe_mul, NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_one, NNReal.coe_ofNat,
    NNReal.coe_div]
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem eq_of_nnreal_lem_248 (a b : ℝ≥0) : 2 * (min 1 (a - b) - 1 / 2) = min 1 (2 * a - (2 * b + 1)) := by
  rw [← NNReal.coe_inj]
  simp only [NNReal.coe_mul, NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_one, NNReal.coe_ofNat,
    NNReal.coe_div, NNReal.coe_add]
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem aux_eq_lem_11787 {σ : Type} (P : σ → aux_sym_2427) (n : ℕ) :
    (fun a => auxDef_5890 (nnrealDef_78 n P) (auxDef_3287 σ n a)) = nnrealDef_78 (n + 1) P := by
  funext x j k
  obtain ⟨x, l⟩ := x
  have hp : (2 : ℝ≥0) ^ (n + 1) * P x j k = 2 * ((2 : ℝ≥0) ^ n * P x j k) := by ring
  by_cases hl : l.val % 2 = 0
  · have e1 : l.val = 2 * (l.val / 2) := by omega
    have aux_sym_7560 : ((l.val : ℕ) : ℝ≥0) = 2 * ((l.val / 2 : ℕ) : ℝ≥0) := by
      calc ((l.val : ℕ) : ℝ≥0) = ((2 * (l.val / 2) : ℕ) : ℝ≥0) := congrArg _ e1
        _ = 2 * ((l.val / 2 : ℕ) : ℝ≥0) := by push_cast; ring
    simp only [auxDef_3287, Equiv.coe_fn_mk, hl, ite_true, auxDef_5890, Sum.elim_inl, nnrealDef_179, nnrealDef_87, nnrealDef_78]
    rw [hp, aux_sym_7560]
    exact eq_of_nnreal_lem_255 _ _
  · have e1 : l.val = 2 * (l.val / 2) + 1 := by omega
    have aux_sym_7560 : ((l.val : ℕ) : ℝ≥0) = 2 * ((l.val / 2 : ℕ) : ℝ≥0) + 1 := by
      calc ((l.val : ℕ) : ℝ≥0) = ((2 * (l.val / 2) + 1 : ℕ) : ℝ≥0) := congrArg _ e1
        _ = 2 * ((l.val / 2 : ℕ) : ℝ≥0) + 1 := by push_cast; ring
    simp only [auxDef_3287, Equiv.coe_fn_mk, hl, ite_false, auxDef_5890, Sum.elim_inr, nnrealDef_179, nnrealDef_34, nnrealDef_78]
    rw [hp, aux_sym_7560]
    exact eq_of_nnreal_lem_248 _ _

private theorem aux_eq_lem_5550 {σ : Type} {P : σ → aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (hP : ∀ α, (P α).AuxNs149 m k₀ k₁) :
    nnrealDef_78 0 P = fun a => P (auxDef_275 σ a) := by
  funext x j k
  obtain ⟨x, l⟩ := x
  have hl : (l : ℕ) = 0 := by have := l.isLt; simp only [pow_zero] at this; omega
  simp only [nnrealDef_78, pow_zero, one_mul, hl, Nat.cast_zero, tsub_zero, auxDef_275, Equiv.coe_fn_mk]
  exact min_eq_right ((hP x).2.1 j k)

private theorem aux_le_lem_3342 {X B : ℝ} {n h₀ : ℕ} (hn : n ≤ h₀) (hB : 0 ≤ B) (h : 2 ^ h₀ * X ≤ B) :
    2 ^ n * X ≤ B := by
  rcases le_total 0 X with hX | hX
  · exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hX) h
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hX) hB

theorem log_sqrt_le_lem_65 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → aux_sym_2427} {D R o ε S S₁ h_step_27043 : ℝ} (e j h₀ : ℕ),
    aux_sym_7357.auxDef_12108 sc → sc.e ≤ (sc.T ^ c)⁻¹ → AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AuxNs149 m k₀ k₁) → zc ≤ Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) → e * Real.log 2 ≤ z → 1 ≤ z →
    2 ^ (h₀ + 1) * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → AuxNs207.AuxStruct74 S S₁ h_step_27043 →
    2 ^ (h₀ + 1) * (Fintype.card σ : ℝ) * z ≤ S₁ →
    2 ^ h₀ * (10 ^ 5 * (Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + 1)) ≤ S₁ →
    10 ^ 12 * (S₁ ^ 6 * Real.log S) ≤ S → 2 ^ h₀ * R ≤ S₁ / 16 →
    2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 11 →
    e * Real.log 2 + (30 * h₀ + 60) * Real.log sc.T ≤ U →
    lo + (c + 30) * Real.log sc.T ≤ U - 30 * h₀ * Real.log sc.T → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + h_step_27043) ≤ S₁ / 8 → sc.T ^ 10 ≤ (2 : ℝ) ^ j → (2 : ℝ) ^ j ≤ 2 * sc.T ^ 10 →
    2 * j * h₀ ≤ e →
    ∀ s : AuxStruct23 w sc h η P (fun _ => 2 ^ e) D R o ε,
      ∃ s' : AuxStruct23 w sc h η (nnrealDef_78 h₀ P) (fun _ => 2 ^ (e - 2 * j * h₀)) (2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S))
          (2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + h_step_27043))
          (2 ^ h₀ * (o + 70 * h_step_27043)) (2 ^ h₀ * (ε + 4 * o₁ sc)),
        ∀ δ : ℝ, aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η P) s.y lo U δ →
          aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_78 h₀ P)) s'.y lo (U - 30 * h₀ * Real.log sc.T) (2 ^ h₀ * (δ + 4 * o₁ sc)) := by
  obtain ⟨c, hc⟩ := log_sqrt_le_lem_81
  refine ⟨c, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ h_step_13932 h_step_49230 P D R o ε S S₁ h_step_27043 e j h₀ hT hce hSup h_step_1921 aux_sym_1439 h_step_7548 aux_sym_10234 h_step_15173 h_step_10213
    hS1 hsq hS h_step_37362 hD aux_sym_8118 hlo h_step_15469 h_step_34771 hUT h_step_56185 hj1 hj2 h_step_43179 s
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_4786 : (0 : ℝ) ≤ sc.T := by linarith
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_5993 : (10 : ℝ) ^ 9 ≤ S₁ := h_step_10213.fld_2679
  have h_step_25102 : (1 : ℝ) ≤ S₁ := le_trans (by norm_num) h_step_5993
  have h_step_29384 : (0 : ℝ) < S₁ := by linarith
  have hL : 0 ≤ Real.log S₁ := Real.log_nonneg h_step_25102
  have h_step_12788 : (100 : ℝ) ≤ S := h_step_10213.fld_1307
  have h_step_49122 : (0 : ℝ) < S := by linarith
  have h_step_39578 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hδr : 0 ≤ h_step_27043 := le_trans (by positivity) h_step_10213.fld_1423
  have ho₁ : 0 ≤ o₁ sc := by
    unfold o₁ aux_sym_7357.aux_decl_302
    exact Real.rpow_nonneg aux_sym_4786 _
  have hK : 0 ≤ 50 * S₁ ^ 6 * Real.log S := by positivity
  have h_step_18726 : (0 : ℝ) ≤ z := by linarith
  have hcz : (0 : ℝ) ≤ (Fintype.card σ : ℝ) * z := mul_nonneg (Nat.cast_nonneg _) h_step_18726
  have hA : ∀ n n' : ℕ, n ≤ n' → 5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ ≤
      5000 * Real.sqrt (2 ^ n' * Fintype.card σ * z) * Real.log S₁ := by
    intro n n' hnn
    have h1 : (2 : ℝ) ^ n * Fintype.card σ * z ≤ 2 ^ n' * Fintype.card σ * z := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hnn) hcz
    have h2 := Real.sqrt_le_sqrt h1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) hL
  have h_step_37854 : ∀ n : ℕ, 0 ≤ 5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ := fun n => by
    positivity
  have key : ∀ n : ℕ, n ≤ h₀ → ∀ k : ℕ, k = e - 2 * j * n →
      ∃ s' : AuxStruct23 w sc h η (nnrealDef_78 n P) (fun _ => 2 ^ k)
          (2 ^ n * D + (2 ^ n - 1) * (50 * S₁ ^ 6 * Real.log S))
          (2 ^ n * R + (2 ^ n - 1) * (5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ + h_step_27043))
          (2 ^ n * o + (2 ^ n - 1) * (70 * h_step_27043)) (2 ^ n * ε + (2 ^ n - 1) * (4 * o₁ sc)),
        ∀ δ : ℝ, aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η P) s.y lo U δ →
          aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_78 n P)) s'.y lo (U - 30 * n * Real.log sc.T)
            (2 ^ n * δ + (2 ^ n - 1) * (4 * o₁ sc)) := by
    intro n
    induction n with
    | zero =>
      intro _ k hk
      obtain rfl : k = e := by simpa using hk
      rw [aux_eq_lem_5550 h_step_1921]
      obtain ⟨s₁, hs₁⟩ := aux_sym_10207.AuxNs200.AuxNs5531.aux_exists_lem_107 (auxDef_275 σ) s
      obtain ⟨s₂, hs₂⟩ := AuxStruct23.mono (D' := 2 ^ 0 * D + (2 ^ 0 - 1) * (50 * S₁ ^ 6 * Real.log S))
        (R' := 2 ^ 0 * R + (2 ^ 0 - 1) * (5000 * Real.sqrt (2 ^ 0 * Fintype.card σ * z) * Real.log S₁ + h_step_27043))
        (o' := 2 ^ 0 * o + (2 ^ 0 - 1) * (70 * h_step_27043)) (ε' := 2 ^ 0 * ε + (2 ^ 0 - 1) * (4 * o₁ sc))
        (by simp) (by simp) (by simp) (by simp) s₁
      refine ⟨s₂, fun δ hδ => ?_⟩
      rw [hs₂]
      exact of_nnreal_lem_6 (by simp) (by simp) (hs₁ lo U δ hδ)
    | succ n ih =>
      intro hn k hk
      have hn' : n ≤ h₀ := Nat.le_of_succ_le hn
      obtain ⟨aux_sym_7584, hsn⟩ := ih hn' (e - 2 * j * n) rfl
      obtain rfl : k = e - 2 * j * n - 2 * j := by rw [hk, Nat.sub_sub, mul_add, mul_one]
      have hmul : 2 * j * n + 2 * j ≤ e := by
        have := (Nat.mul_le_mul_left (2 * j) hn).trans h_step_43179
        rwa [mul_add, mul_one] at this
      have hpn : (2 : ℝ) ^ n ≤ 2 ^ h₀ := pow_le_pow_right₀ (by norm_num) hn'
      have h_step_43923 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have h_step_28094 : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
      have h_step_12652 : ((n + 1 : ℕ) : ℝ) ≤ h₀ := by exact_mod_cast hn
      have hcard : ((Fintype.card (σ × Fin (2 ^ n)) : ℕ) : ℝ) = 2 ^ n * Fintype.card σ := by
        rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
      have h_step_56121 : 0 ≤ 30 * (n : ℝ) * Real.log sc.T := by positivity
      have h_step_51487 : AuxNs2680 w sc h η m k₀ k₁ lo (U - 30 * n * Real.log sc.T + 30 * Real.log sc.T) zc :=
        AuxNs2680.mono (by linarith) hSup
      have h_step_46617 : zc ≤ Real.log ((2 ^ (e - 2 * j * n - 2 * j) : ℕ) : ℝ) := by
        refine aux_sym_1439.trans (Real.log_le_log (by positivity) ?_)
        have hle : e - 2 * j * h₀ ≤ e - 2 * j * n - 2 * j := by
          rw [Nat.sub_sub]
          exact Nat.sub_le_sub_left (by have := Nat.mul_le_mul_left (2 * j) hn; rwa [mul_add, mul_one] at this) e
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hle
      have h_step_37239 : ((e - 2 * j * n : ℕ) : ℝ) * Real.log 2 ≤ z :=
        le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le e _)
          (Real.log_nonneg (by norm_num))) h_step_7548
      have h_step_54989 : (2 : ℝ) ^ n * ((Fintype.card σ : ℝ) * z) ≤ 2 ^ h₀ * ((Fintype.card σ : ℝ) * z) :=
        mul_le_mul_of_nonneg_right hpn hcz
      have h_step_50350 : 2 * ((Fintype.card (σ × Fin (2 ^ n)) : ℕ) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) := by
        rw [hcard]
        rw [pow_succ] at h_step_15173
        linarith
      have h_step_55910 : 2 * ((Fintype.card (σ × Fin (2 ^ n)) : ℕ) : ℝ) * z ≤ S₁ := by
        rw [hcard]
        rw [pow_succ] at hS1
        linarith
      have h_step_50322 : 10 ^ 5 * Real.sqrt (((Fintype.card (σ × Fin (2 ^ n)) : ℕ) : ℝ) * z) * Real.log S₁ ≤ S₁ := by
        rw [hcard]
        have h1 := hA n h₀ hn'
        have h2 : 0 ≤ 10 ^ 5 * (Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + 1) := by positivity
        have h3 := mul_le_mul_of_nonneg_right h_step_28094 h2
        linarith
      have h_step_11261 : 2 ^ n * R + (2 ^ n - 1) * (5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ + h_step_27043)
          ≤ S₁ / 8 := by
        have h1 := hA n h₀ hn'
        have h2 := h_step_37854 n
        have h3 : 2 ^ n * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + h_step_27043) ≤ S₁ / 8 :=
          aux_le_lem_3342 hn' (by positivity) h_step_56185
        have h4 : (2 ^ n - 1) * (5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ + h_step_27043) ≤
            2 ^ n * (5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + h_step_27043) := by
          have := mul_le_mul_of_nonneg_left (add_le_add_right h1 h_step_27043) (by positivity : (0 : ℝ) ≤ 2 ^ n)
          linarith
        linarith
      have h_step_30864 : 2 ^ n * D + (2 ^ n - 1) * (50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 11 := by
        have h3 : 2 ^ n * (D + 50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 11 := aux_le_lem_3342 hn' (by positivity) hD
        linarith
      have h_step_25752 : ((e - 2 * j * n : ℕ) : ℝ) * Real.log 2 + 60 * Real.log sc.T ≤
          U - 30 * n * Real.log sc.T := by
        have h1 : ((e - 2 * j * n : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e _
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
        have h3 : (n : ℝ) ≤ h₀ := by exact_mod_cast hn'
        have h4 := mul_le_mul_of_nonneg_right h3 h_step_8625
        linarith
      have h_step_32564 : lo + (c + 30) * Real.log sc.T ≤ U - 30 * n * Real.log sc.T - 30 * Real.log sc.T := by
        have h4 := mul_le_mul_of_nonneg_right h_step_12652 h_step_8625
        push_cast at h4
        linarith
      have h_step_15285 : U - 30 * n * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
      have h_step_12267 : 2 * j ≤ e - 2 * j * n := Nat.le_sub_of_add_le (by rw [add_comm]; exact hmul)
      have h_step_11397 : 1 ≤ Fintype.card (σ × Fin (2 ^ n)) := by
        rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_pos h_step_34771 (Nat.two_pow_pos _)
      obtain ⟨s₁, -, hs₁⟩ := hc (U := U - 30 * n * Real.log sc.T) (e - 2 * j * n) j hT hce h_step_51487
        (aux_lem_18409 n h_step_1921) h_step_46617 h_step_37239 aux_sym_10234 h_step_50350 h_step_10213 h_step_55910 h_step_50322 hS h_step_11261 h_step_30864 h_step_25752 h_step_32564 h_step_15469 h_step_11397 h_step_15285 hj1 hj2 h_step_12267 aux_sym_7584
      obtain ⟨s₂, hs₂⟩ := aux_sym_10207.AuxNs200.AuxNs5531.aux_exists_lem_107 (auxDef_3287 σ n) s₁
      rw [← aux_eq_lem_11787 P n]
      have h_step_31068 : 2 * (2 ^ n * R + (2 ^ n - 1) * (5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ + h_step_27043))
          + 5000 * Real.sqrt (((Fintype.card (σ × Fin (2 ^ n)) : ℕ) : ℝ) * z) * Real.log S₁ + h_step_27043 ≤
          2 ^ (n + 1) * R + (2 ^ (n + 1) - 1) *
            (5000 * Real.sqrt (2 ^ (n + 1) * Fintype.card σ * z) * Real.log S₁ + h_step_27043) := by
        rw [hcard]
        have h1 := hA n (n + 1) (Nat.le_succ n)
        have h2 : (0 : ℝ) ≤ 2 ^ (n + 1) - 1 := by rw [pow_succ]; linarith
        have h3 := mul_le_mul_of_nonneg_left (add_le_add_right h1 h_step_27043) h2
        rw [pow_succ] at h3 ⊢
        linarith
      obtain ⟨s₃, hs₃⟩ := AuxStruct23.mono (D' := 2 ^ (n + 1) * D + (2 ^ (n + 1) - 1) * (50 * S₁ ^ 6 * Real.log S))
        (o' := 2 ^ (n + 1) * o + (2 ^ (n + 1) - 1) * (70 * h_step_27043))
        (ε' := 2 ^ (n + 1) * ε + (2 ^ (n + 1) - 1) * (4 * o₁ sc))
        (le_of_eq (by rw [pow_succ]; ring)) h_step_31068 (le_of_eq (by rw [pow_succ]; ring))
        (le_of_eq (by rw [pow_succ]; ring)) s₂
      refine ⟨s₃, fun δ hδ => ?_⟩
      rw [hs₃]
      exact of_nnreal_lem_6 (le_of_eq (by push_cast; ring)) (le_of_eq (by rw [pow_succ]; ring))
        (hs₂ lo _ _ (hs₁ _ (hsn δ hδ)))
  obtain ⟨sf, aux_sym_9274⟩ := key h₀ le_rfl (e - 2 * j * h₀) rfl
  have h_step_28094 : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
  obtain ⟨sg, hsg⟩ := AuxStruct23.mono
    (D' := 2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S))
    (R' := 2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + h_step_27043))
    (o' := 2 ^ h₀ * (o + 70 * h_step_27043)) (ε' := 2 ^ h₀ * (ε + 4 * o₁ sc))
    (by linarith) (by linarith [h_step_37854 h₀]) (by linarith) (by linarith) sf
  refine ⟨sg, fun δ hδ => ?_⟩
  rw [hsg]
  exact of_nnreal_lem_6 le_rfl (by linarith) (aux_sym_9274 δ hδ)

end aux_sym_10207.AuxNs200.AuxNs386

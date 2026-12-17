module
public import Proofs.Measure.MeasureLogSqrtDefs
public import Proofs.General.ExpLogSqrt9
public import Proofs.General.LogNnrealLe3
public import Proofs.Measure.MeasureLogSqrt10
public import Proofs.Measure.MeasureLogNnreal13
public import Proofs.Measure.MeasureZmodDistEq
public import Proofs.Measure.MeasureZmodDist61
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.General.LogSqrtEq
public import Proofs.General.SqrtLe8
public import Proofs.General.LogLe68
public import Proofs.General.LogSqrtLe14
public import Proofs.General.SqrtLe5
public import Proofs.General.LogSqrtLe8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

def aux_decl_464 (aux_sym_3979 : ℕ) (aux_sym_3590 C₁ C₂ C₃ C₄ : ℝ) : ℕ :=
  4 * (⌈|aux_sym_3590| + |C₁| + |C₂| + |C₃| + |C₄|⌉₊ + 1) ^ 2 + aux_sym_3979 + 100

set_option maxHeartbeats 800000 in
theorem exp_log_le_lem_101 (hH : expNnrealDef_4) : ∃ (h_step_15061 C₀ : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ,
    ∀ {B x h_step_41925 Θ : ℝ} {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
      [Nonempty Φ] {h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427} {k₀ : ℤ} {eq eq₁ e' e₂ : ℕ} {D R o ν h_step_441 U δ δ₁ : ℝ},
    1 ≤ x → AuxNs3481 ce c C₀ B x h_step_41925 Θ sc h η (Fintype.card (aux_sym_4585 Φ β r)) → aux_sym_25 h η β r k₀ →
    (aux_sym_637 β r : ℝ) ≤ h_step_41925 → 1 / β ≤ h_step_41925 → Real.exp (-(k₀ * η)) ≤ h_step_41925 →
    ∀ s : AuxNs259.AuxNs5245 w sc h η β r Φ (2 ^ eq) (2 ^ eq₁) h_step_51540 k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → r ≤ sc.n → (eq : ℝ) * Real.log 2 ≤ h_step_41925 →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 →
    0 ≤ ν → ν ^ 2 ≤ Fintype.card (Φ × Fin (r + 1)) * h_step_441 → h_step_441 ≤ Θ →
    e' + 3 * aux_sym_637 β r + 2 * sc.n ≤ eq → e₂ + 2 * aux_sym_637 β r + 2 * sc.n ≤ eq₁ → e₂ + 2 * sc.n ≤ e' →
    r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e₂ * Real.log 2 →
    ∃ u : aux_decl_773 w sc h η β r Φ h_step_51540 k₀ e' e₂
        ((∑ l, (nnrealDef_89 β r l : ℝ)) * D + C * h * Fintype.card (aux_sym_4585 Φ β r) * aux_sym_3513 β r * (h_step_441 + 1))
        (Θ ^ 6) (Θ * o + sc.T ^ (-(9 / 10 : ℝ))) (sc.T ^ (1 / 1000 : ℝ)) 2 (sc.T)⁻¹
        (3 * sc.n * Real.log sc.Y) (U - 3 * Θ) (δ + Real.sqrt η) (8 * δ₁ + Real.sqrt η),
      3 * sc.n * Real.log sc.Y ≤ e' * Real.log 2 → ∀ ζ : ∀ α : Φ × Fin (r + 1), ZmodDistLogStruct2 w sc (2 ^ eq) ((h_step_51540 α).aux_sym_3831 h η),
        (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        aux_sym_7087 s.y (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
        ∀ J' : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc (2 ^ e') ((auxDef_6766 (β := β) h η h_step_51540 x).aux_sym_3831 h η),
          aux_sym_7087 u.u (AuxStruct302.aux_decl_151 fun x => (J' x).toAuxStruct96.toAuxStruct302)
            ((C * ε + Real.sqrt η) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))) := by
  classical
  obtain ⟨aux_sym_3979, aux_sym_3590, C₁, C₂, C₃, C₄, hM⟩ := aux_lem_22584
  obtain ⟨h_step_30800, h_step_44695, hS⟩ := exp_log_le_lem_86 hH
  obtain ⟨h_step_28540, hF⟩ := aux_le_lem_7664 (max (max aux_sym_3979 h_step_44695) 100)
  refine ⟨max h_step_28540 h_step_30800, max (max aux_sym_3979 h_step_44695) 100, 9 * |C₁| + |C₃| + 2,
    by have := abs_nonneg C₁; have := abs_nonneg C₃; linarith, fun ce hce => ?_⟩
  obtain ⟨cF, hcF⟩ := hF ce (le_trans (le_max_left _ _) hce)
  obtain ⟨cS, h_step_13127⟩ := hS ce (le_trans (le_max_right _ _) hce)
  refine ⟨max (max cF cS) (aux_decl_464 aux_sym_3979 aux_sym_3590 C₁ C₂ C₃ C₄), ?_⟩
  intro B x h_step_41925 Θ w sc h η β r Φ _ _ _ h_step_51540 k₀ eq eq₁ e' e₂ D R o ν h_step_441 U δ δ₁ hx hSt hN h_step_4301 hβ hX s aux_sym_8118 aux_sym_3777 h_step_12408 h_step_11209
    hD0 h_step_22431 h_step_6475 h_step_52891 hrn heq aux_sym_6035 hδ1 h_step_10635 h_step_21177 h_step_12390 h_step_31467 h_step_33375 he1 aux_sym_5187 h_step_9279 h_step_51153
  have h_step_56051 := hSt.mono hx (le_trans (le_max_left cF cS) (le_max_left _ _)) le_rfl le_rfl
  obtain ⟨h_step_50137, -, -, h_step_19834, h_step_40926, h_step_31412, h_step_10213, h_step_1806, aux_sym_7601, -⟩ := hcF hx h_step_56051
  have h_step_55148 := hSt.mono hx (le_trans (le_max_right cF cS) (le_max_left _ _))
    (le_trans (le_max_right aux_sym_3979 h_step_44695) (le_max_left _ 100)) le_rfl
  obtain ⟨hsup, -⟩ := h_step_13127 hx h_step_55148 hN.fld_2185 hX hrn (le_refl (sc.T ^ (1 / 1000 : ℝ)))
  set c := max (max cF cS) (aux_decl_464 aux_sym_3979 aux_sym_3590 C₁ C₂ C₃ C₄) with h_step_47321
  have h_step_49417 : 100 ≤ c := le_trans (by unfold aux_decl_464; omega) (le_max_right _ _)
  set aux_sym_2706 : ℝ := ((⌈|aux_sym_3590| + |C₁| + |C₂| + |C₃| + |C₄|⌉₊ + 1 : ℕ) : ℝ) with h_step_48209
  have h_step_21977 : |aux_sym_3590| + |C₁| + |C₂| + |C₃| + |C₄| ≤ aux_sym_2706 := by
    rw [h_step_48209]; push_cast; linarith [Nat.le_ceil (|aux_sym_3590| + |C₁| + |C₂| + |C₃| + |C₄|)]
  have h_step_26131 : 1 ≤ aux_sym_2706 := by rw [h_step_48209]; exact_mod_cast Nat.le_add_left 1 _
  have h_step_55273 : 4 * aux_sym_2706 ^ 2 + 100 ≤ (c : ℝ) := by
    have h2 : ((aux_decl_464 aux_sym_3979 aux_sym_3590 C₁ C₂ C₃ C₄ : ℕ) : ℝ) ≤ c := by exact_mod_cast le_max_right _ _
    rw [h_step_48209]; unfold aux_decl_464 at h2; push_cast at h2 ⊢; linarith [Nat.cast_nonneg (α := ℝ) aux_sym_3979]
  have h_step_35176 : |aux_sym_3590| ≤ aux_sym_2706 := by linarith [abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₃, abs_nonneg C₄]
  have hC₁ : |C₁| ≤ aux_sym_2706 := by linarith [abs_nonneg aux_sym_3590, abs_nonneg C₂, abs_nonneg C₃, abs_nonneg C₄]
  have hC₂ : |C₂| ≤ aux_sym_2706 := by linarith [abs_nonneg aux_sym_3590, abs_nonneg C₁, abs_nonneg C₃, abs_nonneg C₄]
  have h_step_28926 : |C₃| ≤ aux_sym_2706 := by linarith [abs_nonneg aux_sym_3590, abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₄]
  have h_step_30400 : |C₄| ≤ aux_sym_2706 := by linarith [abs_nonneg aux_sym_3590, abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₃]
  have h_step_49552 : (100 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) h_step_50137.1
  have h_step_41466 : 0 < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_16366 : 0 < h_step_41925 := by linarith [hSt.fld_1884]
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith [hSt.fld_1884, hSt.fld_583]
  have h_step_49402 : η * h_step_41925 ^ 100 ≤ 1 := by
    have h1 := hSt.fld_1681
    rw [Real.rpow_neg h_step_16366.le, Real.rpow_natCast] at h1
    have hp : 0 < h_step_41925 ^ (max (max aux_sym_3979 h_step_44695) 100) := by positivity
    have h3 : η * h_step_41925 ^ (max (max aux_sym_3979 h_step_44695) 100) ≤ 1 := by
      calc η * h_step_41925 ^ (max (max aux_sym_3979 h_step_44695) 100) ≤ (h_step_41925 ^ (max (max aux_sym_3979 h_step_44695) 100))⁻¹ * h_step_41925 ^ (max (max aux_sym_3979 h_step_44695) 100) :=
            mul_le_mul_of_nonneg_right h1 hp.le
        _ = 1 := inv_mul_cancel₀ hp.ne'
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [hSt.fld_1884]) (le_max_right _ _))
      hSt.fld_2681.le) h3
  have b : AuxNs5500.Base sc.T h sc.Y h_step_41925 Θ η (sc.T ^ (1 / 100000 : ℝ)) c aux_sym_2706 sc.n :=
    { aux_sym_5686 := h_step_49552, fld_894 := rfl
      fld_2143 := le_trans (pow_le_pow_right₀ aux_sym_9572 h_step_49417) hSt.aux_sym_4392.fld_2143
      fld_19 := h_step_19834.trans h_step_40926, fld_1884 := hSt.fld_1884, fld_583 := hSt.fld_583
      fld_443 := le_trans (pow_le_pow_right₀ h_step_36657 (le_max_right _ _)) (by convert aux_sym_7601 using 2; norm_num)
      cn := hSt.log_fld_44, aux_sym_4386 := hSt.aux_sym_4386, fld_1772 := h_step_55273, fld_568 := h_step_26131, fld_2754 := hSt.step.fld_2754, fld_2681 := hSt.fld_2681
      fld_1293 := h_step_49402, fld_1083 := h_step_31412.fld_2507 }
  have h_step_25428 : ((10 : ℕ) : ℝ) ≤ c := by
    have : (100 : ℝ) ≤ c := by exact_mod_cast h_step_49417
    push_cast; linarith
  have h_step_33191 : ((20 : ℕ) : ℝ) ≤ c := by
    have : (100 : ℝ) ≤ c := by exact_mod_cast h_step_49417
    push_cast; linarith
  have h_step_29751 : (aux_sym_3979 : ℝ) ≤ c := by exact_mod_cast (le_trans (by unfold aux_decl_464; omega) (le_max_right _ _) : aux_sym_3979 ≤ c)
  have h_step_42534 : (r : ℝ) ≤ sc.n := by exact_mod_cast hrn
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.fld_2639
  have h_step_8222 : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
  have hρ : ((aux_sym_3513 β r : ℕ) : ℝ) = (aux_sym_637 β r : ℝ) + 2 * r := by unfold aux_sym_3513; push_cast; ring
  have h_step_52482 : (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hM' : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((aux_sym_637 β r : ℝ) + 1) := by
    simp only [aux_sym_4585, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_step_43501 : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ Θ := by exact_mod_cast hSt.step.names
  have hMM' : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ (Fintype.card (aux_sym_4585 Φ β r) : ℝ) := by
    rw [hM']; exact le_mul_of_one_le_right (by linarith) (by linarith)
  have h_step_45788 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ Θ := hMM'.trans h_step_43501
  have h_step_7931 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h_step_18726 : (0 : ℝ) ≤ (eq : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_step_6791 : o ≤ 1 := h_step_52891.trans (Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num))
  obtain ⟨h_step_37558, hS₁, h_step_36804, h_step_33815⟩ := b.aux_decl_373 h_step_12408 h_step_11209 h_step_6475 h_step_6791 h_step_8222 h_step_4301 hr1 h_step_42534 h_step_52482 h_step_45788 h_step_18726 heq h_step_35176 hρ

  set A := aux_sym_9400 h * aux_sym_3513 β r * (aux_sym_3590 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * (eq * Real.log 2) + 1) *
      Real.log sc.T) * (aux_sym_637 β r + 1) + aux_sym_3590 * Real.sqrt (aux_sym_637 β r + 1) * (o + 1)) + 2 with h_step_53407
  have h_step_590 : A ≤ 7 / 5 * h * ((aux_sym_3513 β r : ℕ) : ℝ) * (12 * aux_sym_2706 * Θ ^ 4) + 2 := by
    have h0 : 0 ≤ aux_sym_9400 h * ((aux_sym_3513 β r : ℕ) : ℝ) :=
      mul_nonneg (by unfold aux_sym_9400; linarith [b.aux_le_lem_4314]) (Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_left h_step_37558 h0
    rw [h_step_53407]; unfold aux_sym_9400 at this ⊢; linarith
  obtain ⟨h_step_22048, h_step_52922⟩ := b.aux_le_lem_28 h_step_36804 h_step_33815 h_step_590
  have h_step_21353 := b.aux_le_lem_7183 h_step_36804 h_step_33815 h_step_8222 h_step_4301 hD0 h_step_22431
  have h_step_37707 : ∀ k : ℕ, ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := fun k => by push_cast; rfl
  have h_step_38625 : ∀ k : ℕ, Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := fun k => by rw [h_step_37707, Real.log_pow]
  have h_step_12980 : (aux_sym_637 β r : ℝ) + 1 ≤ (2 : ℝ) ^ aux_sym_637 β r := by
    have : aux_sym_637 β r + 1 ≤ 2 ^ aux_sym_637 β r := (aux_sym_637 β r).lt_two_pow_self
    exact_mod_cast this
  have h4 : (4 : ℝ) ^ aux_sym_637 β r = 2 ^ (2 * aux_sym_637 β r) := by rw [pow_mul]; norm_num
  have hq : (4 : ℝ) ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 * ((2 ^ e' : ℕ) : ℝ) ≤ ((2 ^ eq : ℕ) : ℝ) := by
    rw [h_step_37707, h_step_37707, h4]
    have h_step_42554 := b.aux_le_lem_3940 h_step_25428
    calc (2 : ℝ) ^ (2 * aux_sym_637 β r) * ((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 * 2 ^ e'
        ≤ 2 ^ (2 * aux_sym_637 β r) * 2 ^ aux_sym_637 β r * 2 ^ (2 * sc.n) * 2 ^ e' := by gcongr
      _ = 2 ^ (2 * aux_sym_637 β r + aux_sym_637 β r + 2 * sc.n + e') := by rw [pow_add, pow_add, pow_add]
      _ ≤ 2 ^ eq := pow_le_pow_right₀ (by norm_num) (by omega)
  have h_step_5398 : sc.T ^ aux_sym_3590 ≤ ((2 ^ e' : ℕ) : ℝ) := by rw [h_step_37707]; exact b.aux_le_lem_7869 h_step_35176 (by omega)
  have hz : Real.log ((2 ^ eq : ℕ) : ℝ) ≤ eq * Real.log 2 := (h_step_38625 eq).le
  have hn2 : 2 ≤ sc.n := hSt.step.fld_2754
  have h_step_41339 : (4 : ℝ) ≤ eq := by exact_mod_cast (by omega : 4 ≤ eq)
  have aux_sym_10234 : (1 : ℝ) ≤ eq * Real.log 2 := by
    have := mul_le_mul h_step_41339 h_step_7931 (by norm_num) (by positivity)
    linarith
  have h_step_21401 : (r : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ Real.log ((2 ^ e₂ : ℕ) : ℝ) := by
    rw [h_step_38625]; exact h_step_51153
  have hq₂ : (4 : ℝ) ^ aux_sym_637 β r * sc.T ^ aux_sym_3979 * ((2 ^ e₂ : ℕ) : ℝ) ≤ ((2 ^ eq₁ : ℕ) : ℝ) := by
    rw [h_step_37707, h_step_37707, h4]
    have hc := b.aux_le_lem_3940 h_step_29751
    calc (2 : ℝ) ^ (2 * aux_sym_637 β r) * sc.T ^ aux_sym_3979 * 2 ^ e₂ ≤ 2 ^ (2 * aux_sym_637 β r) * 2 ^ (2 * sc.n) * 2 ^ e₂ := by
          gcongr
      _ = 2 ^ (2 * aux_sym_637 β r + 2 * sc.n + e₂) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ eq₁ := pow_le_pow_right₀ (by norm_num) (by omega)
  have h_step_15235 : ((2 ^ e₂ : ℕ) : ℝ) * sc.T ^ 20 ≤ ((2 ^ e' : ℕ) : ℝ) := by
    rw [h_step_37707, h_step_37707]
    have h_step_41701 := b.aux_le_lem_3940 h_step_33191
    calc (2 : ℝ) ^ e₂ * sc.T ^ 20 ≤ 2 ^ e₂ * 2 ^ (2 * sc.n) := by gcongr
      _ = 2 ^ (e₂ + 2 * sc.n) := by rw [pow_add]
      _ ≤ 2 ^ e' := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨hP1, hP2⟩ := b.aux_le_lem_6320 (Nat.cast_nonneg (Fintype.card (aux_sym_4585 Φ β r))) h_step_43501 h_step_18726 heq
  have h_step_36126 : Real.log (∏ _x : aux_sym_4585 Φ β r, (((2 ^ eq : ℕ) : ℕ) : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, h_step_38625]; exact hP1
  have h_step_6243 : Real.log (∏ _x : aux_sym_4585 Φ β r, (((2 ^ eq : ℕ) : ℕ) : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, h_step_38625]; exact hP2
  obtain ⟨hN1, hN2, aux_sym_4271, aux_sym_9796, aux_sym_5204, h_step_32709, aux_sym_8366⟩ := b.aux_sym_7415 aux_sym_8118 aux_sym_3777 heq h_step_43501
  have h_step_5876 : AuxNs1240 aux_sym_3979 h_step_41925 w sc h η β r Φ k₀ (eq * Real.log 2) (3 * sc.n * Real.log sc.Y) U
      (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ)) (r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n)
      δ δ₁ o (sc.T ^ (-(1 / 2 : ℝ))) (sc.T ^ (1 / 100 : ℝ)) :=
    { env := aux_sym_6649.mono (le_trans (le_max_left _ _) (le_max_left _ _)) h_step_31412
      fld_2346 := h_step_4301, aux_sym_7790 := heq, aux_sym_4968 := hX, fld_472 := hβ, r_le := hrn, aux_sym_8401 := hsup
      fld_746 := le_rfl, fld_1666 := hN1, log_fld_14 := hN2, fld_2164 := le_rfl, aux_sym_9825 := aux_sym_4271, aux_sym_1510 := aux_sym_9796
      log_fld_60 := aux_sym_5204, card_le := h_step_32709, fld_2373 := aux_sym_8366, fld_2500 := aux_sym_6035, fld_2953 := h_step_10635
      fld_2075 := h_step_6475, aux_sym_3324 := Real.rpow_nonneg h_step_41466.le _, fld_2153 := Real.rpow_nonneg h_step_41466.le _ }
  have H := fun ε : ℝ => hM (q' := 2 ^ e') (Θ := h_step_41925) (q₂ := 2 ^ e₂) (ε := ε) (aux_sym_1409 := h * sc.T ^ 2) (S₁ := sc.T)
    (h_step_27043 := sc.T⁻¹) (z := eq * Real.log 2) (R₀ := ⌈A⌉₊)
    hN h_step_50137 s hq h_step_5398 h_step_10213 hz aux_sym_10234 (Nat.le_ceil _) h_step_52922 hS₁ h_step_21353 h_step_12408 aux_sym_9572 h_step_5876 (by linarith)
    h_step_21401 hq₂ h_step_15235 h_step_36126 h_step_6243
  obtain ⟨aux_sym_8683, aux_sym_3024, h_step_40959, -, aux_sym_10764⟩ := H 0
  have h_step_51159 : aux_sym_7357.aux_decl_302 sc 7 ≤ aux_sym_7357.aux_decl_302 sc 9 := by
    unfold aux_sym_7357.aux_decl_302; exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_1025 : aux_sym_7357.aux_decl_302 sc 8 ≤ aux_sym_7357.aux_decl_302 sc 9 := by
    unfold aux_sym_7357.aux_decl_302; exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_32593 : 0 ≤ aux_sym_7357.aux_decl_302 sc 7 := by unfold aux_sym_7357.aux_decl_302; exact Real.rpow_nonneg h_step_41466.le _
  have h_step_53977 : 0 ≤ aux_sym_7357.aux_decl_302 sc 8 := by unfold aux_sym_7357.aux_decl_302; exact Real.rpow_nonneg h_step_41466.le _
  have h_step_37501 : 0 ≤ aux_sym_7357.aux_decl_302 sc 9 := by unfold aux_sym_7357.aux_decl_302; exact Real.rpow_nonneg h_step_41466.le _
  have h_step_256 : Θ ^ 100 * aux_sym_7357.aux_decl_302 sc 9 ≤ η :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_step_36657 (le_max_right _ _)) h_step_37501) h_step_1806
  have h_step_11760 : ((⌈A⌉₊ : ℕ) : ℝ) = 0 ∨ 1 ≤ ((⌈A⌉₊ : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos ⌈A⌉₊ with h0 | h0
    · left; rw [h0]; simp
    · right; exact_mod_cast h0
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h_step_13691 := b.aux_decl_136 (a := aux_sym_9400 h) (C₃ := C₃) rfl h_step_36804 h_step_33815 hM' h_step_52482 h_step_12390 h_step_31467 h_step_6475 h_step_6791 h_step_8222 h_step_4301 h_step_11760 h_step_22048 h_step_52922 hC₁
  have hrange := b.aux_lem_15491 (a := aux_sym_9400 h) rfl h_step_36804 h_step_33815 h_step_22048 h_step_8222 h_step_4301 h_step_6475 h_step_6791 hC₁
  have h_step_38480 := b.sqrt_le_lem_76 (a := aux_sym_9400 h) rfl h_step_36804 h_step_8222 h_step_4301 h_step_6475 hC₁
  have h_step_22676 := b.log_le_lem_393 hC₂ h_step_4301
  have h_step_13290 := b.sqrt_le_lem_99 hC₂ h_step_256 h_step_51159 h_step_32593 hr0 h_step_42534 h_step_8222 h_step_4301 h_step_6475 h_step_52891
  have h_step_16612 := b.sqrt_le_lem_74 h_step_30400 h_step_256 h_step_1025 h_step_53977 hr0 h_step_42534 h_step_8222 h_step_4301 h_step_6475 h_step_52891
  refine ⟨{ u := auxDef_9483 h (2 ^ e') ⌈A⌉₊ (aux_decl_291 (β := β) s.y)
            rat := aux_lem_32701 aux_sym_8683 hrange (by linarith only [h_step_13691]) h_step_38480
            mod := aux_lem_4921 aux_sym_3024 le_rfl (b.aux_le_lem_10380 (a := aux_sym_9400 h) rfl h_step_36804)
            abv := of_nnreal_lem_6 (by linarith only [h_step_22676]) (by linarith only [h_step_13290]) h_step_40959
            upper := fun ζ hζ => aux_lem_29511 (aux_sym_10764 ζ hζ) (mul_le_mul_of_nonneg_right
              (by unfold aux_sym_9833.aux_sym_406; linarith only [h_step_16612]) (Real.sqrt_nonneg _)) }, ?_⟩
  intro hlo ζ hζ ε hε0 aux_sym_3785 h_step_42453 J'
  have h_step_6258 : ∀ α, (h_step_51540 α).AuxNs149 r k₀ (logDef_79 η) := fun α => aux_lem_27548 hN (s.fld_1735 α) (s.fld_497 α) (s.fld_2099 α)
  have h_step_45948 : 0 ≤ Real.log 2 := by linarith
  have h_step_27036 : (e' : ℝ) * Real.log 2 ≤ eq * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : e' ≤ eq)) h_step_45948
  obtain ⟨h_step_51167, h_step_7095⟩ := b.aux_sym_3732 heq
  have h_step_45477 : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ Real.log ((2 ^ eq : ℕ) : ℝ) := by rw [h_step_38625]; linarith
  have h_step_42836 : Real.log ((2 ^ eq : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [h_step_38625]; exact h_step_51167
  have h2n : (0 : ℝ) ≤ 2 * (sc.n : ℝ) * Real.log 2 := by positivity
  have h_step_46474 : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ Real.log ((2 ^ (eq + 2 * sc.n) : ℕ) : ℝ) := by
    rw [h_step_38625]; push_cast; linarith
  have h_step_52452 : Real.log ((2 ^ (eq + 2 * sc.n) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_step_38625]; push_cast; linarith
  have h_step_3981 : ((2 ^ eq : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ (eq + 2 * sc.n) : ℕ) : ℝ) := by
    rw [h_step_37707, h_step_37707, pow_add]
    exact mul_le_mul_of_nonneg_left (b.aux_le_lem_3940 h_step_25428) (by positivity)
  set J : ∀ α, w.AuxNs3805 sc (2 ^ eq) ((h_step_51540 α).aux_sym_3831 h η) := fun α =>
    Classical.choice ((hsup _ (h_step_6258 α)).1 (2 ^ eq) h_step_45477 h_step_42836) with aux_sym_5952
  have hnα : ∀ α, aux_sym_7087 (ζ α).toAuxStruct302 (J α).toAuxStruct96.toAuxStruct302 (2 / sc.T) := by
    intro α
    obtain ⟨h_step_29879, h_step_54251, -⟩ := aux_sym_7357.eq_of_log_nnreal_lem_2 h_step_50137 h_step_42836 (J α)
    rw [← h_step_54251]
    exact aux_sym_7357.of_log_lem_32 h_step_3981 h_step_52452 (Classical.choice ((hsup _ (h_step_6258 α)).1 (2 ^ (eq + 2 * sc.n)) h_step_46474 h_step_52452)) (ζ α) h_step_29879
  have hpi := aux_sym_7087.aux_decl_151 hnα
  have hsq : Real.sqrt (∑ _α : Φ × Fin (r + 1), (2 / sc.T) ^ 2) =
      2 / sc.T * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (by positivity), mul_comm]
  have h_step_25721 : aux_sym_7087 s.y (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)
      ((ε + 2 / sc.T) * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) := by
    intro X hX
    have h1 := h_step_42453 X hX
    have h2 := hpi X hX
    rw [hsq] at h2
    rw [add_mul]
    exact (dist_triangle _ _ _).trans (add_le_add h1 h2)
  have h_step_9267 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * ((2 ^ e' : ℕ) : ℝ) := by
    rw [h_step_37707]; exact b.le_of_log_lem_24 hSt.aux_sym_4392.fld_2017 hlo
  have hfin := (H (ε + 2 / sc.T)).2.2.2.1 h_step_45477 h_step_9267 J h_step_25721 J'
  have hm : 1 ≤ Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := Real.one_le_sqrt.mpr (h_step_52482.trans hMM')
  have h_step_27643 : |C₃| ≤ 9 * |C₁| + |C₃| + 2 := by linarith [abs_nonneg C₁]
  have aux_sym_7917 := b.aux_le_lem_538 (a := aux_sym_9400 h) (ρ := (aux_sym_3513 β r : ℝ)) h_step_28926 h_step_256 h_step_51159 h_step_32593 hr0 h_step_42534 h_step_8222 h_step_4301 h_step_6475 h_step_52891 rfl h_step_36804 hε0 hm h_step_27643
  exact fun X hX => (hfin X hX).trans aux_sym_7917

end aux_sym_10207.AuxNs200.AuxNs1625

module

public import Proofs.Measure.MeasureExpLog11
public import Proofs.Measure.MeasureExpLogEq3
public import Proofs.ZMod.ZmodLogSqrtLe3
public import Proofs.Finset.ExpLogSqrtLe4
public import Proofs.Finset.ExpLogNnreal7
public import Proofs.General.LogNnrealLe3
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.Measure.MeasureExpLog20
public import Proofs.Finset.NnrealFinsetCardEq4
public import Proofs.General.SqrtLe9
public import Proofs.General.AuxLeLemmas189
public import Proofs.General.LogSqrtLe16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

set_option maxHeartbeats 800000 in
theorem exp_log_le_lem_128 (hH : expNnrealDef_4) : ∃ h_step_15061 C₀ : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∀ β h_step_2797 : ℝ, 0 < β → 0 < h_step_2797 →
    ∃ (C : ℝ) (c : ℕ), 1 ≤ C ∧
    ∀ {B x h_step_41925 Θ : ℝ} {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
      [Nonempty Φ] {h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427} {k₀ : ℤ} {eq eq₁ : ℕ} {E D R o ν U δ δ₁ h_step_37101 : ℝ},
    1 ≤ x → AuxNs3481 ce c C₀ B x h_step_41925 Θ sc h η (Fintype.card (aux_sym_4585 Φ β r)) → aux_sym_25 h η β r k₀ →
    (aux_sym_637 β r : ℝ) ≤ h_step_41925 → 1 / β ≤ h_step_41925 → Real.exp (-(k₀ * η)) ≤ h_step_41925 →
    ∀ s : AuxNs259.AuxNs5245 w sc h η β r Φ (2 ^ eq) (2 ^ eq₁) h_step_51540 k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
    ∀ ζ : ∀ α : Φ × Fin (r + 1), ZmodDistLogStruct2 w sc (2 ^ eq) ((h_step_51540 α).aux_sym_3831 h η), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
    aux_sym_7087 s.y (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (h_step_37101 * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
    sc.T ^ (1 / 1000 : ℝ) / 8 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 4 → 0 ≤ R → R ≤ Θ →
    0 ≤ o → o ≤ sc.T ^ (-(13 / 20 : ℝ)) → r ≤ sc.n → (eq : ℝ) * Real.log 2 ≤ h_step_41925 →
    0 ≤ δ → δ ≤ 1 / 100 → 0 ≤ δ₁ → δ₁ ≤ 1 / 100 → 0 ≤ h_step_37101 → h_step_37101 ≤ 1 →
    0 ≤ E → E ≤ (sc.n : ℝ) ^ 3 → 0 ≤ D → D ≤ h * Θ →
    D ≤ h * (∑ α, aux_sym_2427.wt (h_step_51540 α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
      h_step_2797 * h * Fintype.card (Φ × Fin (r + 1)) * (E + sc.n ^ 2) →
    0 ≤ ν → ν ≤ Real.sqrt (h_step_2797 * r * Fintype.card (Φ × Fin (r + 1))) →
    eq₁ ≤ eq → (eq : ℝ) - eq₁ ≤ h_step_2797 * sc.n →
    3 * sc.n * Real.log sc.Y + (h_step_2797 + 20) * sc.n + 4 * aux_sym_637 β r ≤ eq * Real.log 2 →
    (h_step_37101 + Real.sqrt η) * sc.n * (eq : ℝ) ^ 2 ≤ (sc.n : ℝ) ^ 2 →
    Nonempty (AuxStruct23 w sc h η (fun p : aux_sym_4585 Φ β r × Fin ⌈Θ ^ 450⌉₊ => auxDef_13411 (β := β) h η p.1)
      (fun _ => 2 ^ (eq₁ - 3 * aux_sym_637 β r - 9 * sc.n))
      (h * (∑ p : aux_sym_4585 Φ β r × Fin ⌈Θ ^ 450⌉₊, aux_sym_2427.wt (auxDef_13411 (β := β) h η p.1) η r 0 (AuxNs5455.logDef_54 η)) *
          ((eq₁ - 3 * aux_sym_637 β r - 9 * sc.n : ℕ) * Real.log 2) +
        C * h * Fintype.card (aux_sym_4585 Φ β r × Fin ⌈Θ ^ 450⌉₊) * (E + sc.n ^ 2))
      (Θ ^ 2100) (Θ ^ 300 * (o + sc.T ^ (-(9 / 10 : ℝ))))
      (Real.sqrt (C * sc.n * (δ + δ₁ + Real.sqrt η)))) := by
  obtain ⟨h_step_47002, h_step_4230, C₁, hC₁, h_step_26491⟩ := exp_log_le_lem_101 hH
  obtain ⟨h_step_53793, h_step_30915, hsplit⟩ := exp_log_le_lem_22 hH
  obtain ⟨h_step_40920, h_step_54045, C₃, h_step_28926, h_step_31071⟩ := log_sqrt_le_lem_7 hH
  obtain ⟨h_step_37877, h_step_5106, C₄, -, aux_sym_9899⟩ := log_sqrt_le_lem_27 hH
  obtain ⟨h_step_4014, h_step_17148, hsup⟩ := exp_log_le_lem_86 hH
  refine ⟨h_step_47002 + h_step_53793 + h_step_40920 + h_step_37877 + h_step_4014, h_step_4230 + h_step_30915 + h_step_54045 + h_step_5106 + h_step_17148, fun ce hce β h_step_2797 hβ h_step_34606 => ?_⟩
  obtain ⟨c₁, h_step_26491⟩ := h_step_26491 ce (by omega)
  obtain ⟨c₂, hsplit⟩ := hsplit ce (by omega)
  obtain ⟨c₃, h_step_31071⟩ := h_step_31071 ce (by omega)
  obtain ⟨c₄, aux_sym_9899⟩ := aux_sym_9899 ce (by omega)
  obtain ⟨h_step_17870, hsup⟩ := hsup ce (by omega)
  have hA : 0 ≤ 60 / β + 1 := by positivity
  have h_step_36503 : 0 ≤ (6 * (60 / β + 1) + 11 + 2 * h_step_2797) + C₁ * ((60 / β + 1) + 2) * (h_step_2797 + 1) + 2 +
      C₃ * (1 + (C₁ + 2)) := by
    have : 0 ≤ C₁ * ((60 / β + 1) + 2) * (h_step_2797 + 1) := by
      have : (0 : ℝ) ≤ C₁ := by linarith
      positivity
    have : 0 ≤ C₃ * (1 + (C₁ + 2)) := by nlinarith
    linarith
  refine ⟨((6 * (60 / β + 1) + 11 + 2 * h_step_2797) + C₁ * ((60 / β + 1) + 2) * (h_step_2797 + 1) + 2 +
      C₃ * (1 + (C₁ + 2))) + 600, c₁ + 6 * c₂ + 18 * c₃ + 700 * c₄ + h_step_17870 + 2000000 + ⌈C₁⌉₊ + ⌈C₃⌉₊,
    by linarith, ?_⟩
  intro B x h_step_41925 Θ w sc h η r Φ _ _ _ h_step_51540 k₀ eq eq₁ E D R o ν U δ δ₁ h_step_37101 hx hS hN h_step_4301 h_step_35486 hX s ζ hζ h_step_42453 aux_sym_8118 aux_sym_3777
    h_step_12408 h_step_11209 h_step_6475 ho hrn h_step_10765 aux_sym_6035 hδ h_step_10635 hδ₁ hε0 aux_sym_3785 h_step_4308 hE hD0 h_step_22431 hD h_step_12390 hν h_step_12373 hdiff hlo h_step_15580
  set c := c₁ + 6 * c₂ + 18 * c₃ + 700 * c₄ + h_step_17870 + 2000000 + ⌈C₁⌉₊ + ⌈C₃⌉₊ with h_step_47321
  set aux_sym_5538 := (6 * (60 / β + 1) + 11 + 2 * h_step_2797) + C₁ * ((60 / β + 1) + 2) * (h_step_2797 + 1) + 2 +
      C₃ * (1 + (C₁ + 2)) with aux_sym_7773
  set N := ⌈Θ ^ 450⌉₊ with h_step_50861
  set θ := (auxDef_7852 β r).toNNReal with h_step_34178
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hS.step.ge
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_23845 : (0 : ℝ) ≤ Θ := by linarith
  have h_step_5602 : h_step_41925 ≤ Θ := hS.fld_583
  have h_step_25833 : 0 < η := hS.fld_2681
  have h_step_21851 : η ≤ 1 / 10000 := hS.step.aux_sym_6187
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.aux_sym_1418
  have aux_sym_1930 : (0 : ℝ) ≤ sc.n := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h_step_27232 : (r : ℝ) ≤ sc.n := by exact_mod_cast hrn
  have ha0 : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
  have h_step_14704 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have aux_sym_9303 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h_step_23650 : 1 ≤ h := (one_le_pow₀ aux_sym_9572).trans hS.aux_sym_4392.fld_2143
  have aux_sym_8602 : 0 ≤ h := by linarith
  have h_step_9951 : 0 ≤ h_step_2797 * sc.n := mul_nonneg h_step_34606.le aux_sym_1930
  have h_step_20123 : 1 ≤ Real.log (h * sc.T) := LogSqrtNs6.log_le_lem_761 h_step_23650 hT
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have aux_sym_7077 : (c : ℝ) ≤ sc.n := by
    calc (c : ℝ) = c * 1 := (mul_one _).symm
      _ ≤ c * Real.log (h * sc.T) := mul_le_mul_of_nonneg_left h_step_20123 hc0
      _ ≤ sc.n := hS.log_fld_44
  have aux_sym_514 : (2000000 : ℝ) ≤ c := by exact_mod_cast (show 2000000 ≤ c by omega)
  have h_step_28640 : C₁ ≤ sc.n :=
    ((Nat.le_ceil C₁).trans (by exact_mod_cast (show ⌈C₁⌉₊ ≤ c by omega))).trans aux_sym_7077
  have h_step_14922 : C₃ ≤ sc.n :=
    ((Nat.le_ceil C₃).trans (by exact_mod_cast (show ⌈C₃⌉₊ ≤ c by omega))).trans aux_sym_7077
  have h_step_14040 : Θ ^ c ≤ sc.T := hS.step.pow_le
  have h_step_16562 : Θ ^ 9 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    SqrtNs6.aux_le_lem_1231 h_step_36657 h_step_14040 (by norm_num) (by push_cast; linarith)
  have h_step_22810 : Θ ^ 460 ≤ sc.T ^ (1 / 2000 : ℝ) :=
    SqrtNs6.aux_le_lem_1231 h_step_36657 h_step_14040 (by norm_num) (by push_cast; linarith)
  have h_step_51896 : Θ ^ 228 ≤ sc.T ^ (3 / 20 : ℝ) :=
    SqrtNs6.aux_le_lem_1231 h_step_36657 h_step_14040 (by norm_num) (by push_cast; linarith)
  obtain ⟨h_step_16341, h_step_11155⟩ := SqrtNs6.aux_le_lem_5191 (Θ := Θ) (by linarith)
  have aux_sym_5406 : ∀ a b : ℕ, a ≤ b → Θ ^ a ≤ Θ ^ b := fun a b hab => pow_le_pow_right₀ h_step_36657 hab
  have h_step_8675 : 2 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) h_step_23845
  have aux_sym_9449 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_33781 : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ Θ := hS.step.names
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h_step_7190 : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have h_step_27875 := Real.sqrt_nonneg η
  obtain ⟨hsq, h_step_1886⟩ := LogSqrtNs6.aux_le_lem_9651 h_step_25833 h_step_21851
  have h_step_48822 : 0 ≤ δ + Real.sqrt η := by linarith
  have h_step_13524 : 0 ≤ 8 * δ₁ + Real.sqrt η := by linarith
  have h_step_37006 : 0 ≤ 2 * (δ + Real.sqrt η) + η := by linarith
  have h_step_40628 : 0 ≤ 2 * (8 * δ₁ + Real.sqrt η) + η := by linarith
  have h_step_10087 : 0 ≤ (sc.T)⁻¹ := inv_nonneg.mpr aux_sym_4786.le
  have aux_sym_989 : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_27332 : 0 ≤ sc.T ^ (-(13 / 20 : ℝ)) := Real.rpow_nonneg aux_sym_4786.le _
  have aux_sym_8766 : AuxNs3481 ce c₁ h_step_4230 B x h_step_41925 Θ sc h η (Fintype.card (aux_sym_4585 Φ β r)) :=
    AuxNs3481.mono hx (by omega) (by omega) le_rfl hS
  have h_step_23252 : AuxNs3481 ce h_step_17870 h_step_17148 B x h_step_41925 Θ sc h η (Fintype.card (aux_sym_4585 Φ β r)) :=
    AuxNs3481.mono hx (by omega) (by omega) le_rfl hS
  have h_step_34612 : ((2 * Fintype.card (aux_sym_4585 Φ β r) : ℕ) : ℝ) ≤ Θ ^ 6 := by
    push_cast; linarith [aux_sym_5406 2 6 (by norm_num)]
  have h_step_43776 : ((2 * Fintype.card (aux_sym_4585 Φ β r) : ℕ) : ℝ) ≤ Θ ^ 18 := by
    push_cast; linarith [aux_sym_5406 2 18 (by norm_num)]
  have h_step_31419 : ((Fintype.card (aux_sym_4585 Φ β r × Fin N) : ℕ) : ℝ) ≤ Θ ^ 700 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast
    calc (Fintype.card (aux_sym_4585 Φ β r) : ℝ) * N ≤ Θ * Θ ^ 451 := mul_le_mul h_step_33781 h_step_16341 aux_sym_6804 h_step_23845
      _ = Θ ^ 452 := by ring
      _ ≤ Θ ^ 700 := aux_sym_5406 _ _ (by norm_num)
  have h_step_1981 : AuxNs3481 ce c₂ h_step_30915 B x h_step_41925 (Θ ^ 6) sc h η (2 * Fintype.card (aux_sym_4585 Φ β r)) :=
    AuxNs3481.pow hx (by norm_num) h_step_34612 (AuxNs3481.mono (c := c) hx (by omega) (by omega) le_rfl hS)
  have h_step_13863 : AuxNs3481 ce c₃ h_step_54045 B x h_step_41925 (Θ ^ 18) sc h η (2 * Fintype.card (aux_sym_4585 Φ β r)) :=
    AuxNs3481.pow hx (by norm_num) h_step_43776 (AuxNs3481.mono (c := c) hx (by omega) (by omega) le_rfl hS)
  have h_step_39683 : AuxNs3481 ce c₄ h_step_5106 B x h_step_41925 (Θ ^ 700) sc h η (Fintype.card (aux_sym_4585 Φ β r × Fin N)) :=
    AuxNs3481.pow hx (by norm_num) h_step_31419 (AuxNs3481.mono (c := c) hx (by omega) (by omega) le_rfl hS)
  obtain ⟨h_step_29657, h_step_49787, h_step_36029, h_step_35108, h_step_7898, h_step_12545, hUt⟩ := LogSqrtNs6.aux_le_lem_9991 hΘ h_step_16562 aux_sym_8118 aux_sym_3777
  obtain ⟨-, hsupp⟩ := hsup (w := w) (m := r) hx h_step_23252 hN.fld_2185 hX hrn hUt
  have hX1 : 1 ≤ Real.exp (-(k₀ * η)) := by
    apply Real.one_le_exp
    have : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hN.fld_2185
    exact neg_nonneg.mpr (mul_nonpos_iff.mpr (Or.inr ⟨this, h_step_25833.le⟩))
  have h_step_10053 : 0 ≤ Real.log (8 * Real.exp (-(k₀ * η))) := Real.log_nonneg (by linarith)
  have h_step_32564 : (sc.n : ℝ) ≤ 3 * sc.n * Real.log sc.Y := by
    have : (0 : ℝ) ≤ r * Real.log (8 * Real.exp (-(k₀ * η))) := mul_nonneg hr0 h_step_10053
    linarith
  have h_step_2321 : (eq₁ : ℝ) ≤ eq := by exact_mod_cast h_step_12373
  have heqL : (eq : ℝ) * Real.log 2 ≤ eq := mul_le_of_le_one_right (Nat.cast_nonneg _) aux_sym_9303
  have h_step_28432 : 20 * (sc.n : ℝ) ≤ h_step_41925 := by linarith
  have h_step_11119 : 20 * (sc.n : ℝ) ≤ eq := by linarith
  have h_step_22996 : h_step_2797 * sc.n ≤ h_step_41925 := by linarith
  have aux_sym_1276 : 4 * aux_sym_637 β r + 20 * sc.n ≤ eq₁ := by
    have : ((4 * aux_sym_637 β r + 20 * sc.n : ℕ) : ℝ) ≤ eq₁ := by push_cast; linarith
    exact_mod_cast this
  have h_step_40666 : ((eq₁ - 3 * aux_sym_637 β r - 8 * sc.n : ℕ) : ℝ) = eq₁ - 3 * aux_sym_637 β r - 8 * sc.n := by
    have := congrArg (fun m : ℕ => (m : ℝ))
      (show eq₁ - 3 * aux_sym_637 β r - 8 * sc.n + 3 * aux_sym_637 β r + 8 * sc.n = eq₁ by omega)
    push_cast at this; linarith
  have h_step_20729 : ((eq - 3 * aux_sym_637 β r - 2 * sc.n : ℕ) : ℝ) = eq - 3 * aux_sym_637 β r - 2 * sc.n := by
    have := congrArg (fun m : ℕ => (m : ℝ))
      (show eq - 3 * aux_sym_637 β r - 2 * sc.n + 3 * aux_sym_637 β r + 2 * sc.n = eq by omega)
    push_cast at this; linarith
  have h_step_38837 : ((eq₁ - 3 * aux_sym_637 β r - 9 * sc.n : ℕ) : ℝ) = eq₁ - 3 * aux_sym_637 β r - 9 * sc.n := by
    have := congrArg (fun m : ℕ => (m : ℝ))
      (show eq₁ - 3 * aux_sym_637 β r - 9 * sc.n + 3 * aux_sym_637 β r + 9 * sc.n = eq₁ by omega)
    push_cast at this; linarith
  have h_step_11339 : 3 * sc.n * Real.log sc.Y ≤ ((eq₁ - 3 * aux_sym_637 β r - 8 * sc.n : ℕ) : ℝ) * Real.log 2 := by
    rw [h_step_40666]; exact LogSqrtNs6.aux_lem_99 h_step_14704 aux_sym_9303 h_step_9951 aux_sym_1930 ha0 hdiff hlo
  have h_step_6011 : r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤
      ((eq₁ - 3 * aux_sym_637 β r - 8 * sc.n : ℕ) : ℝ) * Real.log 2 := hsupp.trans h_step_11339
  have hmono : ∀ a b : ℕ, a ≤ b → (a : ℝ) * Real.log 2 ≤ b * Real.log 2 := fun a b hab =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hab) h_step_14704.le
  have h_step_43254 : r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤
      ((eq₁ - 3 * aux_sym_637 β r - 4 * sc.n : ℕ) : ℝ) * Real.log 2 := h_step_6011.trans (hmono _ _ (by omega))
  have h_step_34277 : 3 * sc.n * Real.log sc.Y ≤ ((eq - 3 * aux_sym_637 β r - 4 * sc.n : ℕ) : ℝ) * Real.log 2 :=
    h_step_11339.trans (hmono _ _ (by omega))
  have h_step_2464 : 3 * sc.n * Real.log sc.Y ≤ ((eq - 3 * aux_sym_637 β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2 :=
    h_step_34277.trans (hmono _ _ (by omega))
  have h_step_32013 : ((eq - 3 * aux_sym_637 β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2 ≤ h_step_41925 := (hmono _ _ (by omega)).trans h_step_10765
  have h_step_34197 : ((eq - 3 * aux_sym_637 β r - 4 * sc.n : ℕ) : ℝ) * Real.log 2 ≤ h_step_41925 := (hmono _ _ (by omega)).trans h_step_10765
  have h_step_10439 : C₁ * h_step_37101 ≤ 1 / 400 := LogSqrtNs6.aux_le_lem_6737 hε0 h_step_27875 hn1 h_step_11119 h_step_28640 h_step_15580
  have h_step_25947 : 0 ≤ C₁ * h_step_37101 + Real.sqrt η := add_nonneg (mul_nonneg (by linarith) hε0) h_step_27875
  have hε₁ : C₁ * h_step_37101 + Real.sqrt η ≤ 1 := by linarith
  have h_step_41382 : 0 ≤ C₁ * h_step_37101 + Real.sqrt η + η := by linarith
  have hε₂ : C₁ * h_step_37101 + Real.sqrt η + η ≤ 1 / 2 := by linarith
  have hδ₂ : 2 * (δ + Real.sqrt η) + η ≤ 1 := by linarith
  have h_step_19452 : 2 * (8 * δ₁ + Real.sqrt η) + η ≤ 1 := by linarith
  have ho' : o ≤ sc.T ^ (-(1 / 2 : ℝ)) := ho.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))
  obtain ⟨ho₁, ho₂, h_step_25702, h_step_28340⟩ := LogSqrtNs6.aux_le_lem_3716 hΘ aux_sym_9572 h_step_51896 h_step_6475 ho (Real.sqrt_nonneg _) h_step_11155
  obtain ⟨h_step_49472, h_step_37551, hΛ, he₀⟩ := LogSqrtNs6.aux_sym_5050 hΘ aux_sym_9572 h_step_22810 aux_sym_6804 h_step_16341 (Real.sqrt_nonneg _) h_step_11155
  have h_step_21700 : ν ^ 2 ≤ Fintype.card (Φ × Fin (r + 1)) * (h_step_2797 * r) := by
    have h0 : 0 ≤ h_step_2797 * r * Fintype.card (Φ × Fin (r + 1)) :=
      mul_nonneg (mul_nonneg h_step_34606.le hr0) (Nat.cast_nonneg _)
    have := pow_le_pow_left₀ h_step_12390 hν 2
    rw [Real.sq_sqrt h0] at this
    linarith
  have h_step_36092 : h_step_2797 * r ≤ Θ := by
    have := mul_le_mul_of_nonneg_left h_step_27232 h_step_34606.le
    linarith
  obtain ⟨u, h_step_51652⟩ := h_step_26491 (e' := eq - 3 * aux_sym_637 β r - 2 * sc.n) (e₂ := eq₁ - 3 * aux_sym_637 β r - 4 * sc.n) (h_step_441 := h_step_2797 * r)
    hx aux_sym_8766 hN h_step_4301 h_step_35486 hX s h_step_29657 h_step_49787 h_step_12408 h_step_11209 hD0 h_step_22431 h_step_6475 ho' hrn h_step_10765 aux_sym_6035 (by linarith) h_step_10635 (by linarith) h_step_12390
    h_step_21700 h_step_36092 (by omega) (by omega) (by omega) h_step_43254
  have aux_sym_5952 := h_step_51652 h_step_2464 ζ hζ h_step_37101 hε0 aux_sym_3785 h_step_42453
  have h_step_3053 : AuxNs5455.logDef_54 η ≤ logDef_79 η :=
    Int.ceil_mono (div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by norm_num)) h_step_25833.le)
  have h_step_1921 : ∀ P : aux_sym_2427, P.AuxNs149 r 0 (AuxNs5455.logDef_54 η) → P.AuxNs149 r k₀ (logDef_79 η) := fun P hP =>
    ⟨hP.1, hP.2.1, hP.2.2.1, fun j k hjk =>
      ⟨le_trans hN.fld_2185 (hP.2.2.2 j k hjk).1, lt_of_lt_of_le (hP.2.2.2 j k hjk).2 h_step_3053⟩⟩
  have h_step_34902 : ∀ x : aux_sym_4585 Φ β r, (auxDef_6766 (β := β) h η h_step_51540 x).AuxNs149 r 0 (AuxNs5455.logDef_54 η) := aux_lem_30289 hN (aux_lem_20993 hN s)
  have h_step_12889 : ∀ x : aux_sym_4585 Φ β r, (auxDef_13411 (Φ := Φ) (β := β) (r := r) h η x).AuxNs149 r 0 (AuxNs5455.logDef_54 η) :=
    aux_lem_15050 hN
  have h_step_42528 : ∀ x : aux_sym_4585 Φ β r, (auxDef_6766 (β := β) h η h_step_51540 x).AuxNs149 r k₀ (logDef_79 η) := fun x => h_step_1921 _ (h_step_34902 x)
  have h_step_11966 : ∀ x : aux_sym_4585 Φ β r, (auxDef_1082 (Φ := Φ) (β := β) (r := r) h η k₀ x).AuxNs149 r k₀ (logDef_79 η) := fun x =>
    aux_sym_10207.AuxNs200.aux_lem_14648 hN x.1.2 (Nat.lt_succ_iff.mp x.2.isLt)
  have h_step_52154 : ∀ x : aux_sym_4585 Φ β r, (auxDef_13411 (Φ := Φ) (β := β) (r := r) h η x).AuxNs149 r k₀ (logDef_79 η) := fun x =>
    aux_sym_10207.AuxNs200.AuxNs5531.aux_lem_3597 hN.h_pos hN.fld_2681 hN.fld_2271 hN.fld_1526 hN.fld_2639 hN.fld_2185 x
  have h_step_54337 : 0 ≤ auxDef_7852 β r := by linarith [(aux_le_lem_2926 hN).1]
  have h_step_10715 : (θ : ℝ) = auxDef_7852 β r := by rw [h_step_34178]; exact Real.coe_toNNReal _ h_step_54337
  have h_step_25351 : (sc.T)⁻¹ ≤ (θ : ℝ) := by
    rw [h_step_10715]
    have : (sc.T)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith [(aux_le_lem_2926 hN).1]
  have h_step_37396 : (θ : ℝ) ≤ 1 := by rw [h_step_10715]; exact (aux_le_lem_2926 hN).2
  have hS0 : 0 ≤ ∑ l, (nnrealDef_89 β r l : ℝ) := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  have h_step_14450 : ∑ l, (nnrealDef_89 β r l : ℝ) ≤ aux_sym_637 β r + 1 := sum_le_lem_372 hN
  have h_step_44230 : C₁ ≤ Θ := by linarith
  have h_step_43297 : (aux_sym_3513 β r : ℝ) = aux_sym_637 β r + 2 * r := by simp [aux_sym_3513]
  obtain ⟨h_step_46862, h_step_18295⟩ := LogSqrtNs6.aux_le_lem_9037 (S := ∑ l, (nnrealDef_89 β r l : ℝ)) (W := (Fintype.card (aux_sym_4585 Φ β r) : ℝ))
    (ρ := (aux_sym_3513 β r : ℝ)) (X := h_step_2797 * r + 1) hΘ hS0 (by linarith) hD0 h_step_22431 (by linarith) h_step_44230 aux_sym_8602
    (Nat.cast_nonneg _) h_step_33781 (Nat.cast_nonneg _) (by linarith)
    (add_nonneg (mul_nonneg h_step_34606.le hr0) zero_le_one) (by linarith)
  have h_step_41229 : (∑ l, (nnrealDef_89 β r l : ℝ)) * D + C₁ * h * Fintype.card (aux_sym_4585 Φ β r) * aux_sym_3513 β r * (h_step_2797 * r + 1) ≤
      h * Θ ^ 6 := by linarith
  obtain ⟨aux_sym_4919⟩ := hsplit (K := auxDef_6766 (β := β) h η h_step_51540) (P' := auxDef_1082 (Φ := Φ) (β := β) (r := r) h η k₀)
    (P := auxDef_13411 (Φ := Φ) (β := β) (r := r) h η) (m := r) (e := eq - 3 * aux_sym_637 β r - 2 * sc.n)
    (ex := eq - 3 * aux_sym_637 β r - 4 * sc.n) (e₂ := eq₁ - 3 * aux_sym_637 β r - 4 * sc.n) (e₃ := eq₁ - 3 * aux_sym_637 β r - 8 * sc.n)
    (ε := C₁ * h_step_37101 + Real.sqrt η) (U := U - 3 * Θ) (R := Θ ^ 6) θ u.u hx h_step_1981 hN.fld_2185 hX hrn h_step_42528 h_step_11966 h_step_52154 h_step_25351
    h_step_37396 (aux_eq_lem_14264 hN s) (aux_lem_7832 hN) h_step_36029 h_step_35108 (by positivity) le_rfl h_step_46862 h_step_41229
    (add_nonneg (mul_nonneg h_step_23845 h_step_6475) aux_sym_989) ho₁ h_step_32013 h_step_48822 (by linarith) h_step_13524 (by linarith) h_step_25947 hε₁ h_step_2464
    (by omega) (by omega) (by omega) (by omega) h_step_6011 aux_sym_5952 u.rat u.abv u.upper u.mod
  have h_step_51882 : (Θ ^ 6) ^ 3 ≤ Θ ^ 18 := by rw [← pow_mul]
  have h_step_1551 : (∑ l, (nnrealDef_89 β r l : ℝ)) * D + C₁ * h * Fintype.card (aux_sym_4585 Φ β r) * aux_sym_3513 β r * (h_step_2797 * r + 1) + h ≤
      h * Θ ^ 18 := h_step_18295.trans (mul_le_mul_of_nonneg_left (aux_sym_5406 6 18 (by norm_num)) aux_sym_8602)
  have h_step_30151 : (Θ ^ 18) ^ 25 ≤ (N : ℝ) := by rw [← pow_mul]; exact Nat.le_ceil _
  have h_step_11716 : (22 : ℝ) ≤ Θ ^ 18 := by linarith [le_self_pow₀ h_step_36657 (show 18 ≠ 0 by norm_num)]
  have h_step_47183 : (sc.T)⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  obtain ⟨v, h_step_39218, h_step_54467, h_step_24168, h_step_30441⟩ := h_step_31071 N hx h_step_13863 h_step_7898 h_step_12545 (by positivity) h_step_51882 (by linarith) h_step_1551
    (add_nonneg (add_nonneg (mul_nonneg h_step_23845 h_step_6475) aux_sym_989) aux_sym_989) ho₂ hrn h_step_32013 h_step_37006 hδ₂ h_step_40628 h_step_19452 h_step_41382 hε₂ h_step_34902 h_step_12889 (by norm_num) h_step_11716 h_step_10087 h_step_47183
    (by omega) h_step_34277 h_step_30151 h_step_49472 aux_sym_4919
  set D₃ : ℝ := (N : ℝ) * ((∑ l, (nnrealDef_89 β r l : ℝ)) * D + C₁ * h * Fintype.card (aux_sym_4585 Φ β r) * aux_sym_3513 β r *
      (h_step_2797 * r + 1) + h - h * (∑ α, aux_sym_2427.wt (nnrealDef_87 θ (auxDef_6766 (β := β) h η h_step_51540) α) η r 0 (AuxNs5455.logDef_54 η)) *
      ((eq - 3 * aux_sym_637 β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) +
      C₃ * h * Fintype.card (aux_sym_4585 Φ β r) * N * ((sc.n : ℝ) ^ 2 + (C₁ * h_step_37101 + Real.sqrt η + η) * sc.n *
        (((eq - 3 * aux_sym_637 β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) ^ 2) with h_step_45738
  have hv' : AuxNs243 v ((Θ ^ 18) ^ 13 * Real.sqrt N) (max D₃ 0)
      (Real.sqrt N * (Θ * o + sc.T ^ (-(9 / 10 : ℝ)) + sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ))) :=
    aux_lem_32701 h_step_39218 le_rfl (le_max_left _ _) le_rfl
  have h_step_10481 : η ≤ 1 / 10 ^ 4 := le_of_le_of_eq h_step_21851 (by norm_num)
  have h_step_10093 : 0 ≤ ∑ x, aux_sym_2427.wt (nnrealDef_87 θ (auxDef_6766 (β := β) h η h_step_51540) x) η r 0 (AuxNs5455.logDef_54 η) :=
    Finset.sum_nonneg fun x _ => (aux_le_lem_6234 h_step_25833 h_step_10481 ((of_nnreal_lem_258 θ h_step_34902 x).2.1)).1
  have h_step_32566 : 0 ≤ ∑ x, aux_sym_2427.wt (auxDef_13411 (Φ := Φ) (β := β) (r := r) h η x) η r 0 (AuxNs5455.logDef_54 η) :=
    Finset.sum_nonneg fun x _ => (aux_le_lem_6234 h_step_25833 h_step_10481 ((h_step_12889 x).2.1)).1
  have h_step_49252 : 0 ≤ ((eq - 3 * aux_sym_637 β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) h_step_14704.le
  have h_step_9458 : max D₃ 0 ≤ h * Θ ^ 700 := by
    refine max_le ?_ (mul_nonneg aux_sym_8602 (by positivity))
    exact LogSqrtNs6.aux_le_lem_5023 hΘ aux_sym_6804 h_step_16341 h_step_18295
      (mul_nonneg (mul_nonneg (mul_nonneg aux_sym_8602 h_step_10093) (Nat.cast_nonneg _)) h_step_14704.le) (by linarith) (by linarith) aux_sym_8602
      (Nat.cast_nonneg _) h_step_33781 aux_sym_1930 (by linarith) h_step_41382 (by linarith) h_step_49252 (by linarith)
  have h_step_44636 : ∀ p : aux_sym_4585 Φ β r × Fin N, (auxDef_13411 (Φ := Φ) (β := β) (r := r) h η p.1).AuxNs149 r 0 (AuxNs5455.logDef_54 η) :=
    fun p => aux_lem_15050 hN p.1
  haveI : Nonempty (Fin N) := ⟨⟨0, h_step_7190⟩⟩
  obtain ⟨st⟩ := aux_sym_9899 (P := fun p : aux_sym_4585 Φ β r × Fin N => auxDef_13411 (Φ := Φ) (β := β) (r := r) h η p.1) (m := r)
    (e₃ := eq₁ - 3 * aux_sym_637 β r - 8 * sc.n) (e'' := eq₁ - 3 * aux_sym_637 β r - 9 * sc.n) v hx h_step_39683 h_step_7898 h_step_12545 (by positivity) h_step_37551
    (le_max_right _ _) h_step_9458 (add_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (add_nonneg (mul_nonneg h_step_23845 h_step_6475) aux_sym_989) aux_sym_989)) aux_sym_989) h_step_25702 hrn h_step_34197 h_step_37006 hδ₂ h_step_40628 h_step_19452 h_step_44636
    hv' h_step_24168 h_step_30441 (by positivity) hΛ (mul_nonneg (by positivity) h_step_10087) he₀ h_step_54467 (by omega) (by omega) (by omega)
  have hM1 : (1 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := by exact_mod_cast Fintype.card_pos
  have h_step_6503 : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) = Fintype.card (Φ × Fin (r + 1)) * ((aux_sym_637 β r : ℝ) + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)), Fintype.card_fin]; push_cast; ring
  have h_step_23272 : ∑ x, aux_sym_2427.wt (nnrealDef_87 θ (auxDef_6766 (β := β) h η h_step_51540) x) η r 0 (AuxNs5455.logDef_54 η) ≤
      Fintype.card (Φ × Fin (r + 1)) * ((aux_sym_637 β r : ℝ) + 1) * r := by
    rw [← h_step_6503]
    calc _ ≤ ∑ _x : aux_sym_4585 Φ β r, (r : ℝ) :=
          Finset.sum_le_sum fun x _ => (aux_le_lem_6234 h_step_25833 h_step_10481 ((of_nnreal_lem_258 θ h_step_34902 x).2.1)).2
      _ = _ := by simp
  have h_step_37735 : ∑ x, aux_sym_2427.wt (auxDef_13411 (Φ := Φ) (β := β) (r := r) h η x) η r 0 (AuxNs5455.logDef_54 η) ≤
      Fintype.card (Φ × Fin (r + 1)) * ((aux_sym_637 β r : ℝ) + 1) * r := by
    rw [← h_step_6503]
    calc _ ≤ ∑ _x : aux_sym_4585 Φ β r, (r : ℝ) :=
          Finset.sum_le_sum fun x _ => (aux_le_lem_6234 h_step_25833 h_step_10481 ((h_step_12889 x).2.1)).2
      _ = _ := by simp
  have h_step_12641 : (∑ l, (nnrealDef_89 β r l : ℝ)) * (∑ α, aux_sym_2427.wt (h_step_51540 α) η r 0 ⌈Real.log 1.9 / η⌉) =
      ∑ x : aux_sym_4585 Φ β r, aux_sym_2427.wt (auxDef_6766 (β := β) h η h_step_51540 x) η r 0 (AuxNs5455.logDef_54 η) := by
    rw [sum_lem_14 hN h_step_51540]
    congr 1
    exact Finset.sum_congr rfl fun α _ => (log_eq_lem_45 hN s α).symm
  have h_step_36417 : (aux_sym_637 β r : ℝ) ≤ (60 / β + 1) * sc.n := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 60 * (r : ℝ) / β from div_nonneg (by positivity) hβ.le)
    have h2 : 60 * (r : ℝ) / β ≤ 60 / β * sc.n := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) hβ.le
    have h3 : (aux_sym_637 β r : ℝ) = (⌈60 * (r : ℝ) / β⌉₊ : ℝ) := rfl
    rw [h3]; linarith
  have h_step_8137 : (C₁ * h_step_37101 + Real.sqrt η + η) * sc.n * (((eq - 3 * aux_sym_637 β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) ^ 2 ≤
      (C₁ + 2) * (sc.n : ℝ) ^ 2 := by
    have aux_sym_3129 : 1 * Real.sqrt η ≤ (C₁ + 1) * Real.sqrt η := mul_le_mul_of_nonneg_right (by linarith) h_step_27875
    have aux_sym_2778 : C₁ * h_step_37101 + Real.sqrt η + η ≤ (C₁ + 2) * (h_step_37101 + Real.sqrt η) := by linarith
    have y2 : (((eq - 3 * aux_sym_637 β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) ^ 2 ≤ (eq : ℝ) ^ 2 :=
      pow_le_pow_left₀ h_step_49252 ((hmono _ _ (by omega)).trans heqL) 2
    calc _ ≤ (C₁ + 2) * (h_step_37101 + Real.sqrt η) * sc.n * (eq : ℝ) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right aux_sym_2778 aux_sym_1930) y2 (sq_nonneg _)
            (mul_nonneg (mul_nonneg (by linarith) (by linarith)) aux_sym_1930)
      _ = (C₁ + 2) * ((h_step_37101 + Real.sqrt η) * sc.n * (eq : ℝ) ^ 2) := by ring
      _ ≤ (C₁ + 2) * (sc.n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h_step_15580 (by linarith)
  have h_step_11342 := AuxNs1127.aux_le_lem_9016 (h := h) (N := (N : ℝ)) (M := (Fintype.card (Φ × Fin (r + 1)) : ℝ))
    (n := (sc.n : ℝ)) (r := (r : ℝ)) (r' := (aux_sym_637 β r : ℝ)) (ρ := (aux_sym_3513 β r : ℝ)) (h_step_2797 := h_step_2797) (C₁ := C₁) (C₃ := C₃)
    (E := E) (D := D) (ε := C₁ * h_step_37101 + Real.sqrt η + η) (L := Real.log 2) (A := 60 / β + 1) (K₁ := C₁ + 2)
    (eq := (eq : ℝ)) (eA := ((eq₁ - 3 * aux_sym_637 β r - 9 * sc.n : ℕ) : ℝ)) (e' := ((eq - 3 * aux_sym_637 β r - 2 * sc.n : ℕ) : ℝ))
    aux_sym_8602 (by exact_mod_cast h_step_7190) hM1 hn1 hr0 h_step_27232 ha0 hA h_step_36417 h_step_43297 h_step_34606.le (by linarith) (by linarith) h_step_4308 h_step_14704.le
    aux_sym_9303 hD hS0 h_step_14450 h_step_12641 (sum_lem_144 hN s) h_step_10093 h_step_23272 h_step_32566 h_step_37735 (by rw [h_step_20729]; linarith)
    (by rw [h_step_20729]; linarith) (by rw [h_step_38837]; linarith) (by rw [h_step_38837]; linarith) (by linarith) h_step_8137
  have h_step_27062 : D₃ + h ≤ h * ((N : ℝ) * ∑ x, aux_sym_2427.wt (auxDef_13411 (Φ := Φ) (β := β) (r := r) h η x) η r 0 (AuxNs5455.logDef_54 η)) *
      (((eq₁ - 3 * aux_sym_637 β r - 9 * sc.n : ℕ) : ℝ) * Real.log 2) +
      aux_sym_5538 * h * (Fintype.card (Φ × Fin (r + 1)) * ((aux_sym_637 β r : ℝ) + 1) * N) * (E + (sc.n : ℝ) ^ 2) := by
    rw [h_step_45738, h_step_6503]; exact h_step_11342
  have h_step_26222 : ∑ p : aux_sym_4585 Φ β r × Fin N, aux_sym_2427.wt (auxDef_13411 (Φ := Φ) (β := β) (r := r) h η p.1) η r 0 (AuxNs5455.logDef_54 η) =
      (N : ℝ) * ∑ x, aux_sym_2427.wt (auxDef_13411 (Φ := Φ) (β := β) (r := r) h η x) η r 0 (AuxNs5455.logDef_54 η) := by
    rw [Fintype.sum_prod_type]; simp [Finset.mul_sum]
  have h_step_41274 : ((Fintype.card (aux_sym_4585 Φ β r × Fin N) : ℕ) : ℝ) =
      Fintype.card (Φ × Fin (r + 1)) * ((aux_sym_637 β r : ℝ) + 1) * N := by
    rw [Fintype.card_prod (aux_sym_4585 Φ β r), Fintype.card_fin]; push_cast; rw [h_step_6503]
  refine (AuxStruct23.mono ?_ ?_ ?_ ?_ st).elim fun s' _ => ⟨s'⟩
  · rw [h_step_26222, h_step_41274]
    refine LogSqrtNs6.aux_le_lem_1859 aux_sym_8602 ?_ ?_ h_step_4308 hn1 h_step_36503 h_step_27062
    · exact mul_nonneg (mul_nonneg aux_sym_8602 (mul_nonneg aux_sym_6804 h_step_32566)) (mul_nonneg (Nat.cast_nonneg _) h_step_14704.le)
    · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 (by linarith))
        (by exact_mod_cast h_step_7190)
  · rw [← pow_mul]
  · exact h_step_28340
  · exact LogSqrtNs6.aux_le_lem_87 aux_sym_1930 aux_sym_6035 h_step_10635 h_step_27875 h_step_1886 (by linarith)

end aux_sym_10207.AuxNs200.AuxNs1625

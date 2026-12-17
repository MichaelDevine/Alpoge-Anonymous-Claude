module

public import Proofs.Measure.MeasureExpLog21
public import Proofs.Measure.MeasureNnrealFinsetNonempty
public import Proofs.General.LogNnrealLe13
public import Proofs.General.SqrtNnrealLe6
public import Proofs.General.LogNnrealLe3
public import Proofs.General.ExpLogSqrtEq
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.Finset.LogSqrtNnrealLe6
public import Proofs.General.LogSqrtNnrealLe5
public import Proofs.General.LogNnreal3
public import Proofs.Measure.MeasureExpLog2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

theorem card_lem_70 {Φ : Type} [Fintype Φ] [DecidableEq Φ] (β : ℝ) (r h₀ N₂ : ℕ) :
    (Fintype.card ((Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) : ℝ) =
      2 ^ h₀ * Fintype.card (aux_sym_4585 Φ β r × Fin N₂) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  simp only [aux_sym_4585, Fintype.card_prod, Fintype.card_fin, AuxStruct21.aux_decl_913]
  push_cast
  ring

theorem card_lem_23 {Φ : Type} [Fintype Φ] [DecidableEq Φ] (β : ℝ) (r h₀ N₂ N₃ N₄ : ℕ) :
    (Fintype.card ((Fin (AuxStruct21.aux_decl_913 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1)) : ℝ) =
      N₄ * Fintype.card (((Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

theorem aux_le_lem_3680 {h N₃ N₄ AuxNs643 aux_sym_7879 E₁ K n L X : ℝ} (hh : 0 ≤ h) (hN₃ : 1 ≤ N₃) (h_step_31784 : 1 ≤ N₄) (h_step_30116 : 1 ≤ AuxNs643)
    (hK : 0 ≤ K) (hE : 0 ≤ E₁) (hn : 2 ≤ n) (hX : X ≤ N₃ * (h * aux_sym_7879 * L + h * AuxNs643 * (E₁ + K * n ^ 2))) :
    N₄ * X + h ≤ h * (N₃ * N₄ * aux_sym_7879 * L) + h * (N₄ * (AuxNs643 * N₃)) * ((K + 1) * (E₁ + n ^ 2)) := by
  have h1 : N₄ * X ≤ N₄ * (N₃ * (h * aux_sym_7879 * L + h * AuxNs643 * (E₁ + K * n ^ 2))) :=
    mul_le_mul_of_nonneg_left hX (by linarith)
  have hQ : 1 ≤ N₄ * (AuxNs643 * N₃) := one_le_mul_of_one_le_of_one_le h_step_31784 (one_le_mul_of_one_le_of_one_le h_step_30116 hN₃)
  have hq : 1 ≤ N₄ * (AuxNs643 * N₃) * (K * E₁ + n ^ 2) :=
    one_le_mul_of_one_le_of_one_le hQ (by nlinarith [mul_nonneg hK hE])
  have h2 : h ≤ h * (N₄ * (AuxNs643 * N₃) * (K * E₁ + n ^ 2)) := le_mul_of_one_le_right hh hq
  have e : h * (N₃ * N₄ * aux_sym_7879 * L) + h * (N₄ * (AuxNs643 * N₃)) * ((K + 1) * (E₁ + n ^ 2)) =
      N₄ * (N₃ * (h * aux_sym_7879 * L + h * AuxNs643 * (E₁ + K * n ^ 2))) + h * (N₄ * (AuxNs643 * N₃) * (K * E₁ + n ^ 2)) := by ring
  rw [e]
  linarith

set_option maxHeartbeats 800000 in
theorem log_sqrt_le_lem_19 (hH : expNnrealDef_4) : ∃ h_step_15061 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ,
    ∀ {B x h_step_41925 Θ : ℝ} {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
      [Nonempty Φ] {k₀ : ℤ} {h₀ N₂ N₃ N₄ eA h_step_2939 G' : ℕ} {E₁ D R o ε : ℝ},
    1 ≤ x → AuxNs3481 ce c C₀ B x h_step_41925 Θ sc h η (Fintype.card (aux_sym_4585 Φ β r × Fin N₂)) → aux_sym_25 h η β r k₀ →
    r ≤ sc.n → 1 ≤ N₂ → (2 : ℝ) ^ h₀ ≤ Θ → (r * eA : ℝ) ≤ 2 ^ h₀ →
    100 * (h₀ + 1) * Real.log (h * sc.T) ≤ sc.n →
    Θ ^ 300 ≤ N₃ → (N₃ : ℝ) ≤ Θ ^ 301 → Θ ^ 700 ≤ N₄ → (N₄ : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (100 * Real.log sc.T) ^ 2 ≤ sc.n →
    h_step_2939 + (G' + 1) * r + 3 * sc.n ≤ eA → 3 * sc.n * Real.log sc.Y + sc.n ≤ eA * Real.log 2 →
    (eA : ℝ) * Real.log 2 ≤ h_step_41925 → 5 * sc.n ≤ h_step_2939 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(3 / 5 : ℝ)) → 0 ≤ E₁ →
    D ≤ h * (∑ p : aux_sym_4585 Φ β r × Fin N₂, aux_sym_2427.wt (auxDef_13411 (β := β) h η p.1) η r 0 (AuxNs5455.logDef_54 η)) * (eA * Real.log 2) +
      h * Fintype.card (aux_sym_4585 Φ β r × Fin N₂) * E₁ →
    0 ≤ ε → 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀) ≤ 1 / 2 →
    (2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀)) * sc.n * ((eA : ℝ) * Real.log 2) ^ 2 ≤ (sc.n : ℝ) ^ 2 →
    AuxStruct23 w sc h η (fun p : aux_sym_4585 Φ β r × Fin N₂ => auxDef_13411 (β := β) h η p.1) (fun _ => 2 ^ eA) D R o ε →
    Nonempty (AuxNs5455.sqrtCardDef_2 w sc h η r (Λ := Fin (AuxStruct21.aux_decl_913 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄))
      (fun α => AuxStruct21.auxDef_2240 η β r h₀ α.1) (fun s => h_step_2939 + (G' + 1) * s) (C * (E₁ + sc.n ^ 2)) sc.n
      (Θ ^ 100 * Real.sqrt (N₃ * N₄) * (o + sc.T ^ (-(9 / 10 : ℝ))))
      (2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀) + 3 * η)) := by
  obtain ⟨h_step_35748, h_step_40269, hS⟩ := log_sqrt_le_lem_88 hH
  obtain ⟨h_step_22002, h_step_2328, aux_sym_10572, aux_sym_8794, hR⟩ := log_sqrt_le_lem_90 hH
  obtain ⟨h_step_31684, h_step_12656, CC, -, hC⟩ := log_sqrt_le_lem_85 hH
  obtain ⟨h_step_17228, hF⟩ := aux_le_lem_7664 1
  refine ⟨h_step_35748 + h_step_22002 + h_step_31684 + h_step_17228, h_step_40269 + h_step_2328 + h_step_12656 + 1, 4 + 2 * aux_sym_10572, by linarith, fun ce hce => ?_⟩
  obtain ⟨cS, hS'⟩ := hS ce (by omega)
  obtain ⟨aux_sym_2847, hR'⟩ := hR ce (by omega)
  obtain ⟨aux_sym_6769, hC'⟩ := hC ce (by omega)
  obtain ⟨cF, hF'⟩ := hF ce (by omega)
  refine ⟨cS * 3 + aux_sym_2847 * 12 + aux_sym_6769 * 350 + cF + 602000 + ⌈aux_sym_10572⌉₊, ?_⟩
  intro B x h_step_41925 Θ w sc h η β r Φ _ _ _ k₀ h₀ N₂ N₃ N₄ eA h_step_2939 G' E₁ D R o ε hx hst hN hrn hN₂ h_step_37268 h_step_40497 aux_sym_5417
    hN₃ h_step_43300 h_step_31784 h_step_54898 h_step_15253 he h_step_55190 h_step_38040 he₀ h_step_12408 h_step_11209 hD0 h_step_22431 h_step_6475 ho h_step_20940 h_step_5674 hε0 hs hsn s0
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572).trans hst.aux_sym_4392.fld_2143
  have hΘ : (100 : ℝ) ≤ Θ := hst.step.ge
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_25833 : 0 < η := hst.fld_2681
  have h_step_52513 : η ≤ 1 / 10000 := hst.step.aux_sym_6187
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hst.step.fld_2754
  have aux_sym_7601 : Θ ^ 602000 ≤ sc.T := (pow_le_pow_right₀ h_step_36657 (by omega)).trans hst.step.pow_le
  have hcard : (Fintype.card (aux_sym_4585 Φ β r × Fin N₂) : ℝ) ≤ Θ := hst.step.names
  have h_step_6656 : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
  obtain ⟨-, -, h_step_6216, h_step_51151, h_step_40926, -⟩ := hF' hx (hst.mono hx (by omega) (by omega) le_rfl)
  have h_step_5984 : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have h_step_17450 : 1 ≤ Real.log (h * sc.T) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have h_step_4250 : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left h_step_5984 (Nat.cast_nonneg (α := ℝ) sc.n)
    linarith [hst.aux_sym_4386, hst.fld_583]
  have aux_sym_7077 : ((cS * 3 + aux_sym_2847 * 12 + aux_sym_6769 * 350 + cF + 602000 + ⌈aux_sym_10572⌉₊ : ℕ) : ℝ) ≤ sc.n := by
    have := hst.log_fld_44
    have h0 : (0 : ℝ) ≤ ((cS * 3 + aux_sym_2847 * 12 + aux_sym_6769 * 350 + cF + 602000 + ⌈aux_sym_10572⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
    exact (le_mul_of_one_le_right h0 h_step_17450).trans this
  have h_step_22380 : aux_sym_10572 ≤ Θ := by
    have h1 : aux_sym_10572 ≤ (⌈aux_sym_10572⌉₊ : ℝ) := Nat.le_ceil aux_sym_10572
    have h2 : (⌈aux_sym_10572⌉₊ : ℝ) ≤ ((cS * 3 + aux_sym_2847 * 12 + aux_sym_6769 * 350 + cF + 602000 + ⌈aux_sym_10572⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast (by omega : ⌈aux_sym_10572⌉₊ ≤ cS * 3 + aux_sym_2847 * 12 + aux_sym_6769 * 350 + cF + 602000 + ⌈aux_sym_10572⌉₊)
    linarith
  have : NeZero N₂ := ⟨by omega⟩
  have : NeZero (AuxStruct21.aux_decl_913 β r h₀) := ⟨by unfold AuxStruct21.aux_decl_913; positivity⟩
  have h_step_50248 : (1 : ℝ) ≤ N₃ := le_trans (one_le_pow₀ h_step_36657) hN₃
  have h_step_36167 : (1 : ℝ) ≤ N₄ := le_trans (one_le_pow₀ h_step_36657) h_step_31784
  have : NeZero N₃ := ⟨by intro h0; rw [h0] at h_step_50248; norm_num at h_step_50248⟩
  obtain ⟨h_step_6791, h_step_5272, h_step_38745, h_step_8059⟩ := AuxNs5028.sqrt_le_lem_13 hT hΘ aux_sym_7601 h_step_6475 ho h_step_50248 h_step_43300 h_step_36167
  have h_step_4330 : AuxNs3481 ce cS h_step_40269 B x h_step_41925 (Θ ^ 3) sc h η (2 ^ (h₀ + 1) * Fintype.card (aux_sym_4585 Φ β r × Fin N₂)) := by
    refine AuxNs3481.pow hx (by norm_num) ?_ (hst.mono hx (by omega) (by omega) le_rfl)
    push_cast
    have h2 : (2 : ℝ) ^ (h₀ + 1) ≤ 2 * Θ := by rw [pow_succ]; linarith
    calc (2 : ℝ) ^ (h₀ + 1) * (Fintype.card (aux_sym_4585 Φ β r × Fin N₂) : ℝ) ≤ (2 * Θ) * Θ :=
          mul_le_mul h2 hcard (Nat.cast_nonneg _) (by linarith)
      _ ≤ Θ * Θ * Θ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by linarith)
      _ = Θ ^ 3 := by ring
  have aux_sym_3785 : ε ≤ 1 / 2 := by
    have hs1 : (2 : ℝ) ^ h₀ * ε ≤ 1 / 2 := by
      have := Real.sqrt_nonneg ((sc.n : ℝ) / 2 ^ h₀)
      have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ h₀) h_step_25833.le
      have := mul_add ((2 : ℝ) ^ h₀) ε η
      linarith
    exact (le_mul_of_one_le_left hε0 h_step_6656).trans hs1
  have hU := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ sc.T) (1 / 1000 : ℝ)
  have h7 : 7 * sc.n ≤ eA := by omega
  obtain ⟨e', h_step_4642, h_step_43535, s1, -⟩ := hS' (P := fun p : aux_sym_4585 Φ β r × Fin N₂ => auxDef_13411 (β := β) h η p.1) (m := r)
    (U := sc.T ^ (1 / 1000 : ℝ) / 2) hx h_step_4330 (fun α => aux_lem_15050 hN α.1) hrn (by linarith) le_rfl h_step_12408
    (h_step_11209.trans (le_self_pow₀ h_step_36657 (by norm_num))) hD0
    (h_step_22431.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ h_step_36657 (by norm_num)) (by linarith))) h_step_6475
    (ho.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))) hε0 (by linarith) h_step_38040 h7 aux_sym_5417 s0
  obtain ⟨s1'⟩ := AuxNs5028.aux_nonempty_lem_38 hN s1
  have h_step_54203 : (e' : ℝ) ≤ eA := by exact_mod_cast h_step_4642
  have h_step_11568 : (eA : ℝ) ≤ e' + sc.n := by exact_mod_cast h_step_43535
  have aux_sym_7560 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h_step_42120 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_12348 := card_lem_70 (Φ := Φ) β r h₀ N₂
  have h_step_40464 : (Fintype.card ((Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) : ℝ) ≤ Θ ^ 2 := by
    rw [h_step_12348, sq]; exact mul_le_mul h_step_37268 hcard (Nat.cast_nonneg _) (by linarith)
  have aux_sym_5403 : AuxNs3481 ce aux_sym_2847 h_step_2328 B x h_step_41925 (Θ ^ 12) sc h η
      (Fintype.card ((Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1))) :=
    AuxNs3481.pow hx (by norm_num) (h_step_40464.trans (pow_le_pow_right₀ h_step_36657 (by norm_num)))
      (hst.mono hx (by omega) (by omega) le_rfl)
  have h_step_39816 : 2 ^ h₀ * (D + h) ≤ h * Θ ^ 12 := by
    calc (2 : ℝ) ^ h₀ * (D + h) ≤ Θ * (2 * h * Θ) :=
          mul_le_mul h_step_37268 (by have := mul_le_mul_of_nonneg_left h_step_36657 (by linarith : (0 : ℝ) ≤ h); linarith)
            (by linarith) (by linarith)
      _ = h * (2 * Θ ^ 2) := by ring
      _ ≤ h * Θ ^ 12 := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        calc 2 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = Θ ^ 3 := by ring
          _ ≤ Θ ^ 12 := pow_le_pow_right₀ h_step_36657 (by norm_num)
  have h_step_54339 : 0 ≤ Θ ^ 3 * o + sc.T ^ (-(9 / 10 : ℝ)) :=
    add_nonneg (mul_nonneg (by positivity) h_step_6475) (Real.rpow_nonneg (by linarith) _)
  have h_step_25947 : 0 ≤ 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀) :=
    add_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.sqrt_nonneg _)
  have h_step_4616 : ∀ α : (Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
      5 * sc.n ≤ h_step_2939 + (G' + 1) * (α.2 : ℕ) := fun α => he₀.trans (Nat.le_add_right _ _)
  have hfe : ∀ α : (Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
      h_step_2939 + (G' + 1) * (α.2 : ℕ) + 2 * sc.n ≤ e' := by
    intro α
    have := Nat.mul_le_mul_left (G' + 1) (Nat.lt_succ_iff.1 α.2.2)
    omega
  have h_step_8678 := mul_le_mul_of_nonneg_left aux_sym_7560.le (Nat.cast_nonneg (α := ℝ) sc.n)
  have h_step_52113 := mul_le_mul_of_nonneg_right h_step_11568 h_step_42120.le
  obtain ⟨s2⟩ := hR' (P := AuxNs5455.auxDef_4878 r fun t : Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂) => AuxStruct21.auxDef_2240 η β r h₀ t.1)
    (m := r) (f := fun α => h_step_2939 + (G' + 1) * (α.2 : ℕ)) N₃ hx aux_sym_5403 (by positivity) (le_of_eq (by ring))
    (mul_nonneg (by positivity) (by linarith)) h_step_39816 h_step_54339 h_step_6791 hrn
    ((mul_le_mul_of_nonneg_right h_step_54203 h_step_42120.le).trans h_step_38040) (by linarith) h_step_25947 hs
    (fun α => (AuxNs5028.aux_le_lem_805 hN α).1) h_step_4616 hfe
    (by calc (Θ ^ 12) ^ 25 = Θ ^ 300 := by ring
          _ ≤ _ := hN₃) h_step_5272 s1'
  have hwt := fun α : (Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1) => AuxNs5028.aux_le_lem_805 (h₀ := h₀) (N₂ := N₂) hN α
  set aux_sym_9497 : ℝ := ∑ α : (Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), aux_sym_2427.wt (AuxNs5455.auxDef_4878 r (fun t : Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂) => AuxStruct21.auxDef_2240 η β r h₀ t.1) α) η r 0 (AuxNs5455.logDef_54 η) with hWr
  set aux_sym_7879 : ℝ := ∑ α : (Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), aux_sym_2427.wt (AuxNs5455.auxDef_4878 r (fun t : Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂) => AuxStruct21.auxDef_2240 η β r h₀ t.1) α) η r 0 (AuxNs5455.logDef_54 η) * ((h_step_2939 + (G' + 1) * (α.2 : ℕ) : ℕ) : ℝ)
    with h_step_40416
  have hsum : ∑ α : (Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), aux_sym_2427.wt (AuxNs5455.auxDef_4878 r (fun t : Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂) => AuxStruct21.auxDef_2240 η β r h₀ t.1) α) η r 0 (AuxNs5455.logDef_54 η) *
      ((e' : ℝ) - ((h_step_2939 + (G' + 1) * (α.2 : ℕ) : ℕ) : ℝ)) = e' * aux_sym_9497 - aux_sym_7879 := by
    rw [hWr, h_step_40416, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  have h_step_17304 : (1 : ℝ) ≤ Fintype.card (aux_sym_4585 Φ β r × Fin N₂) := by exact_mod_cast Fintype.card_pos
  have h_step_46192 : 0 ≤ aux_sym_9497 := Finset.sum_nonneg fun α _ => (hwt α).2.1
  have h_step_40911 : aux_sym_9497 ≤ r * (2 ^ h₀ * Fintype.card (aux_sym_4585 Φ β r × Fin N₂)) := by
    rw [← h_step_12348, hWr]
    calc _ ≤ ∑ _α : (Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), (r : ℝ) := Finset.sum_le_sum fun α _ => (hwt α).2.2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_step_7338 : aux_sym_7879 ≤ e' * aux_sym_9497 := by
    rw [h_step_40416, hWr, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [mul_comm (e' : ℝ)]
    have hle : h_step_2939 + (G' + 1) * (α.2 : ℕ) ≤ e' := by have := hfe α; omega
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (hwt α).2.1
  have hW := AuxNs5028.card_sum_le_lem_6 (Φ := Φ) (h₀ := h₀) (N₂ := N₂) hN
  obtain ⟨aux_sym_8433, h_step_41568⟩ := AuxNs5028.log_le_lem_611 (h := h) (n := sc.n) (r := r) (eA := eA) (e' := e') (H := 2 ^ h₀)
    (M₀ := Fintype.card (aux_sym_4585 Φ β r × Fin N₂)) (N₃ := N₃) (aux_sym_9497 := aux_sym_9497) (aux_sym_7879 := aux_sym_7879) (E₁ := E₁) (D := D)
    (ε₁ := 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀)) (C₂ := aux_sym_10572) (Θ := Θ)
    h_step_23650 hn2 (Nat.cast_nonneg _) (by exact_mod_cast hrn) h_step_20940 h_step_50248 h_step_17304 h_step_6656 (by linarith) (by linarith) h_step_54203
    (Nat.cast_nonneg _) h_step_25947 hsn h_step_5674 hW h_step_40497 h_step_46192 h_step_40911 h_step_7338 hΘ h_step_22431 h_step_37268 hcard h_step_43300 h_step_4250 h_step_22380
  rw [← h_step_12348, ← hsum] at h_step_41568 aux_sym_8433
  obtain ⟨s2', -⟩ := AuxStruct23.mono (le_max_left _ (0 : ℝ)) le_rfl le_rfl le_rfl s2
  have h_step_36236 : (Fintype.card (((Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) : ℝ) ≤ Θ ^ 350 := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    calc _ ≤ Θ ^ 2 * Θ ^ 301 := mul_le_mul h_step_40464 h_step_43300 (Nat.cast_nonneg _) (by positivity)
      _ = Θ ^ 303 := by ring
      _ ≤ Θ ^ 350 := pow_le_pow_right₀ h_step_36657 (by norm_num)
  have h_step_11631 : AuxNs3481 ce aux_sym_6769 h_step_12656 B x h_step_41925 (Θ ^ 350) sc h η (Fintype.card (((Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃)) :=
    AuxNs3481.pow hx (by norm_num) h_step_36236 (hst.mono hx (by omega) (by omega) le_rfl)
  have hsq : Real.sqrt N₃ ≤ Θ ^ 151 := by
    rw [show Θ ^ 151 = Real.sqrt ((Θ ^ 151) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt (h_step_43300.trans ?_)
    rw [← pow_mul]; exact pow_le_pow_right₀ h_step_36657 (by norm_num)
  have h_step_2433 : (Θ ^ 12) ^ 13 * Real.sqrt N₃ ≤ Θ ^ 350 := by
    calc _ ≤ (Θ ^ 12) ^ 13 * Θ ^ 151 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = Θ ^ 307 := by ring
      _ ≤ Θ ^ 350 := pow_le_pow_right₀ h_step_36657 (by norm_num)
  have hfA : ∀ p : ((Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃, ((h_step_2939 + (G' + 1) * (p.1.2 : ℕ) : ℕ) : ℝ) * Real.log 2 ≤ h_step_41925 := fun p => by
    have hle : h_step_2939 + (G' + 1) * (p.1.2 : ℕ) ≤ eA := by have := hfe p.1; omega
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) h_step_42120.le).trans h_step_38040
  have h_step_41221 : 0 ≤ N₃ * (h * aux_sym_7879 * Real.log 2 + h * (Fintype.card ((Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) : ℝ) *
      (E₁ + (3 + 2 * aux_sym_10572) * sc.n ^ 2)) := by
    have h_step_2777 : 0 ≤ aux_sym_7879 := Finset.sum_nonneg fun α _ => mul_nonneg (hwt α).2.1 (Nat.cast_nonneg _)
    have hK0 : 0 ≤ (3 + 2 * aux_sym_10572) * (sc.n : ℝ) ^ 2 := mul_nonneg (by linarith) (by positivity)
    exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg (mul_nonneg (by linarith) h_step_2777) h_step_42120.le)
      (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by linarith)))
  obtain ⟨aux_sym_7098⟩ := hC' (P := fun p : ((Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃ => AuxNs5455.auxDef_4878 r (fun t : Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂) => AuxStruct21.auxDef_2240 η β r h₀ t.1) p.1) (m := r)
    (f := fun p : ((Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃ => h_step_2939 + (G' + 1) * (p.1.2 : ℕ)) N₄ hx h_step_11631 (by positivity) h_step_2433
    (le_max_right _ _) (max_le h_step_41568 (by positivity))
    (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) h_step_54339) (Real.rpow_nonneg (by linarith) _)) h_step_38745 hrn hfA
    (by linarith) (by linarith) (fun p => (hwt p.1).1) (fun p => h_step_4616 p.1)
    (by calc (Θ ^ 350) ^ 2 = Θ ^ 700 := by ring
          _ ≤ _ := h_step_31784) h_step_54898 h_step_15253 s2'
  obtain ⟨aux_sym_9858⟩ := AuxNs5028.card_nonempty_lem (fun s => h_step_2939 + (G' + 1) * s) aux_sym_7098
  refine ⟨(AuxStruct23.mono ?_ ?_ ?_ ?_ aux_sym_9858).choose⟩
  · have hS : ∑ α : (Fin (AuxStruct21.aux_decl_913 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1), aux_sym_2427.wt (AuxNs5455.auxDef_4878 r (fun t : Fin (AuxStruct21.aux_decl_913 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => AuxStruct21.auxDef_2240 η β r h₀ t.1) α) η r 0 (AuxNs5455.logDef_54 η) *
        ((h_step_2939 + (G' + 1) * (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 = N₃ * N₄ * aux_sym_7879 * Real.log 2 := by
      rw [← Finset.sum_mul, h_step_40416]
      congr 1
      exact AuxNs5028.card_sum_lem_10 (fun s => h_step_2939 + (G' + 1) * s)
    have h_step_30116 : (1 : ℝ) ≤ Fintype.card ((Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) := by
      rw [h_step_12348]; exact one_le_mul_of_one_le_of_one_le h_step_6656 h_step_17304
    have hc3 : (Fintype.card (((Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) : ℝ) = Fintype.card ((Fin (AuxStruct21.aux_decl_913 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) * N₃ := by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    simp only [AuxNs5455.logCardSumDef_2]
    rw [hS, card_lem_23 β r h₀ N₂ N₃ N₄, hc3]
    refine (aux_le_lem_3680 (h := h) (aux_sym_7879 := aux_sym_7879) (K := 3 + 2 * aux_sym_10572) (L := Real.log 2) (by linarith) h_step_50248 h_step_36167 h_step_30116 (by linarith) h_step_20940 hn2
      ?_).trans (le_of_eq ?_)
    · exact max_le aux_sym_8433 h_step_41221
    · ring
  · rw [card_lem_23 β r h₀ N₂ N₃ N₄]
  · exact h_step_8059
  · exact le_of_eq (by ring)

end aux_sym_10207.AuxNs200.AuxNs1625

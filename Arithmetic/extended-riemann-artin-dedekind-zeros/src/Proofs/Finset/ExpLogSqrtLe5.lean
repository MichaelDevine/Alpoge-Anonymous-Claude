module
public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Topology.FilterExpLogLe3
public import Proofs.General.LogSqrtNnrealLe6
public import Proofs.Topology.FilterLogSqrtEq
public import Proofs.General.AuxLemmas1411
public import Proofs.Finset.ExpNnrealFinsetEq3
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.Measure.MeasureZmodDist44
public import Proofs.Finset.ExpLogNnrealEq5
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.General.ExpLogSqrtLe10

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1498

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs259.AuxNs1498.ExpLogNs21

open Classical

set_option maxHeartbeats 800000 in
theorem log_sqrt_le_lem_45 (hH : expNnrealDef_4) (hT : aux_sym_10207.AuxNs77.zmodExpLogDef_2) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
    ∀ A : ℝ, 0 ≤ A → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m r : ℕ) (G : Type) [Fintype G] [DecidableEq G]
      (κ : ℕ) (g : G × Fin κ → ℤ → ℕ) (ε₁ : ℝ) (side eq e₁ : ℕ) (D R o ε U δ X : ℝ),
    AuxNs4777.LogStruct9 ce c B x sc h → 1 ≤ x → LogStruct c Θ sc h η (Fintype.card (G × Fin κ)) →
    c * Real.log (h * sc.T) ≤ sc.n / 100 → C ≤ Θ →
    1 ≤ r → r ≤ m → (m : ℝ) ≤ sc.n → expDef_21 η m g → Nonempty G →
    0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ → κ = ⌈ε₁⁻¹ ^ 2⌉₊ →
    side ≤ eq + 4 * sc.n → (2 : ℝ) ^ eq * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ 2 ^ side → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ eq →
    (2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * sc.T ^ (2 * c) ≤ 2 ^ eq →
    (C / ε₁) ^ (2 * r) * sc.T ^ c ≤ 2 ^ e₁ → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ 2 ^ e₁ →
    1 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * sc.T → 0 ≤ X →
    D ≤ h * (∑ α, aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (g α)) η m 0 (logDef_54 η)) * (side * Real.log 2) +
      h * Fintype.card (G × Fin κ) * X →
    0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ ε → ε ≤ 1 → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    AuxStruct309 w sc h η (G × Fin κ) g (2 ^ side) D R o ε (3 * sc.n * Real.log sc.Y) U δ →
    Nonempty (SqrtNnrealCardStruct w sc h η ((G × Fin κ) × Fin (r + 1)) (2 ^ eq) (2 ^ e₁)
      (fun α => nnrealDef_104 r (g α.1) α.2) (fun α => logNnrealDef_4 r η ⌊Real.log ε₁ / η⌋ α.2) (1 / 2) (1 / 2)
      (h * (∑ α : (G × Fin κ) × Fin (r + 1), aux_sym_2427.wt (nnrealDef_104 r (g α.1) α.2) η m 0 (logDef_54 η)) *
          (eq * Real.log 2) +
        C * h * Fintype.card ((G × Fin κ) × Fin (r + 1)) * (X + sc.n ^ 2))
      (Θ ^ C) (C * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ)))
      (C * Real.sqrt ((m + 1) * Fintype.card ((G × Fin κ) × Fin (r + 1))))
      (C * ε + C * r ^ 2 * o + Θ ^ (-A)) (3 * sc.n * Real.log sc.Y) (U - C * sc.n - c * Real.log sc.T)
      (C * δ + C * r ^ 2 * o + Θ ^ (-A)) (C * r ^ 3 * Real.sqrt ε₁ + C * r ^ 2 * o + aux_sym_7357.aux_decl_302 sc 9)
      (sc.T ^ (1 / 1000 : ℝ)) 100 (C / sc.T)) := by
  obtain ⟨h_step_53793, C₂, h_step_2099, hK2⟩ := log_lem_4 hH
  obtain ⟨h_step_40920, h_step_2971⟩ := log_sqrt_le_lem_17 hH hT
  obtain ⟨h_step_37877, aux_sym_2065⟩ := log_card_le_lem_25 hH hT
  refine ⟨max h_step_53793 (max h_step_40920 h_step_37877), fun ce hce => ?_⟩
  have h_step_49000 : h_step_53793 ≤ ce := le_trans (le_max_left _ _) hce
  have h_step_18456 : h_step_40920 ≤ ce := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce
  have h_step_44281 : h_step_37877 ≤ ce := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce
  obtain ⟨c₂, h_step_21931⟩ := hK2 ce h_step_49000
  obtain ⟨C₃, h_step_41343, h_step_41916⟩ := h_step_2971 ce h_step_18456
  obtain ⟨C₄, h_step_17837, c₄, h_step_19542⟩ := aux_sym_2065 ce h_step_44281
  obtain ⟨C', h_step_8548, h_step_13796, h_step_65⟩ : ∃ C' : ℝ, C₂ ≤ C' ∧ C₃ ≤ C' ∧ C₄ ≤ C' :=
    ⟨max C₂ (max C₃ C₄), le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have h_step_17917 : 1 ≤ C' := le_trans h_step_2099 h_step_8548
  refine ⟨3 * C' + 8, by linarith, fun C hC A hA => ?_⟩
  obtain ⟨c₃, h_step_5124⟩ := h_step_41916 A
  refine ⟨8 * (c₂ + c₃ + c₄), fun c hc => ?_⟩
  intro Θ B x w sc h η m r G _ _ κ g ε₁ side eq e₁ D R o ε U δ X hSE hx hSt aux_sym_7077 h_step_36125 hr hrm hmn hg hG hε₁ h_step_38845
    h_step_10110 hκ h_step_51285 aux_sym_5406 h_step_51133 hq' h_step_25148 hq₁ h_step_24518 hR1 h_step_11209 hD0 h_step_24382 hX h_step_19628 h_step_6475 ho hε0 aux_sym_3785 hδ aux_sym_8118 aux_sym_3777 S
  have hΘ : 100 ≤ Θ := hSt.ge
  have h_step_23845 : 0 ≤ Θ := by linarith
  have h_step_36657 : 1 ≤ Θ := by linarith
  have aux_sym_9572 : 1 ≤ sc.T := le_trans (one_le_pow₀ h_step_36657) hSt.pow_le
  have h_step_23650 : 1 ≤ h := le_trans (one_le_pow₀ aux_sym_9572) hSE.fld_2143
  have hη := hSt.aux_sym_10092
  have aux_sym_600 := hSt.aux_sym_6187
  have h_step_36435 : sc.T ≤ h * sc.T := le_mul_of_one_le_left (by linarith) h_step_23650
  have h_step_31917 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_8625 : Real.log sc.T ≤ Θ := le_trans (Real.log_le_log (by linarith) h_step_36435) hSt.hT
  have h_step_18868 : 0 < κ := by rw [hκ]; exact Nat.ceil_pos.mpr (pow_pos (inv_pos.mpr hε₁) 2)
  haveI aux_sym_8036 : Nonempty (G × Fin κ) := by obtain ⟨aux_sym_6713⟩ := hG; exact ⟨(aux_sym_6713, ⟨0, h_step_18868⟩)⟩
  have h_step_49735 : (1 : ℝ) ≤ Fintype.card (G × Fin κ) := by exact_mod_cast Fintype.card_pos
  have h_step_19819 : (Fintype.card (G × Fin κ) : ℝ) ≤ Θ := hSt.names
  have hcard : Fintype.card ((G × Fin κ) × Fin (r + 1)) = Fintype.card (G × Fin κ) * (r + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrn : (r : ℝ) ≤ sc.n := le_trans (by exact_mod_cast hrm) hmn
  have h_step_11388 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_step_33162 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h_step_24549 : (3 : ℝ) ^ r ≤ 2 ^ side := by
    have a1 : (1 : ℝ) ≤ 2 ^ eq := one_le_pow₀ (by norm_num)
    have a3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
    have aux_sym_6438 : (0 : ℝ) ≤ 3 ^ r := by positivity
    calc (3 : ℝ) ^ r ≤ 2 ^ eq * 3 ^ r := le_mul_of_one_le_left aux_sym_6438 a1
      _ ≤ 2 ^ eq * 3 ^ r * (r + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
      _ ≤ 2 ^ eq * 3 ^ r * (r + 1) * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) a3
      _ ≤ 2 ^ side := aux_sym_5406
  have h_step_17757 : 1 ≤ Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by norm_num))
  have h_step_8765 : (r : ℝ) ≤ Θ := by
    have a := Real.log_le_log (by positivity) h_step_24549
    rw [Real.log_pow, Real.log_pow] at a
    have b : (r : ℝ) * 1 ≤ r * Real.log 3 := mul_le_mul_of_nonneg_left h_step_17757 (Nat.cast_nonneg r)
    linarith
  have h_step_49864 : C' ≤ Θ := by linarith
  have h_step_13896 : Θ ≤ C' * Θ ^ 7 := by
    have a : Θ ≤ Θ ^ 7 := by
      calc Θ = Θ ^ 1 := (pow_one _).symm
        _ ≤ Θ ^ 7 := pow_le_pow_right₀ h_step_36657 (by norm_num)
    have b : Θ ^ 7 ≤ C' * Θ ^ 7 := le_mul_of_one_le_left (by positivity) h_step_17917
    linarith
  have h_step_38585 : 0 ≤ C' * Θ ^ 7 := by linarith
  have h_step_4625 : C' * Θ ^ 7 ≤ Θ ^ 8 := by
    calc C' * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right h_step_49864 (by positivity)
      _ = Θ ^ 8 := by ring
  have hN2 : ((Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
    rw [hcard]; push_cast
    have a : (Fintype.card (G × Fin κ) : ℝ) * ((r : ℝ) + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul h_step_19819 (by linarith) (by positivity) h_step_23845
    have b : Θ ≤ Θ ^ 2 := le_self_pow₀ h_step_36657 (by norm_num)
    linarith only [a, b]
  have h_step_49494 : ∀ c' : ℕ, 8 * c' ≤ c →
      LogStruct c' (C' * Θ ^ 7) sc h η (Fintype.card ((G × Fin κ) × Fin (r + 1))) := by
    intro c' hc'
    refine ⟨by linarith, ?_, ?_, by linarith [hSt.eta], by linarith [hSt.aux_sym_4386], by linarith [hSt.hT], hη, aux_sym_600,
      hSt.fld_2754⟩
    · calc (C' * Θ ^ 7) ^ c' ≤ (Θ ^ 8) ^ c' := pow_le_pow_left₀ h_step_38585 h_step_4625 c'
        _ = Θ ^ (8 * c') := by rw [← pow_mul]
        _ ≤ Θ ^ c := pow_le_pow_right₀ h_step_36657 hc'
        _ ≤ sc.T := hSt.pow_le
    · have a : Θ ^ 3 ≤ Θ ^ 7 := pow_le_pow_right₀ h_step_36657 (by norm_num)
      have b : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
        calc 2 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Θ)
          _ = Θ ^ 3 := by ring
      have d : Θ ^ 7 ≤ C' * Θ ^ 7 := le_mul_of_one_le_left (by positivity) h_step_17917
      linarith
  have h_step_17437 : ∀ c' : ℕ, c' ≤ c → AuxNs4777.LogStruct9 ce c' B x sc h := fun c' hc' => AuxNs200.AuxStruct21.aux_lem_30996 hx hc' hSE
  have hP0 : 0 ≤ 2 / 5 * h * C' * Θ ^ 6 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (pow_nonneg h_step_23845 6)
  obtain ⟨aux_sym_491, h_step_32113, h_step_23884⟩ : ∃ aux_sym_491 : ℕ, 2 / 5 * h * C' * Θ ^ 6 ≤ aux_sym_491 ∧ (aux_sym_491 : ℝ) ≤ 2 / 5 * h * C' * Θ ^ 6 + 1 :=
    ⟨⌈2 / 5 * h * C' * Θ ^ 6⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one hP0).le⟩
  have h_step_49658 : 0 ≤ Real.log ((2 ^ side : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_two_pow)
  have h_step_1889 : Real.log ((2 ^ side : ℕ) : ℝ) ≤ Θ := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]; rw [Real.log_pow]; exact h_step_51133
  have hlq : Real.log ((2 ^ side : ℕ) : ℝ) ≤ C' * Θ ^ 7 := le_trans h_step_1889 h_step_13896
  have hrc : ∀ aux_sym_1212 : ℝ, 1 ≤ aux_sym_1212 → aux_sym_1212 ≤ C' →
      aux_sym_1212 * r ^ 2 * (R + Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1)) * Real.log ((2 ^ side : ℕ) : ℝ)) *
          Real.log sc.T) * (2 / 5 * h) ≤ aux_sym_491 ∧ (aux_sym_491 : ℝ) ≤ 2 / 5 * h * (C' * Θ ^ 7) ^ aux_sym_1212 := fun aux_sym_1212 h1 h2 =>
    sqrt_le_lem_96 h1 h2 hΘ h_step_23650 (Nat.cast_nonneg r) h_step_8765 (by linarith) h_step_11209 (Nat.cast_nonneg _) hN2 h_step_49658 h_step_1889 h_step_31917
      h_step_8625 h_step_32113 h_step_23884
  have aux_sym_5010 : ((2 ^ eq : ℕ) : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ ((2 ^ side : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]; exact aux_sym_5406
  have hUT : U ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    linarith
  have hc₂ : c₂ ≤ c := by omega
  have hc₃ : c₃ ≤ c := by omega
  have hc₄ : c₄ ≤ c := by omega
  have h_step_18305 : ∀ c' : ℕ, c' ≤ c → (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := fun c' hc' =>
    pow_le_pow_right₀ (le_trans aux_sym_9572 h_step_36435) hc'
  obtain ⟨h_step_20479, -, h_step_48890, h_step_13354⟩ := h_step_21931 (C' * Θ ^ 7) B x w sc h η m r (G × Fin κ) g (2 ^ side) (2 ^ eq) aux_sym_491 D R o ε
    U δ (h_step_17437 c₂ hc₂) (h_step_49494 c₂ (by omega)) hr hrm hmn hg aux_sym_5010 hlq (hrc C₂ h_step_2099 h_step_8548).1 (hrc C₂ h_step_2099 h_step_8548).2 hD0
    h_step_24382 hR1 aux_sym_8036 h_step_6475 ho hδ hUT S
  have h_step_5028 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₃ ≤ ((2 ^ eq : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rcases le_or_gt 0 (sc.Y ^ (3 * sc.n)) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left (h_step_18305 c₃ hc₃) hY) hq'
    · have : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₃ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) _)
      linarith [pow_pos (by norm_num : (0 : ℝ) < 2) eq]
  obtain ⟨h_step_34193, h_step_35164⟩ := h_step_5124 (C' * Θ ^ 7) B x w sc h η m r (G × Fin κ) g (2 ^ side) (2 ^ eq) aux_sym_491 D R o ε U δ
    (h_step_17437 c₃ hc₃) (h_step_49494 c₃ (by omega)) hr hrm hmn hg hη aux_sym_600 aux_sym_5010 hlq h_step_5028 (hrc C₃ h_step_41343 h_step_13796).1
    (hrc C₃ h_step_41343 h_step_13796).2 hε0 aux_sym_3785 hD0 h_step_24382 hR1 aux_sym_8036 h_step_6475 ho hδ aux_sym_8118 aux_sym_3777 S
  have aux_sym_8179 : C₄ ≤ C := by linarith
  have h_step_27920 : (1 : ℝ) ≤ ((κ * r : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h_step_51122 : ((2 ^ e₁ : ℕ) : ℝ) * C₄ ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C₄) * sc.T ^ (2 * c₄) ≤
      ((2 ^ eq : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    have a1 : C₄ ^ (2 * r) ≤ C ^ (2 * r) := pow_le_pow_left₀ (by linarith) aux_sym_8179 _
    have a2 : ((κ * r : ℕ) : ℝ) ^ (2 * C₄) ≤ ((κ * r : ℕ) : ℝ) ^ (2 * C) :=
      Real.rpow_le_rpow_of_exponent_le h_step_27920 (by linarith)
    have a3 : sc.T ^ (2 * c₄) ≤ sc.T ^ (2 * c) := pow_le_pow_right₀ aux_sym_9572 (by omega)
    refine le_trans ?_ h_step_25148
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left a1 (by positivity)) a2
      (Real.rpow_nonneg (by linarith) _) (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))) a3
      (by positivity) ?_
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) _)) (Real.rpow_nonneg (by linarith) _)
  have h_step_2035 : (C₄ / ε₁) ^ (2 * r) * sc.T ^ c₄ ≤ ((2 ^ e₁ : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    have a1 : (C₄ / ε₁) ^ (2 * r) ≤ (C / ε₁) ^ (2 * r) :=
      pow_le_pow_left₀ (div_nonneg (by linarith) hε₁.le) (div_le_div_of_nonneg_right aux_sym_8179 hε₁.le) _
    refine le_trans (mul_le_mul a1 (pow_le_pow_right₀ aux_sym_9572 hc₄) (by positivity) ?_) hq₁
    exact pow_nonneg (div_nonneg (by linarith) hε₁.le) _
  have h_step_54227 : sc.Y ^ sc.n * (h * sc.T) ^ c₄ ≤ ((2 ^ e₁ : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left (h_step_18305 c₄ hc₄) hY) h_step_24518
    · have : sc.Y ^ sc.n * (h * sc.T) ^ c₄ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) _)
      linarith [pow_pos (by norm_num : (0 : ℝ) < 2) e₁]
  have h_step_47112 := h_step_19542 (C' * Θ ^ 7) B x w sc h η m r G κ g ε₁ (2 ^ side) (2 ^ eq) (2 ^ e₁) aux_sym_491 D R o ε U δ
    (h_step_17437 c₄ hc₄) (h_step_49494 c₄ (by omega)) hr hrm hmn hg hη aux_sym_600 hG hε₁ h_step_38845 (le_trans h_step_10110 h_step_13896) hκ aux_sym_5010 hlq h_step_51122
    h_step_2035 h_step_54227 (hrc C₄ h_step_17837 h_step_65).1 (hrc C₄ h_step_17837 h_step_65).2 hD0 h_step_24382 hR1 h_step_6475 ho hδ hUT S
  have h_step_27843 : aux_sym_1607 S.st.y ≤ (ε + Real.sqrt (m + 1)) * Real.sqrt (Fintype.card (G × Fin κ)) :=
    sqrt_card_le_lem_9 hη (by linarith) aux_sym_9572 hg hε0 S
  have h_step_12390 : 0 ≤ aux_sym_1607 S.st.y := by
    unfold aux_sym_1607
    split_ifs
    · exact dist_nonneg
    · exact le_refl 0
  have h_step_28641 : (C' * Θ ^ 7) ^ (-A) ≤ Θ ^ (-A) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) h_step_13896 (by linarith)
  have h_step_27875 : 0 ≤ Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1))) := Real.sqrt_nonneg _
  have hro : 0 ≤ (r : ℝ) ^ 2 * o := mul_nonneg (by positivity) h_step_6475
  have aux_sym_2752 : C₂ ≤ C := by linarith
  have aux_sym_2909 : C₃ ≤ C := by linarith
  refine ⟨⟨nnrealDef_174 r S.st.y (2 ^ eq) (Real.toNNReal (2 / 5 * h)) aux_sym_491, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine aux_lem_32701 h_step_20479 ?_ ?_ ?_
    · have a1 : (aux_sym_491 : ℝ) / (2 / 5 * h) ≤ C' * Θ ^ 6 + 5 / 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have a2 : C' * Θ ^ 6 ≤ Θ ^ 7 := by
        calc C' * Θ ^ 6 ≤ Θ * Θ ^ 6 := mul_le_mul_of_nonneg_right h_step_49864 (by positivity)
          _ = Θ ^ 7 := by ring
      have a3 : Θ ^ 7 + 5 ≤ Θ ^ 8 := by
        have aux_sym_8407 : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
        have aux_sym_6691 : 1 ≤ Θ ^ 7 := one_le_pow₀ h_step_36657
        have aux_sym_5404 : Θ ^ 8 = Θ * Θ ^ 7 := by ring
        linarith
      have aux_sym_6438 : Θ ^ 8 ≤ Θ ^ C := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le h_step_36657 (by push_cast; linarith)
      linarith
    · have h_step_30850 : 0 ≤ ∑ α : G × Fin κ, aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (g α)) η m 0 (logDef_54 η) :=
        Finset.sum_nonneg fun α _ => aux_le_lem_7761 _ hη.le _ _ _
      have h_step_40416 : (∑ α : (G × Fin κ) × Fin (r + 1), aux_sym_2427.wt (nnrealDef_104 r (g α.1) α.2) η m 0 (logDef_54 η)) =
          ((r : ℝ) + 1) / 2 * ∑ α : G × Fin κ, aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (g α)) η m 0 (logDef_54 η) := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => sum_eq_lem_294 η m r hr (g α) (hg.1 α) 0 (logDef_54 η)
      have hW : ∑ α : G × Fin κ, aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (g α)) η m 0 (logDef_54 η) ≤
          (Fintype.card (G × Fin κ) : ℝ) * sc.n := by
        have hk : (0 : ℤ) ≤ logDef_54 η := Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
        have e1 := exp_le_lem_33 hη aux_sym_600
        calc ∑ α : G × Fin κ, aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (g α)) η m 0 (logDef_54 η) ≤ ∑ _α : G × Fin κ, (sc.n : ℝ) := by
              refine Finset.sum_le_sum fun α _ => ?_
              have a := exp_le_lem_275 (aux_sym_2427.aux_decl_583 (g α))
                (fun j k => by unfold aux_sym_2427.aux_decl_583; split_ifs <;> simp) hη.le m hk
              have b := mul_le_mul_of_nonneg_left
                (by linarith : Real.exp (((logDef_54 η : ℤ) : ℝ) * η) - 1 ≤ 1) (Nat.cast_nonneg (α := ℝ) m)
              linarith
          _ = (Fintype.card (G × Fin κ) : ℝ) * sc.n := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hs : side * Real.log 2 ≤ eq * Real.log 2 + 4 * sc.n * Real.log 2 := by
        have a : (side : ℝ) ≤ eq + 4 * sc.n := by exact_mod_cast h_step_51285
        have b := mul_le_mul_of_nonneg_right a h_step_11388
        linarith
      have htc : sc.T ^ c₂ ≤ h := le_trans (pow_le_pow_right₀ aux_sym_9572 hc₂) hSE.fld_2143
      have aux_sym_8602 : 0 ≤ h := by linarith
      have h_step_35402 : 0 ≤ C₂ := by linarith
      have h_step_56188 : C₂ + 3 ≤ C := by linarith
      have H := le_of_sqrt_lem_5 aux_sym_8602 h_step_30850 h_step_40416 hW h_step_19628 hs h_step_11388 h_step_33162 hX hr hrn (Nat.cast_nonneg m) hmn h_step_49735
        hε0 aux_sym_3785 h_step_12390 h_step_27843 h_step_35402 h_step_56188 htc
      refine le_trans H (le_of_eq ?_)
      rw [hcard]; push_cast; ring
    · have := mul_le_mul_of_nonneg_right aux_sym_2752 hro
      linarith
  · have a1 := sqrt_le_lem_83 (Nat.cast_nonneg m) h_step_49735 aux_sym_3785 h_step_27843
    have e2 : Real.sqrt ((m + 1) * (Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℝ)) =
        Real.sqrt (m + 1) * (Real.sqrt (Fintype.card (G × Fin κ)) * Real.sqrt ((r : ℝ) + 1)) := by
      rw [hcard]; push_cast
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    rw [e2]
    have hsr : Real.sqrt (r : ℝ) ≤ Real.sqrt ((r : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have aux_sym_8407 : Real.sqrt (r : ℝ) * (aux_sym_1607 S.st.y + 1) ≤
        Real.sqrt ((r : ℝ) + 1) * (3 * Real.sqrt ((m : ℝ) + 1) * Real.sqrt (Fintype.card (G × Fin κ))) :=
      mul_le_mul hsr a1 (by linarith) (Real.sqrt_nonneg _)
    have aux_sym_6691 := mul_le_mul_of_nonneg_left aux_sym_8407 (by linarith : (0 : ℝ) ≤ C₂)
    have aux_sym_5404 : 0 ≤ Real.sqrt ((m : ℝ) + 1) * (Real.sqrt (Fintype.card (G × Fin κ)) * Real.sqrt ((r : ℝ) + 1)) := by
      positivity
    have aux_sym_9087 := mul_le_mul_of_nonneg_right (by linarith : 3 * C₂ ≤ C) aux_sym_5404
    linarith
  · obtain ⟨ζ, hζ, hn⟩ := h_step_34193
    refine ⟨ζ, hζ, fun aux_sym_3415 h_step_33655 => le_trans (hn aux_sym_3415 h_step_33655) ?_⟩
    have c1 : C₃ * ε ≤ C * ε := mul_le_mul_of_nonneg_right aux_sym_2909 hε0
    have c2 := mul_le_mul_of_nonneg_right aux_sym_2909 hro
    exact mul_le_mul_of_nonneg_right (by linarith) h_step_27875
  · refine aux_sym_5838.of_nnreal_lem_6 ?_ ?_ h_step_35164
    · have a : C₃ * (sc.n : ℝ) ≤ C * sc.n := mul_le_mul_of_nonneg_right aux_sym_2909 (Nat.cast_nonneg _)
      have b : (c₃ : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc₃) h_step_31917
      linarith
    · have a : C₃ * δ ≤ C * δ := mul_le_mul_of_nonneg_right aux_sym_2909 hδ
      have b := mul_le_mul_of_nonneg_right aux_sym_2909 hro
      linarith
  · intro ζ₁ hζ₁
    refine aux_lem_29511 (h_step_47112 ζ₁ hζ₁) (mul_le_mul_of_nonneg_right ?_ h_step_27875)
    have d1 := mul_le_mul_of_nonneg_right aux_sym_8179 (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 3 * Real.sqrt ε₁)
    have d2 := mul_le_mul_of_nonneg_right aux_sym_8179 hro
    linarith
  · exact aux_lem_4921 h_step_13354 le_rfl (div_le_div_of_nonneg_right aux_sym_2752 (by linarith))

end aux_sym_10207.AuxNs259.AuxNs1498

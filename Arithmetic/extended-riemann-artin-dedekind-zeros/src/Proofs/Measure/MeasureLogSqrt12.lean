module

public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureZmodEventuallyEq4
public import Proofs.Measure.MeasureDistLogLe
public import Proofs.Measure.MeasureLogSqrtEq
public import Proofs.Measure.MeasureZmodNnreal17

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs6849.MeasureLogNs5

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

theorem aux_lem_25685 : AuxNs3795.logSqrtSumDef := by
  obtain ⟨aux_sym_1123, hK⟩ := AuxNs3270.log_sqrt_le_lem_24
  refine ⟨max aux_sym_1123 4000, 2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc aux_sym_3342 Q q₁ aux_sym_4692 _ _ _ _ hN hR h_step_31429 h_step_26404 h_step_17558 hY h_step_53032 h_step_52157 _h₁ _h₂
    _h₃ h_step_17448 J v B' Z h_step_10233
  have aux_sym_9897 : aux_sym_7357.auxDef_12108 sc := hR.env.aux_sym_4140
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_18935 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := by unfold aux_sym_7357.aux_decl_302; exact Real.rpow_nonneg aux_sym_4786.le _
  have hn : 0 ≤ aux_sym_2804 ((aux_sym_9018 (some (auxDef_8627 v)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)).Y
      (fun o => zmodDef_292 (B' o) (Z o))) := dist_nonneg
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  ·
    have hW : IsEmpty (aux_sym_4585 Φ β r) := by unfold aux_sym_4585; infer_instance
    have hsum : (∑ x : aux_sym_4585 Φ β r, integralNnrealFinsetDef sc.n ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η)
        ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η)) = 0 := by
      rw [Finset.univ_eq_empty, Finset.sum_empty]
    rw [hsum, Real.sqrt_zero]
    linarith
  have h_step_26114 : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.aux_sym_2731
  have h_step_29463 : Real.log aux_sym_3342 ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_52157.trans hR.fld_2164
  have h_step_17208 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · have h_step_23329 : sc.T ≤ sc.T ^ 2 := by nlinarith
      have h2 : 10 * sc.Y ^ sc.n * sc.T     ≤ 10 * sc.Y ^ sc.n * sc.T ^ 2 :=
        mul_le_mul_of_nonneg_left h_step_23329 (by linarith)
      linarith
    · have h2 : sc.Y ^ sc.n * sc.T < 0 := mul_neg_of_neg_of_pos hy aux_sym_4786
      have h3 : 0 < sc.τ * Q := mul_pos sc.aux_sym_3445 h_step_17208
      linarith
  obtain ⟨aux_sym_2506, h_step_36052⟩ := hK hN (hR.mono (le_max_left aux_sym_1123 4000)) h_step_53032 h_step_52157 J
  have hX : AuxNs2909 (fun o => zmodDef_292 (B' o) (Z o)) := AuxNs207.aux_lem_24513 AuxNs124.aux_lem_29417 _ h_step_10233
  have hl := AuxNs3795.sqrt_sum_le_of_log_lem hN aux_sym_9897 h_step_26114 J aux_sym_2506 h_step_36052 h_step_31429 hQ' h_step_29463 v _ hX
  have h_step_36804 : (1 : ℝ) ≤ (aux_sym_3513 β r : ℝ) := by
    have := AuxNs3795.aux_le_lem_1100 hN
    unfold aux_sym_3513
    exact_mod_cast (by omega : 1 ≤ aux_sym_637 β r + 2 * r)
  have h_step_22640 : (0 : ℝ) < (aux_sym_3513 β r : ℝ) := by linarith
  have hδ : (aux_sym_3513 β r : ℝ) * aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) / (aux_sym_3513 β r : ℝ) =
      aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by
    rw [mul_assoc]
    exact mul_div_cancel_left₀ _ h_step_22640.ne'
  rw [hδ] at hl
  have hsq : Real.sqrt (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) :=
    calc Real.sqrt (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ Real.sqrt (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt h_step_26114
      _ = sc.T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul aux_sym_4786.le]
        norm_num
  have he1 : aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ aux_sym_7357.aux_decl_302 sc 5 := by
    have hpos : 0 ≤ aux_sym_7357.aux_decl_302 sc 1 := by unfold aux_sym_7357.aux_decl_302; exact Real.rpow_nonneg aux_sym_4786.le _
    calc aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ aux_sym_7357.aux_decl_302 sc 1 * sc.T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsq hpos
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 2000) := by
          unfold aux_sym_7357.aux_decl_302
          rw [Real.rpow_add aux_sym_4786]
      _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = aux_sym_7357.aux_decl_302 sc 5 := by unfold aux_sym_7357.aux_decl_302; rfl
  have h_step_19311 : aux_sym_7357.aux_decl_302 sc 5 / (aux_sym_3513 β r : ℝ) ≤ aux_sym_7357.aux_decl_302 sc 5 := div_le_self h_step_18935 h_step_36804
  linarith

theorem log_card_le_lem_57 : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_38513 US zc : ℝ} {aux_sym_3342 Q q₁ aux_sym_4692 : ℕ} [NeZero aux_sym_3342] [NeZero Q] [NeZero q₁] [NeZero aux_sym_4692],
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q ≤ aux_sym_3342 → 4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * aux_sym_4692 ≤ q₁ →
    sc.T ^ C * aux_sym_4692 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_step_38513 ≤ Real.log aux_sym_3342 → Real.log aux_sym_3342 ≤ US →
    zc ≤ Real.log q₁ → zc ≤ Real.log aux_sym_4692 → h_step_38513 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η),
      ∀ (v : Fin 3) (B' : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q) (Z : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => aux_sym_4692),
        AuxNs2909 (fun o => (B' o, Z o)) →
          ∑ x : aux_sym_4585 Φ β r, aux_sym_9833.integralNnrealFinsetDef sc.n ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η) ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η) ≤
            aux_sym_2804 ((aux_sym_9018 (some (auxDef_8627 v)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)).Y
                    (fun o => zmodDef_292 (B' o) (Z o))) ^ 2 + C * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * (Fintype.card (aux_sym_4585 Φ β r) : ℝ) := by
  obtain ⟨c, C, hC⟩ := AuxNs3795.aux_lem_6363 aux_lem_25685
  refine ⟨c, C, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc aux_sym_3342 Q q₁ aux_sym_4692 _ _ _ _ hN hR h_step_31429 hq₁ h_step_5702 hY h₁ h₂ h₃ h₄ h₅ h₆
    J v B' Z hU
  have h := hC hN hR h_step_31429 hq₁ h_step_5702 hY h₁ h₂ h₃ h₄ h₅ h₆ J v B' Z hU
  linarith

end aux_sym_10207.AuxNs200.AuxNs6849.MeasureLogNs5

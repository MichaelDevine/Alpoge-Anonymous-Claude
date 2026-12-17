module
public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.General.ExpLogSqrtLe22
public import Proofs.General.ExpLogSqrtLe15
public import Proofs.General.ExpLogNnrealNeZero
public import Proofs.Finset.ExpLogNnrealEq5
public import Proofs.Finset.FinsetCardSumLe19
public import Proofs.General.AuxLemmas1411
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1498

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

namespace ExpLogNs19

theorem of_nnreal_lem_411 {w : AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q q₁ : ℕ} [NeZero q]
    [NeZero q₁] {a b : σ → aux_sym_2427} {θ c : ℝ≥0} {D R o ν e lo U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ}
    (S : SqrtNnrealCardStruct w sc h η σ q q₁ a b θ c D R o ν e lo U δ δ₁ aux_sym_10453 h_step_45206 em) {D' R' o' ν' e' U' δ' h_step_32918 h_step_53829 em' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hν : ν ≤ ν') (he : e ≤ e') (hU : U' ≤ U) (hδ : δ ≤ δ')
    (hδ₁ : δ₁ ≤ h_step_32918) (hΛ : h_step_45206 ≤ h_step_53829) (hem : em ≤ em') :
    Nonempty (SqrtNnrealCardStruct w sc h η σ q q₁ a b θ c D' R' o' ν' e' lo U' δ' h_step_32918 aux_sym_10453 h_step_53829 em') := by
  obtain ⟨ζ, hG, hN⟩ := S.aux_sym_3679
  exact ⟨{ y := S.y
           rat := aux_sym_10207.AuxNs207.aux_lem_32701 S.rat hR hD ho
           aux_sym_9458 := S.aux_sym_9458.trans hν
           aux_sym_3679 := ⟨ζ, hG, fun X hX => (hN X hX).trans (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))⟩
           abv := aux_sym_10207.aux_sym_5838.of_nnreal_lem_6 hU hδ S.abv
           upper := fun ζ₁ hζ₁ => aux_sym_10207.AuxNs207.aux_lem_29511 (S.upper ζ₁ hζ₁)
             (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
           mod := aux_sym_10207.AuxNs207.aux_lem_4921 S.mod hΛ hem }⟩

theorem aux_le_lem_8799 (sc : AuxStruct286) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra aux_sym_8036
    rw [Finset.not_nonempty_iff_eq_empty] at aux_sym_8036
    have h1 := sc.ω.aux_sym_7409
    rw [aux_sym_8036, Finset.sum_empty] at h1
    norm_num at h1
  have h7 := sc.ω.aux_sym_9979 P hP
  have h1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ (P : ℕ))
  exact h1.trans (sc.aux_sym_7862 P hP).2

theorem aux_le_lem_10264 {sc : AuxStruct286} {Θ : ℝ} {c : ℕ} (hΘ : 1 ≤ Θ) (hc : 39366 ≤ c) (hT : Θ ^ c ≤ sc.T) :
    aux_sym_7357.aux_decl_302 sc 9 * Θ ^ 2 ≤ 1 := by
  have aux_sym_4786 : 0 < sc.T := by linarith [sc.aux_sym_5686]
  have h1 : Θ ^ 2 ≤ sc.T ^ ((1 / 3 : ℝ) ^ 9) := by
    have aux_sym_5406 : (Θ ^ 2) ^ (19683 : ℕ) ≤ sc.T := by
      rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ hΘ (by omega)) hT
    have h2 := Real.rpow_le_rpow (by positivity) aux_sym_5406 (by positivity : (0 : ℝ) ≤ ((19683 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h2
    convert h2 using 2; norm_num
  unfold aux_sym_7357.aux_decl_302
  rw [Real.rpow_neg aux_sym_4786.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos aux_sym_4786 _)]
  linarith

theorem aux_le_lem_3812 (sc : AuxStruct286) : 2 * sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(6 / 10 : ℝ)) := by
  have aux_sym_4786 : 0 < sc.T := by linarith [sc.aux_sym_5686]
  have e : sc.T ^ (-(6 / 10 : ℝ)) = sc.T ^ ((3 : ℝ) / 10) * sc.T ^ (-(9 / 10 : ℝ)) := by
    rw [← Real.rpow_add aux_sym_4786]; norm_num
  have hy0 : 0 ≤ sc.T ^ ((3 : ℝ) / 10) := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_42554 : (sc.T ^ ((3 : ℝ) / 10)) ^ (10 : ℕ) = sc.T ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast (sc.T ^ ((3 : ℝ) / 10)) 10, ← Real.rpow_mul aux_sym_4786.le,
      show (3 : ℝ) / 10 * ((10 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2 : 2 ≤ sc.T ^ ((3 : ℝ) / 10) := by
    rcases lt_or_ge (sc.T ^ ((3 : ℝ) / 10)) 2 with hlt | aux_sym_1561
    · have h := pow_lt_pow_left₀ hlt hy0 (by norm_num : (10 : ℕ) ≠ 0)
      rw [h_step_42554] at h
      have aux_sym_9278 : (100 : ℝ) ^ 3 ≤ sc.T ^ 3 := pow_le_pow_left₀ (by norm_num) sc.aux_sym_5686 3
      norm_num at h aux_sym_9278
      linarith
    · exact aux_sym_1561
  rw [e]
  have h_step_256 : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg aux_sym_4786.le _
  nlinarith

theorem aux_le_lem_7688 {Θ y z : ℝ} {k : ℕ} (hΘ : 1 ≤ Θ) (h : y * k ≤ z) : (Θ ^ y) ^ k ≤ Θ ^ z := by
  rw [← Real.rpow_mul_natCast (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hΘ h

theorem aux_le_lem_9974 {Θ a C : ℝ} (hΘ : 100 ≤ Θ) (ha : 0 ≤ a) (hC : a + 1 ≤ C) : Θ ^ a + 20 ≤ Θ ^ C := by
  have h_step_23845 : 0 < Θ := by linarith
  have h1 : 1 ≤ Θ ^ a := Real.one_le_rpow (by linarith) ha
  have h2 : Θ ^ (a + 1) ≤ Θ ^ C := Real.rpow_le_rpow_of_exponent_le (by linarith) hC
  rw [Real.rpow_add_one h_step_23845.ne'] at h2
  nlinarith

theorem aux_le_lem_3734 {Θ C₅ : ℝ} (hΘ : 100 ≤ Θ) (h_step_22597 : 1 ≤ C₅) :
    Θ ≤ Θ ^ (C₅ + 1) ∧ ∀ R : ℝ, R ≤ Θ → R + Θ ^ C₅ ≤ Θ ^ (C₅ + 1) := by
  have h_step_23845 : 0 < Θ := by linarith
  have h_step_36657 : 1 ≤ Θ := by linarith
  have h1 : Θ ≤ Θ ^ C₅ := by simpa using Real.rpow_le_rpow_of_exponent_le h_step_36657 h_step_22597
  have e : Θ ^ (C₅ + 1) = Θ ^ C₅ * Θ := Real.rpow_add_one h_step_23845.ne' C₅
  refine ⟨?_, fun R hR => ?_⟩
  · rw [e]; nlinarith
  · rw [e]; nlinarith

theorem aux_le_lem_1046 {a : aux_sym_2427} {η : ℝ} {m : ℕ} (ha : a.AuxNs149 m 0 (logDef_54 η)) (hη : 0 < η) (h_step_45079 : η ≤ 1 / 10000) :
    aux_sym_2427.wt (nnrealDef_143 a (1 / 2)) η m 0 (logDef_54 η) ≤ 2 * m := by
  have h_step_30850 : 0 ≤ logDef_54 η := by
    unfold logDef_54; exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have h1 := exp_le_lem_275 (nnrealDef_143 a (1 / 2)) (fun j k => tsub_le_self.trans (ha.2.1 j k)) hη.le m h_step_30850
  have aux_sym_4200 : Real.exp ((logDef_54 η : ℝ) * η) ≤ 2 := by
    have hc := Int.ceil_lt_add_one (Real.log 1.8 / η)
    have h_step_28164 : (logDef_54 η : ℝ) * η ≤ Real.log 1.8 + η := by
      have h2 := mul_le_mul_of_nonneg_right hc.le hη.le
      rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
      unfold logDef_54; exact h2
    have aux_sym_5417 : η ≤ Real.log (10 / 9) := by
      have h3 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 10 / 9 by norm_num)
      norm_num at h3
      linarith
    calc Real.exp ((logDef_54 η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + Real.log (10 / 9)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 2 := by rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]; norm_num
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc aux_sym_2427.wt (nnrealDef_143 a (1 / 2)) η m 0 (logDef_54 η) ≤ m * (Real.exp ((logDef_54 η : ℝ) * η) - 1) := h1
    _ ≤ m * (2 - 1) := mul_le_mul_of_nonneg_left (by linarith) hm0
    _ ≤ 2 * m := by linarith

end ExpLogNs19

open ExpLogNs19

set_option maxHeartbeats 800000 in
theorem exp_log_le_lem_33 (hH : expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (N' eq e₁ e₁' eq₂ e₃ : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ h_step_45206 em X : ℝ),
    AuxNs4777.LogStruct9 ce c B x sc h → 1 ≤ x → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) →
    c * Real.log (h * sc.T) ≤ sc.n / 100 → c * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) / 20 →
    1 ≤ r → (m : ℝ) ≤ sc.n → (r : ℝ) ≤ sc.n → expDef_21 η m g → Nonempty σ₀ →
    k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ Θ →
    Θ ^ (25 * C) ≤ N' → (N' : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    (2 : ℝ) ^ e₁ * sc.T ^ 10 ≤ 2 ^ eq → (2 : ℝ) ^ eq₂ * sc.T ^ 10 ≤ 2 ^ eq →
    (2 : ℝ) ^ e₁' * sc.T ^ 10 ≤ 2 ^ e₁ → (2 : ℝ) ^ e₁' * sc.T ^ 10 ≤ 2 ^ eq₂ →
    (2 : ℝ) ^ e₃ * sc.T ^ 10 ≤ 2 ^ e₁' → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ e₃ →
    eq ≤ eq₂ + sc.n → eq * Real.log 2 ≤ Θ → η ≤ (eq * Real.log 2) ^ (-3 : ℝ) →
    1 ≤ R → R ≤ Θ → 0 ≤ D → N' * (D + sc.T ^ c) ≤ h * sc.T / 2 → 0 ≤ X →
    D ≤ h * (∑ α : σ₀ × Fin (r + 1), aux_sym_2427.wt (nnrealDef_104 r (g α.1) α.2) η m 0 (logDef_54 η)) * (eq * Real.log 2) +
      h * Fintype.card (σ₀ × Fin (r + 1)) * X →
    0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) / 2 → 0 ≤ e → e ≤ 1 / 4 → e * sc.n * (eq * Real.log 2) ^ 2 ≤ sc.n ^ 2 →
    0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 5 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ δ₁ → 0 ≤ em → 0 ≤ h_step_45206 → h_step_45206 + 20 ≤ sc.T ^ (1 / 100 : ℝ) →
    SqrtNnrealCardStruct w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq) (2 ^ e₁) (fun α => nnrealDef_104 r (g α.1) α.2)
      (fun α => logNnrealDef_4 r η k₀ α.2) (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) h_step_45206 em →
    Nonempty (SqrtNnrealCardStruct w sc h η ((σ₀ × Fin N') × Fin (r + 1)) (2 ^ eq₂) (2 ^ e₃)
      (fun α => nnrealDef_143 (nnrealDef_104 r (g α.1.1) α.2) (1 / 2)) (fun α => logNnrealDef_4 r η k₀ α.2) 0 (1 / 2)
      (h * (∑ α : (σ₀ × Fin N') × Fin (r + 1), aux_sym_2427.wt (nnrealDef_143 (nnrealDef_104 r (g α.1.1) α.2) (1 / 2)) η m 0
          (logDef_54 η)) * (eq₂ * Real.log 2) +
        C * h * Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) * (X + sc.n ^ 2))
      (Θ ^ C * N') (Real.sqrt N' * (o + 2 * sc.T ^ (-(9 / 10 : ℝ))))
      (C * Real.sqrt ((m + 1) * Fintype.card ((σ₀ × Fin N') × Fin (r + 1))))
      (C * (e + aux_sym_7357.aux_decl_302 sc 9)) (3 * sc.n * Real.log sc.Y) (U - eq * Real.log 2 - c * Real.log sc.T)
      (C * (δ + aux_sym_7357.aux_decl_302 sc 9)) (C * (δ₁ + em + aux_sym_7357.aux_decl_302 sc 9)) (sc.T ^ (1 / 1000 : ℝ))
      (C * N' * (h_step_45206 + Θ ^ C)) (C * N' * em)) := by
  obtain ⟨h_step_4014, C₅, h_step_22597, h₅⟩ := exp_log_le_lem_6 hH
  obtain ⟨h_step_12164, C₆, h_step_37439, h₆⟩ := exp_log_le_lem_121 hH
  refine ⟨max h_step_4014 h_step_12164, fun ce hce => ?_⟩
  obtain ⟨h_step_17870, h_step_47⟩ := h₅ ce (le_of_max_le_left hce)
  obtain ⟨c₆, h_step_10296⟩ := h₆ ce (le_of_max_le_right hce)
  refine ⟨(C₅ + 1) * C₆ + 4 * C₆ + C₅ + 6, by nlinarith [mul_nonneg (show (0 : ℝ) ≤ C₅ + 1 by linarith) (show (0 : ℝ) ≤ C₆ by linarith)], fun C hC => ?_⟩
  refine ⟨h_step_17870 + c₆ + (⌈C₅⌉₊ + 1) * c₆ + 39367, fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g N' eq e₁ e₁' eq₂ e₃ k₀ D R o ν e U δ δ₁ h_step_45206 em X hS hx hSt h_step_31351 h_step_8625 hr1
    hmn hrn h_step_32633 aux_sym_8036 hk₀ aux_sym_4200 h_step_25149 h_step_43383 aux_sym_1386 aux_sym_5010 hq3 hq4 h_step_3077 h_step_1656 heq h_step_10765 hη hR1 h_step_11209 hD0 h_step_22190 hX h_step_19628 h_step_6475 ho he0 he
    aux_sym_9403 aux_sym_6035 aux_sym_8118 aux_sym_3777 h_step_10635 h_step_16991 h_step_24673 hΛ hUp
  haveI := aux_sym_8036
  have hΘ : (100 : ℝ) ≤ Θ := hSt.ge
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith only [hΘ]
  have h_step_23845 : (0 : ℝ) < Θ := by linarith only [hΘ]
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith only [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith only [aux_sym_9572]
  have aux_sym_7601 : Θ ^ c ≤ sc.T := hSt.pow_le
  have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572).trans hS.fld_2143
  have h_step_36435 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  have hY : (1 : ℝ) ≤ sc.Y := aux_le_lem_8799 sc
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.aux_sym_1418
  have h_step_6479 : 0 < η := hSt.aux_sym_10092
  have h_step_45079 : η ≤ 1 / 10000 := hSt.aux_sym_6187
  have h_step_21260 : h_step_17870 ≤ c := by omega
  have h_step_46974 : c₆ ≤ c := by omega
  have h_step_7636 : sc.T ^ h_step_17870 ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 h_step_21260
  have h_step_31917 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_17544 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg h_step_36435
  have h_step_27643 : (C₅ + 1) * C₆ + 4 * C₆ + C₅ + 6 ≤ C := hC
  have h_step_39127 : 0 ≤ (C₅ + 1) * C₆ := mul_nonneg (by linarith only [h_step_22597]) (by linarith only [h_step_37439])
  have hN1 : (1 : ℝ) ≤ N' := le_trans (Real.one_le_rpow h_step_36657 (by linarith only [h_step_27643, h_step_39127, h_step_37439, h_step_22597])) h_step_25149
  have aux_sym_6804 : (0 : ℝ) ≤ N' := by linarith only [hN1]
  have h_step_46042 : 0 ≤ sc.T ^ c := pow_nonneg aux_sym_4786.le c
  have h_step_363 : D ≤ h * sc.T := by
    have h1 : (N' : ℝ) * D ≤ N' * (D + sc.T ^ c) := mul_le_mul_of_nonneg_left (by linarith only [h_step_46042]) aux_sym_6804
    linarith only [le_mul_of_one_le_left hD0 hN1, h1, h_step_22190, h_step_36435]
  have h_step_25669 : ∀ α : σ₀ × Fin (r + 1), (nnrealDef_104 r (g α.1) α.2).AuxNs149 m 0 (logDef_54 η) := fun α =>
    aux_lem_24343 hr1 (fun k => h_step_32633.1 α.1 k) (fun k hk => aux_ne_zero_lem_378 h_step_6479 h_step_32633 α.1 k hk) α.2
  have h_step_14323 : ∀ α : σ₀ × Fin (r + 1), (logNnrealDef_4 r η k₀ α.2).AuxNs149 r k₀ ⌈Real.log 2 / η⌉ := fun α =>
    log_lem_49 h_step_6479 hr1 hk₀ α.2
  have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
  have h31 : (2 : ℝ) ^ e₃ ≤ 2 ^ e₁' := le_trans (le_mul_of_one_le_right (by positivity) h_step_53901) h_step_3077
  have h_step_18566 : (2 : ℝ) ^ e₁' ≤ 2 ^ eq₂ := le_trans (le_mul_of_one_le_right (by positivity) h_step_53901) hq4
  have h_step_33655 : (0 : ℝ) ≤ sc.Y := by linarith only [hY]
  have h_step_43800 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₆ ≤ (2 : ℝ) ^ e₃ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_36435 h_step_46974) (pow_nonneg h_step_33655 _)) h_step_1656
  have h_step_21643 : sc.Y ^ sc.n * (h * sc.T) ^ h_step_17870 ≤ (2 : ℝ) ^ e₃ :=
    le_trans (mul_le_mul (pow_le_pow_right₀ hY (by omega)) (pow_le_pow_right₀ h_step_36435 h_step_21260) (pow_nonneg (by linarith only [h_step_36435]) _)
      (pow_nonneg h_step_33655 _)) h_step_1656
  have h_step_38540 : aux_sym_7357.aux_decl_302 sc 9 * Θ ^ 2 ≤ 1 := aux_le_lem_10264 h_step_36657 (by omega) aux_sym_7601
  have h_step_15666 : 0 ≤ aux_sym_7357.aux_decl_302 sc 9 := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_8675 : (4 : ℝ) ≤ Θ ^ 2 := by nlinarith only [hΘ]
  have h_step_37585 : aux_sym_7357.aux_decl_302 sc 9 ≤ 1 / 4 := by nlinarith only [h_step_38540, h_step_8675, h_step_15666]
  have h_step_5649 := aux_le_lem_3812 sc
  have h_step_12451 : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_54726 : 0 ≤ sc.T ^ (-(6 / 10 : ℝ)) := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_34756 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_14673 : (h_step_17870 : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_21260) h_step_31917
  have h_step_37873 : 0 ≤ (h_step_17870 : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_step_31917
  obtain ⟨h_step_17041, h_step_45356⟩ := aux_le_lem_3734 hΘ h_step_22597
  have hcR : (C₅ + 1) * (c₆ : ℝ) ≤ (c : ℝ) := by
    have h1 : (⌈C₅⌉₊ + 1) * c₆ ≤ c := by omega
    have h2 : ((⌈C₅⌉₊ : ℝ) + 1) * c₆ ≤ c := by exact_mod_cast h1
    have h3 : C₅ ≤ (⌈C₅⌉₊ : ℝ) := Nat.le_ceil C₅
    nlinarith only [h2, h3, (Nat.cast_nonneg c₆ : (0 : ℝ) ≤ c₆)]
  have h_step_40719 : (Θ ^ (C₅ + 1)) ^ c₆ ≤ sc.T :=
    ((aux_le_lem_7688 h_step_36657 hcR).trans_eq (Real.rpow_natCast Θ c)).trans aux_sym_7601
  have h_step_9010 : (Θ ^ (C₅ + 1)) ^ 25 ≤ (N' : ℝ) :=
    (aux_le_lem_7688 h_step_36657 (show (C₅ + 1) * ((25 : ℕ) : ℝ) ≤ 25 * C by push_cast; linarith only [h_step_27643, h_step_39127, h_step_37439, h_step_22597])).trans h_step_25149
  have h_step_31027 : (Θ ^ (C₅ + 1)) ^ C₆ + 20 ≤ Θ ^ C := by
    rw [← Real.rpow_mul h_step_23845.le]; exact aux_le_lem_9974 hΘ h_step_39127 (by linarith only [h_step_27643, h_step_37439, h_step_22597])
  have h_step_52561 : LogStruct h_step_17870 Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) :=
    ⟨hSt.ge, (pow_le_pow_right₀ h_step_36657 h_step_21260).trans hSt.pow_le, hSt.names, hSt.eta, hSt.aux_sym_4386, hSt.hT, hSt.aux_sym_10092,
      hSt.aux_sym_6187, hSt.fld_2754⟩
  have h_step_41348 : LogStruct c₆ (Θ ^ (C₅ + 1)) sc h η (Fintype.card (σ₀ × Fin (r + 1))) :=
    ⟨by linarith only [hΘ, h_step_17041], h_step_40719, hSt.names.trans h_step_17041, hSt.eta.trans h_step_17041, hSt.aux_sym_4386.trans h_step_17041, hSt.hT.trans h_step_17041,
      hSt.aux_sym_10092, hSt.aux_sym_6187, hSt.fld_2754⟩
  obtain ⟨aux_sym_7618⟩ := h_step_47 Θ B x w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq) (2 ^ e₁) (2 ^ e₁') (2 ^ eq₂) (2 ^ e₃)
    (fun α => nnrealDef_104 r (g α.1) α.2) (fun α => logNnrealDef_4 r η k₀ α.2) m r k₀ D R o ν e U δ δ₁
    (sc.T ^ (1 / 1000 : ℝ)) h_step_45206 em (aux_sym_10207.AuxNs200.AuxStruct21.aux_lem_30996 hx h_step_21260 hS) h_step_52561 hmn hrn h_step_25669 h_step_14323 hk₀ aux_sym_4200
    (by exact_mod_cast aux_sym_1386) (by exact_mod_cast aux_sym_5010) (by exact_mod_cast hq3) (by exact_mod_cast hq4)
    (by exact_mod_cast h_step_3077) (by exact_mod_cast h_step_21643) (by push_cast; rw [Real.log_pow]; exact h_step_10765) hR1 h_step_11209
    inferInstance hD0 h_step_363 rfl h_step_6475 (by linarith only [ho, h_step_54726]) aux_sym_6035 (by linarith only [aux_sym_8118, h_step_34756]) aux_sym_3777 h_step_10635 h_step_16991
    h_step_24673 he0 (by linarith only [he]) (by linarith only [hΛ]) hUp
  have h_step_52707 : (N' : ℝ) * (D + sc.T ^ h_step_17870) ≤ h * sc.T / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith only [h_step_7636]) aux_sym_6804).trans h_step_22190
  have h_step_23919 : (c₆ : ℝ) * Real.log (h * sc.T) ≤ sc.n := by
    have h1 : (c₆ : ℝ) * Real.log (h * sc.T) ≤ c * Real.log (h * sc.T) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_46974) h_step_17544
    linarith only [h1, h_step_31351, hn1]
  have h_step_16413 : 0 ≤ D + sc.T ^ h_step_17870 := add_nonneg hD0 (pow_nonneg aux_sym_4786.le _)
  have h_step_37911 : D + sc.T ^ h_step_17870 ≤ h * sc.T := by
    linarith only [le_mul_of_one_le_left h_step_16413 hN1, h_step_52707, h_step_36435]
  obtain ⟨aux_sym_8303⟩ := h_step_10296 (Θ ^ (C₅ + 1)) B x w sc h η sc.n m r σ₀ N' eq eq₂ (2 ^ e₃) k₀
    (fun α => nnrealDef_104 r (g α.1) α.2) (fun α => logNnrealDef_4 r η k₀ α.2) (D + sc.T ^ h_step_17870) (R + Θ ^ C₅)
    (o + sc.T ^ (-(9 / 10 : ℝ))) (C₅ * Real.sqrt ((m + 1) * Fintype.card (σ₀ × Fin (r + 1))))
    (e + aux_sym_7357.aux_decl_302 sc 9) (U - h_step_17870 * Real.log sc.T) (δ + aux_sym_7357.aux_decl_302 sc 9) (C₅ * δ₁ + C₅ * em + aux_sym_7357.aux_decl_302 sc 9)
    (sc.T ^ (1 / 1000 : ℝ)) (h_step_45206 + 20) em (aux_sym_10207.AuxNs200.AuxStruct21.aux_lem_30996 hx h_step_46974 hS) rfl h_step_41348 h_step_9010 h_step_43383 h_step_52707 hmn
    h_step_6479 h_step_45079 h_step_25669 h_step_14323 hk₀ h_step_23919 (h_step_43800.trans (h31.trans h_step_18566)) hη (aux_sym_4200.trans h_step_17041) aux_sym_5010
    (by exact_mod_cast h_step_3077.trans h_step_18566) (by exact_mod_cast h_step_43800) (h_step_10765.trans h_step_17041)
    (by linarith only [hR1, Real.rpow_nonneg h_step_23845.le C₅]) (h_step_45356 R h_step_11209) aux_sym_8036 hrn rfl h_step_16413 h_step_37911
    (by linarith only [he0, h_step_15666]) (by linarith only [he, h_step_37585]) (by linarith only [h_step_6475, h_step_12451])
    (by linarith only [ho, h_step_5649]) (by linarith only [aux_sym_6035, h_step_15666]) (by linarith only [aux_sym_8118, h_step_14673, h_step_8625, h_step_34756])
    (by linarith only [aux_sym_3777, h_step_37873])
    (add_nonneg (add_nonneg (mul_nonneg (by linarith only [h_step_22597]) h_step_10635) (mul_nonneg (by linarith only [h_step_22597]) h_step_16991)) h_step_15666)
    h_step_16991 (by linarith only [h_step_24673]) hΛ aux_sym_7618
  have hsq : (1 : ℝ) ≤ Real.sqrt N' := Real.one_le_sqrt.mpr hN1
  have h_step_11388 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have h_step_27933 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_step_14704 : 0 ≤ (eq : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) h_step_27933
  have hL : (eq : ℝ) * Real.log 2 ≤ eq₂ * Real.log 2 + sc.n := by
    have h1 : (eq : ℝ) ≤ eq₂ + sc.n := by exact_mod_cast heq
    have h2 : (sc.n : ℝ) * Real.log 2 ≤ sc.n := mul_le_of_le_one_right (by linarith only [hn1]) h_step_11388
    nlinarith only [h1, h2, h_step_27933]
  have h_step_15580 : aux_sym_7357.aux_decl_302 sc 9 * sc.n * ((eq : ℝ) * Real.log 2) ^ 2 ≤ (sc.n : ℝ) ^ 2 := by
    have h_step_35979 : ((eq : ℝ) * Real.log 2) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ h_step_14704 h_step_10765 2
    calc aux_sym_7357.aux_decl_302 sc 9 * sc.n * ((eq : ℝ) * Real.log 2) ^ 2 ≤ aux_sym_7357.aux_decl_302 sc 9 * sc.n * Θ ^ 2 :=
          mul_le_mul_of_nonneg_left h_step_35979 (mul_nonneg h_step_15666 (by linarith only [hn1]))
      _ = sc.n * (aux_sym_7357.aux_decl_302 sc 9 * Θ ^ 2) := by ring
      _ ≤ sc.n * 1 := mul_le_mul_of_nonneg_left h_step_38540 (by linarith only [hn1])
      _ ≤ (sc.n : ℝ) ^ 2 := by nlinarith only [hn1]
  have hX2 : 0 ≤ X + (sc.n : ℝ) ^ 2 := add_nonneg hX (sq_nonneg _)
  refine of_nnreal_lem_411 aux_sym_8303 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine le_trans (aux_sym_10207.AuxNs259.FinsetCardNs12.aux_sym_33 (σ₀ := σ₀) (r := r) (N' := N')
      (fun α => aux_sym_2427.wt (nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2)) η m 0 (logDef_54 η))
      (fun α => aux_sym_2427.wt (nnrealDef_27 (nnrealDef_104 r (g α.1) α.2) (1 / 2)) η m 0 (logDef_54 η))
      (fun α => aux_sym_2427.wt (nnrealDef_104 r (g α.1) α.2) η m 0 (logDef_54 η)) (by linarith only [h_step_23650]) hN1 hX hL hn1 hmn he0 aux_sym_9403
      h_step_15666 h_step_15580 (h_step_7636.trans hS.fld_2143) (by linarith only [h_step_37439]) h_step_19628 (fun α => eq_of_nnreal_lem_134 _ _ _ _ _ _)
      (fun α => ⟨aux_le_lem_7761 _ h_step_6479.le _ _ _, aux_le_lem_1046 (h_step_25669 α) h_step_6479 h_step_45079⟩)) ?_
    have h1 : (4 * C₆ + 4) * h * (Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) : ℝ) * (X + (sc.n : ℝ) ^ 2) ≤
        C * h * (Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) : ℝ) * (X + (sc.n : ℝ) ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ hX2
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right (by linarith only [h_step_27643, h_step_39127, h_step_22597, h_step_37439]) (by linarith only [h_step_23650])
    linarith only [h1]
  · exact mul_le_mul_of_nonneg_right (by linarith only [h_step_31027]) aux_sym_6804
  · nlinarith only [mul_le_mul_of_nonneg_right hsq h_step_12451]
  · exact mul_le_mul_of_nonneg_right (by linarith only [h_step_27643, h_step_39127, h_step_22597, h_step_37439]) (Real.sqrt_nonneg _)
  · have h1 := mul_le_mul_of_nonneg_right (show C₆ + 1 ≤ C by linarith only [h_step_27643, h_step_39127, h_step_22597, h_step_37439]) (add_nonneg he0 h_step_15666)
    linarith only [h1, he0]
  · have h1 : ((h_step_17870 : ℝ) + c₆) * Real.log sc.T ≤ c * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : h_step_17870 + c₆ ≤ c)) h_step_31917
    linarith only [h1]
  · have h1 := mul_le_mul_of_nonneg_right (show C₆ + 1 ≤ C by linarith only [h_step_27643, h_step_39127, h_step_22597, h_step_37439]) (add_nonneg aux_sym_6035 h_step_15666)
    linarith only [h1, aux_sym_6035]
  · have h1 := mul_le_mul_of_nonneg_right (show C₅ ≤ C by linarith only [h_step_27643, h_step_39127, h_step_37439, h_step_22597]) (add_nonneg h_step_10635 h_step_16991)
    have h2 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ C by linarith only [h_step_27643, h_step_39127, h_step_37439, h_step_22597]) h_step_15666
    linarith only [h1, h2]
  · have h1 : h_step_45206 + 20 + (Θ ^ (C₅ + 1)) ^ C₆ ≤ h_step_45206 + Θ ^ C := by linarith only [h_step_31027]
    have h2 : C₆ * (N' : ℝ) ≤ C * N' := mul_le_mul_of_nonneg_right        (by linarith only [h_step_27643, h_step_39127, h_step_22597, h_step_37439]) aux_sym_6804
    exact mul_le_mul h2 h1 (by linarith only [h_step_24673, Real.rpow_nonneg   (Real.rpow_nonneg h_step_23845.le (C₅ + 1)) C₆])
      (mul_nonneg (by linarith only [h_step_27643, h_step_39127, h_step_37439, h_step_22597]) aux_sym_6804)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [h_step_27643, h_step_39127, h_step_22597, h_step_37439]) aux_sym_6804) h_step_16991

end aux_sym_10207.AuxNs259.AuxNs1498

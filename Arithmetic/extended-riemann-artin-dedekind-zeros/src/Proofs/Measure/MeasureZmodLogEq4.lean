module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureDistLogLe
public import Proofs.Measure.MeasureLogSqrtEq
public import Proofs.Measure.MeasureZmodDistLe54
public import Proofs.Measure.MeasurableMeasureIntegrable95

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs6849.AuxNs682

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

namespace AuxNs5561

theorem eq_of_nnreal_lem_146 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] (c : ℝ≥0) (y : AuxStruct302 w Γ) :
    aux_sym_1607 (AuxStruct302.smul c y) = c * aux_sym_1607 y := by
  unfold aux_sym_1607
  split_ifs with h
  · exact aux_eq_lem_14871 _ _
  · simp

theorem aux_le_lem_6106 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] (y : AuxStruct302 w Γ) : 0 ≤ aux_sym_1607 y := by
  unfold aux_sym_1607
  split_ifs
  · exact aux_sym_6881 _
  · exact le_refl _

theorem card_sum_le_of_nnreal_lem_5 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ}
    [NeZero q] {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ x, w.AuxNs3805 sc q (a x)) :
    aux_sym_1607 (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302) ^ 2 ≤
      ∑ x, integralNnrealFinsetDef sc.n (a x) (a x) + (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) := by
  have he := sc.aux_sym_1729
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_12408 : 0 ≤ ∑ x, integralNnrealFinsetDef sc.n (a x) (a x) + (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) :=
    add_nonneg (Finset.sum_nonneg fun x _ => le_of_nnreal_lem_14 _ _ _)
      (mul_nonneg (Nat.cast_nonneg _) (by positivity))
  unfold aux_sym_1607
  split_ifs with h
  · obtain ⟨hU, hI⟩ := (aux_iff_lem_1763 (E := fun x o => h.choose o x)).mp h.choose_spec
    have hx : ∀ x, ((J x).toAuxStruct96.toAuxStruct302.Y fun o => h.choose o x).aux_sym_181 = 0 ∧
        aux_sym_34 (fun o => h.choose o x) ((J x).toAuxStruct96.toAuxStruct302.Y fun o => h.choose o x) :=
      fun x => ⟨(J x).toAuxStruct96.toAuxStruct302.mean _ (hU x), (J x).toAuxStruct96.toAuxStruct302.fix _ (hU x)⟩
    obtain ⟨-, hn, -⟩ := aux_sym_2044 hI hx hx
    have hper : ∀ x, aux_sym_2804 ((J x).toAuxStruct96.toAuxStruct302.Y fun o => h.choose o x) ^ 2 ≤
        integralNnrealFinsetDef sc.n (a x) (a x) + 100 * sc.e * sc.T := fun x => by
      have h2 := (abs_le.mp (AuxNs1686.AuxNs3805.le_of_nnreal_lem_24 w (J x) (hU x))).2
      change aux_sym_2804 ((J x).Y fun o => h.choose o x) ^ 2 ≤ _
      linarith
    show aux_sym_2804 (aux_sym_4518 Finset.univ fun x => (J x).toAuxStruct96.toAuxStruct302.Y fun o => h.choose o x) ^ 2 ≤ _
    rw [hn]
    calc ∑ x, aux_sym_2804 ((J x).toAuxStruct96.toAuxStruct302.Y fun o => h.choose o x) ^ 2
        ≤ ∑ x, (integralNnrealFinsetDef sc.n (a x) (a x) + 100 * sc.e * sc.T) := Finset.sum_le_sum fun x _ => hper x
      _ = ∑ x, integralNnrealFinsetDef sc.n (a x) (a x) + (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · simpa using h_step_12408

theorem card_sum_le_of_nnreal_lem_3 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q Q : ℕ} [NeZero q] [NeZero Q] {a : aux_sym_4585 Φ β r → ℕ → ℝ → ℝ≥0} (J : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc q (a x))
    (v : AuxNs269) (X : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q) (hX : AuxNs2909 X) :
    aux_sym_2804 ((aux_sym_9018 v Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)).Y X) ^ 2 ≤
      ∑ x, integralNnrealFinsetDef sc.n (a x) (a x) + (Fintype.card (aux_sym_4585 Φ β r) : ℝ) * (100 * sc.e * sc.T) := by
  rw [← aux_eq_lem_14495 _ X hX]
  set P := AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302 with hP
  have hle : aux_sym_1607 (aux_sym_9018 (β := β) v Q P) ≤ aux_sym_1607 P := by
    unfold aux_sym_9018
    rw [eq_of_nnreal_lem_146]
    have h1 := aux_sym_86.le_of_zmod_nnreal_lem_15 (q' := fun _ : aux_sym_4585 Φ β r => Q) v (2 * r : ℝ≥0)
      (AuxStruct302.smul (aux_sym_3513 β r : ℝ≥0) P)
    rw [eq_of_nnreal_lem_146] at h1
    by_cases hρ : (aux_sym_3513 β r : ℝ≥0) = 0
    · rw [hρ, inv_zero, NNReal.coe_zero, zero_mul]
      exact aux_le_lem_6106 _
    · calc ((aux_sym_3513 β r : ℝ≥0)⁻¹ : ℝ≥0) * aux_sym_1607 _ ≤ ((aux_sym_3513 β r : ℝ≥0)⁻¹ : ℝ≥0) * ((aux_sym_3513 β r : ℝ≥0) * aux_sym_1607 P) :=
            mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _)
        _ = aux_sym_1607 P := by
            rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]
  calc aux_sym_1607 (aux_sym_9018 v Q P) ^ 2 ≤ aux_sym_1607 P ^ 2 := pow_le_pow_left₀ (aux_le_lem_6106 _) hle 2
    _ ≤ _ := card_sum_le_of_nnreal_lem_5 J

theorem aux_le_lem_7888 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) : 100 * sc.e * sc.T ≤ aux_sym_7357.aux_decl_302 sc 6 ^ 2 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have he0 := sc.aux_sym_1729
  have he : sc.e ≤ sc.T ^ (-20 : ℝ) := aux_sym_9897.2.2
  have hsq : sc.T ^ (2 : ℝ) = sc.T * sc.T := by rw [Real.rpow_two, sq]
  have h1 : 100 * sc.e * sc.T ≤ sc.T ^ (-20 : ℝ) * sc.T ^ (2 : ℝ) := by
    rw [hsq]
    have ha : sc.e * sc.T * 100 ≤ sc.e * sc.T * sc.T := mul_le_mul_of_nonneg_left hT (by positivity)
    have hb : sc.e * (sc.T * sc.T) ≤ sc.T ^ (-20 : ℝ) * (sc.T * sc.T) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    nlinarith [ha, hb]
  have h2 : sc.T ^ (-20 : ℝ) * sc.T ^ (2 : ℝ) = sc.T ^ (-18 : ℝ) := by
    rw [← Real.rpow_add aux_sym_4786]; norm_num
  have h3 : aux_sym_7357.aux_decl_302 sc 6 ^ 2 = sc.T ^ (-((1 / 3 : ℝ) ^ 6) * 2) := by
    unfold aux_sym_7357.aux_decl_302
    rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  rw [h3]
  calc 100 * sc.e * sc.T ≤ sc.T ^ (-18 : ℝ) := h1.trans h2.le
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)

theorem sqrt_le_lem_86 {sc : AuxStruct286} {M : ℝ} (hT : 1 ≤ sc.T) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) :
    aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt M ≤ aux_sym_7357.aux_decl_302 sc 5 := by
  have aux_sym_4786 : 0 < sc.T := by linarith
  have hs : Real.sqrt M ≤ sc.T ^ (1 / 2000 : ℝ) := by
    calc Real.sqrt M ≤ Real.sqrt (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = sc.T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  have he1 : 0 ≤ aux_sym_7357.aux_decl_302 sc 1 := by unfold aux_sym_7357.aux_decl_302; positivity
  calc aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt M ≤ aux_sym_7357.aux_decl_302 sc 1 * sc.T ^ (1 / 2000 : ℝ) := mul_le_mul_of_nonneg_left hs he1
    _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 2000) := by unfold aux_sym_7357.aux_decl_302; rw [Real.rpow_add aux_sym_4786]
    _ ≤ aux_sym_7357.aux_decl_302 sc 5 := by unfold aux_sym_7357.aux_decl_302; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

end AuxNs5561

def logCardDef_7 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_38513 US zc : ℝ} {aux_sym_3342 Q h_step_49424 Q₂ aux_sym_4692 : ℕ} [NeZero aux_sym_3342] [NeZero Q] [NeZero h_step_49424] [NeZero Q₂] [NeZero aux_sym_4692],
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q ≤ aux_sym_3342 → 4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q₂ ≤ h_step_49424 →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h * sc.T ^ 2 * Q ≤ Q₂ →
    h_step_38513 ≤ Real.log aux_sym_3342 → Real.log aux_sym_3342 ≤ US → h_step_38513 ≤ Real.log h_step_49424 → Real.log h_step_49424 + 10 * Real.log sc.T ≤ US →
    ∀ J : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η), ∀ J₂ : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc h_step_49424 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η),
      ∀ (v : Fin 3) (A : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q₂) (B' : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q)
          (Z : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => aux_sym_4692), AuxNs2909 (fun o => (A o, (B' o, Z o))) →
          aux_sym_2804 ((aux_sym_9018 (some (auxDef_8627 v)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodDef_292 (B' o) (Z o))) ^ 2 ≤ aux_sym_2804 ((aux_sym_9018 (some (auxDef_8627 v)) Q₂ (AuxStruct302.aux_decl_151 fun x => (J₂ x).toAuxStruct96.toAuxStruct302)).Y A) ^ 2 + C * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * (Fintype.card (aux_sym_4585 Φ β r) : ℝ)

theorem aux_lem_491 : logCardDef_7 := by
  obtain ⟨c₁, hK⟩ := AuxNs3270.log_sqrt_le_lem_24
  refine ⟨max c₁ 729, 9, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc aux_sym_3342 Q h_step_49424 Q₂ aux_sym_4692 _ _ _ _ _ hN hR h_step_31429 h_step_24491 hY hQ₂ hl₁ hl₂ h_step_894 h_step_52479
    J J₂ v A B' Z hU
  have aux_sym_9897 : aux_sym_7357.auxDef_12108 sc := hR.env.aux_sym_4140
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_7333 : (0 : ℝ) ≤ (Fintype.card (aux_sym_4585 Φ β r) : ℝ) := Nat.cast_nonneg _
  have h_step_24773 : 0 ≤ aux_sym_7357.aux_decl_302 sc 6 ^ 2 := sq_nonneg _
  have h_step_10233 : AuxNs2909 fun o => (B' o, Z o) := AuxNs207.aux_lem_24513 AuxNs207.aux_lem_22134 _ hU
  have hX : AuxNs2909 fun o => zmodDef_292 (B' o) (Z o) := by
    have h0 := of_zmod_lem_179 (q := fun _ : aux_sym_4585 Φ β r => Q) h_step_10233 (fun d α => ((d α).val : ZMod Q))
    exact h0
  have aux_sym_10764 := AuxNs5561.card_sum_le_of_nnreal_lem_3 J (some (auxDef_8627 v)) _ hX
  have h_step_13396 := mul_le_mul_of_nonneg_left (AuxNs5561.aux_le_lem_7888 aux_sym_9897) aux_sym_7333
  have h_step_41509 : 0 ≤ ∑ x : aux_sym_4585 Φ β r, integralNnrealFinsetDef sc.n ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η)
      ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η) := Finset.sum_nonneg fun _ _ => le_of_nnreal_lem_14 _ _ _
  suffices aux_sym_8976 : ∑ x : aux_sym_4585 Φ β r, integralNnrealFinsetDef sc.n ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η)
      ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η) ≤
      aux_sym_2804 ((aux_sym_9018 (some (auxDef_8627 v)) Q₂ (AuxStruct302.aux_decl_151 fun x => (J₂ x).toAuxStruct96.toAuxStruct302)).Y A) ^ 2 +
        8 * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * (Fintype.card (aux_sym_4585 Φ β r) : ℝ) by
    have h_step_256 : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) * aux_sym_7357.aux_decl_302 sc 6 ^ 2 =
        aux_sym_7357.aux_decl_302 sc 6 ^ 2 * (Fintype.card (aux_sym_4585 Φ β r) : ℝ) := mul_comm _ _
    nlinarith [aux_sym_10764, h_step_13396, aux_sym_8976, h_step_256]
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  · have hE : ∑ x : aux_sym_4585 Φ β r, integralNnrealFinsetDef sc.n ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η)
        ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η) = 0 := by
      rw [Finset.univ_eq_empty, Finset.sum_empty]
    rw [hE]
    positivity
  have h_step_36804 : (1 : ℝ) ≤ aux_sym_3513 β r := by
    have h1 := AuxNs3795.aux_le_lem_1100 hN
    unfold aux_sym_3513
    exact_mod_cast le_trans h1 (Nat.le_add_right _ _)
  have hR₁ := hR.mono (le_max_left c₁ 729)
  have h_step_46413 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  obtain ⟨aux_sym_2506, h_step_42453⟩ := hK hN hR₁ h_step_894 (by linarith) J₂
  have h_step_23650 : 1 ≤ h := le_trans (one_le_pow₀ aux_sym_9572) hR.env.aux_sym_10381
  have aux_sym_10464 : 1 ≤ sc.T ^ 2 := one_le_pow₀ aux_sym_9572
  have h_step_17208 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have h_step_36435 : 1 ≤ h * sc.T ^ 2 := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_10464
  have h_step_2166 : (Q : ℝ) ≤ Q₂ := by nlinarith [mul_le_mul_of_nonneg_right h_step_36435 h_step_17208]
  have h_step_55097 : sc.τ * Q ≤ sc.τ * Q₂ := mul_le_mul_of_nonneg_left h_step_2166 sc.aux_sym_3445.le
  have h_step_38541 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₂ := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with h_step_29079 | h_step_29079
    · have h_step_23329 : sc.T ≤ sc.T ^ 2 := by nlinarith
      have : 10 * sc.Y ^ sc.n * sc.T ≤ 10   * sc.Y ^ sc.n * sc.T ^ 2 :=
        mul_le_mul_of_nonneg_left h_step_23329 (by positivity)
      linarith
    · have h1 : 10 * sc.Y ^ sc.n * sc.T < 0 := by nlinarith
      have h2 : 0 ≤ sc.τ * Q₂ := mul_nonneg sc.aux_sym_3445.le (Nat.cast_nonneg _)
      linarith
  have h_step_34759 : Real.log h_step_49424 ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [hR.fld_2164]
  have hA : AuxNs2909 A := AuxNs207.aux_lem_24513 AuxNs207.aux_lem_22755 _ hU
  have hl := AuxNs3795.sqrt_sum_le_of_log_lem hN aux_sym_9897 hR.env.aux_sym_2731 J₂ aux_sym_2506 h_step_42453 h_step_24491 h_step_38541 h_step_34759 v A hA
  have h_step_22640 : (aux_sym_3513 β r : ℝ) ≠ 0 := by positivity
  have hδ : (aux_sym_3513 β r : ℝ) * aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) / (aux_sym_3513 β r : ℝ) =
      aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by field_simp
  have h_step_8262 := AuxNs5561.sqrt_le_lem_86 aux_sym_9572 hR.env.aux_sym_2731
  have h_step_18935 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := by unfold aux_sym_7357.aux_decl_302; positivity
  have h_step_19311 : aux_sym_7357.aux_decl_302 sc 5 / (aux_sym_3513 β r : ℝ) ≤ aux_sym_7357.aux_decl_302 sc 5 := div_le_self h_step_18935 h_step_36804
  rw [hδ] at hl
  set G : ℝ := ∑ x : aux_sym_4585 Φ β r, integralNnrealFinsetDef sc.n ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η)
      ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η) with h_step_15761
  set M : ℝ := (Fintype.card (aux_sym_4585 Φ β r) : ℝ) with h_step_20107
  set x₂ : ℝ := aux_sym_2804 ((aux_sym_9018 (some (auxDef_8627 v)) Q₂ (AuxStruct302.aux_decl_151 fun x => (J₂ x).toAuxStruct96.toAuxStruct302)).Y A) with hx₂
  have ha : Real.sqrt G - 2 * aux_sym_7357.aux_decl_302 sc 5 ≤ x₂ := by linarith
  have hs := AuxNs3795.aux_le_lem_9011 (Real.sqrt_nonneg G) (by positivity) ha
  rw [Real.sq_sqrt h_step_41509] at hs
  have hB : G ≤ Θ * M := AuxNs3795.card_sum_le_lem_11 hR J
  have h_step_23845 : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hR.fld_2346
  have hM1 : (1 : ℝ) ≤ M := by
    rw [h_step_20107]
    exact_mod_cast Fintype.card_pos
  have hsN : Real.sqrt G ≤ (1 + Θ) * M := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have h_step_15447 : Θ * aux_sym_7357.aux_decl_302 sc 5 ≤ aux_sym_7357.aux_decl_302 sc 6 ^ 2 :=
    AuxNs3795.aux_le_lem_4559 (le_max_right _ _) hR.env.fld_1300
  have h_step_1224 : aux_sym_7357.aux_decl_302 sc 5 ≤ aux_sym_7357.aux_decl_302 sc 6 ^ 2 := by
    have := AuxNs3795.aux_le_lem_4559 (Θ := 1) (sc := sc) (c := 729) le_rfl (by rw [one_pow]; exact aux_sym_9572)
    simpa using this
  have h_step_2030 : 2 * Real.sqrt G * (2 * aux_sym_7357.aux_decl_302 sc 5) ≤ 8 * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M := by
    have h3 : 2 * Real.sqrt G * (2 * aux_sym_7357.aux_decl_302 sc 5) ≤ 2 * ((1 + Θ) * M) * (2 * aux_sym_7357.aux_decl_302 sc 5) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 : 2 * ((1 + Θ) * M) * (2 * aux_sym_7357.aux_decl_302 sc 5) = 4 * M * (aux_sym_7357.aux_decl_302 sc 5 + Θ * aux_sym_7357.aux_decl_302 sc 5) := by ring
    have h5 : 4 * M * (aux_sym_7357.aux_decl_302 sc 5 + Θ * aux_sym_7357.aux_decl_302 sc 5) ≤ 4 * M * (2 * aux_sym_7357.aux_decl_302 sc 6 ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have aux_sym_10106 : 4 * M * (2 * aux_sym_7357.aux_decl_302 sc 6 ^ 2) = 8 * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M := by ring
    linarith
  linarith

end aux_sym_10207.AuxNs200.AuxNs6849.AuxNs682

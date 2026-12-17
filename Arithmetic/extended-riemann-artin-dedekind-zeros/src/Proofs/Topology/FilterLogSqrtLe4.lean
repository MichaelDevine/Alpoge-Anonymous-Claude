module
public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Finset.SqrtNnrealFinset
public import Proofs.Measure.MeasureDistLogLe8
public import Proofs.General.SqrtNnrealLe5
public import Proofs.Measure.MeasureZmodFilter45
public import Proofs.Measure.MeasureDistSqrt2


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs6768

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.Filter aux_sym_10207.AuxNs829

open Classical

set_option maxHeartbeats 800000 in
theorem aux_le_lem_10671 (hH : expNnrealDef_4) (hT : aux_sym_10207.AuxNs77.zmodExpLogDef_2) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (aux_sym_491 : ℕ) (D R o ε U δ : ℝ),
    AuxNs4777.LogStruct9 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → expDef_21 η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ aux_sym_491 →
    (aux_sym_491 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    aux_sym_7357.auxDef_12108 sc →
    ∀ S : AuxStruct309 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ Q₁ : ℕ) [NeZero Q₀] [NeZero Q₁], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → (q : ℝ) * sc.T ^ 10 ≤ Q₁ →
      (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ → Real.log Q₁ ≤ U →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ J : ∀ a : σ₀, w.AuxNs3805 sc Q₁ ((aux_sym_2427.aux_decl_583 (g a)).aux_sym_3831 h η),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ v : AuxNs269, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      Le (zmodDef_292 (Q := fun _ : σ₀ × Fin (r + 1) => Q₀) (q := fun _ => q'))
        (AuxStruct302.smul (aux_sym_4323 v) (aux_sym_86.aux_sym_201 (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0 (nnrealDef_57 r (AuxStruct302.aux_decl_151 fun a => (J a).toAuxStruct96.toAuxStruct302)))) (AuxStruct302.smul (aux_sym_4323 v) (aux_sym_86.aux_sym_201 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (nnrealDef_57 r S.st.y)))
        ((C * r * δ + C * r ^ 2 * o) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 3 + Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 10) := by
  refine ⟨0, fun ce _ => ⟨12, fun C hC A => ?_⟩⟩
  obtain ⟨c₁, hc₁⟩ := SqrtNnrealNs5.sqrt_le_lem_100 A
  refine ⟨max c₁ 1000, fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ aux_sym_491 D R o ε U δ h_step_55044 h_step_49494 hr1 hrm hmn h_step_29959 h_step_25833 h_step_21851 h_step_55426 h_step_7959 hq'
    h_step_32113 h_step_23884 hε0 aux_sym_3785 hD0 hD1 hR1 aux_sym_8036 h_step_6475 h_step_6791 aux_sym_6035 aux_sym_8118 aux_sym_3777 hT S Q₀ Q₁ _ _ h_step_38679 hQ₁ h_step_20203 hlo h_step_19924 h_step_6634 J R' h_step_17547
    h_step_3500 v aux_sym_6589
  have hΘ : 100 ≤ Θ := h_step_49494.ge
  have h_step_41210 : Θ ^ c ≤ sc.T := h_step_49494.pow_le
  have h_step_45788 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ Θ := h_step_49494.names
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_4786 : (0 : ℝ) ≤ sc.T := by linarith
  have h_step_29575 : (1000 : ℝ) ≤ c := by exact_mod_cast le_trans (le_max_right c₁ 1000) hc
  have aux_sym_7601 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0] at h_step_29575
      norm_num at h_step_29575
    have h1 : Θ ≤ sc.T ^ ((c : ℝ)⁻¹) := by
      calc Θ = (Θ ^ c) ^ ((c : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by linarith) hc0).symm
        _ ≤ sc.T ^ ((c : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg (by linarith) _) h_step_41210 (by positivity)
    refine le_trans h1 (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 ?_)
    rw [one_div]
    exact inv_anti₀ (by norm_num) h_step_29575
  have h_step_51316 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg aux_sym_4786 _
  have h_step_10463 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hcard : Fintype.card (σ₀ × Fin (r + 1)) = Fintype.card σ₀ * (r + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have h_step_19439 : 0 < Fintype.card σ₀ := Fintype.card_pos
  have hrM : r + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [hcard]
    exact Nat.le_mul_of_pos_left (r + 1) h_step_19439
  have h_step_32357 : Fintype.card σ₀ ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [hcard]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
  have h_step_26114 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans h_step_45788 aux_sym_7601
  have h_step_23777 : (Fintype.card σ₀ : ℝ) ≤ Fintype.card (σ₀ × Fin (r + 1)) := by exact_mod_cast h_step_32357
  have h_step_23468 : (r : ℝ) + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by exact_mod_cast hrM
  have h_step_52940 : (Fintype.card σ₀ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans h_step_23777 h_step_26114
  have h_step_22898 : Real.log Q₁ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_35393 : 0 ≤ Real.log Q₁ := by
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q₁)
  have aux_sym_7333 : (0 : ℝ) ≤ Fintype.card (σ₀ × Fin (r + 1)) := Nat.cast_nonneg _
  have h1 := S.abv (fun _ => Q₁) (fun _ => hQ₁) (fun _ => ⟨hlo, h_step_19924⟩) J
  have h2 := SqrtNnrealNs4.aux_lem_21603 r aux_sym_6035 h1
  have hS' : (Fintype.card σ₀ : ℝ) * Real.log Q₁ ≤ Fintype.card (σ₀ × Fin (r + 1)) * sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right h_step_23777 h_step_35393) (mul_le_mul_of_nonneg_left h_step_22898 aux_sym_7333)
  have aux_sym_3024 := MeasureDistNs2.sqrt_card_of_log_lem_7 hT r h_step_52940 h_step_22898 J hS'
  have hv' : ∀ u : ℤ, v = some u → |u| ≤ 2 := by
    intro u hu
    rcases aux_sym_6589 with h' | h' | h'
    · rw [h'] at hu
      cases hu
      norm_num
    · rw [h'] at hu
      cases hu
      norm_num
    · rw [h'] at hu
      cases hu
  have h_step_19795 : ((aux_sym_4323 v : ℝ≥0) : ℝ) ≤ 4 := by
    cases v with
    | none => simp [aux_sym_4323]
    | some u =>
      show ((aux_sym_4323 (some u) : ℝ≥0) : ℝ) ≤ 4
      simp only [aux_sym_4323]
      norm_num
  have hρ : (r : ℝ) + ((0 : ℝ≥0) : ℝ) ≤ sc.T := by
    rw [NNReal.coe_zero, add_zero]
    linarith
  have h_step_23361 : Real.log (∏ _α : σ₀ × Fin (r + 1), (Q₁ : ℝ)) ≤
      Fintype.card (σ₀ × Fin (r + 1)) * sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
    exact mul_le_mul_of_nonneg_left h_step_22898 aux_sym_7333
  have aux_sym_2708 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have h_step_53183 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have hQ' : ∀ _α : σ₀ × Fin (r + 1), (q' : ℝ) * sc.T ^ 4 ≤ Q₀ := fun _ =>
    le_trans (mul_le_mul_of_nonneg_left aux_sym_2708 h_step_53183) h_step_38679
  have hq3 : ∀ _α _β : σ₀ × Fin (r + 1), 3 ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 4 ≤ q := by
    intro _ _
    have hk : (0 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) * q' := by positivity
    have := mul_le_mul_of_nonneg_left aux_sym_2708 hk
    calc 3 ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 4 ≤ 3 ^ r * ((r : ℝ) + 1) * q' * sc.T ^ 10 := this
      _ = (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ q := h_step_55426
  have aux_sym_5417 : Real.log (∏ _α : σ₀ × Fin (r + 1), (Q₀ : ℝ)) + Real.log (∏ _α : σ₀ × Fin (r + 1), (Q₁ : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, Finset.prod_const, Finset.card_univ, Real.log_pow,
      ← mul_add]
    have h_step_22516 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * (Real.log Q₀ + Real.log Q₁) ≤
        sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
      have hx : Real.log Q₀ + Real.log Q₁ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
      exact le_trans (mul_le_mul_of_nonneg_left hx aux_sym_7333) (mul_le_mul_of_nonneg_right h_step_26114 h_step_51316)
    refine le_trans h_step_22516 ?_
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h3 := aux_sym_86.of_zmod_log_lem_5 (Φ := σ₀) (r := r) (Q := fun _ => Q₁) (q := fun _ => q) (Q' := fun _ => Q₀)
    (q' := fun _ => q') hT v hv' 0 hρ _ _ h2 aux_sym_3024 h_step_23361 hQ' hq3 aux_sym_5417 h_step_26114
  have h4 := aux_lem_6993 h3 (aux_sym_4323 v)
  refine aux_lem_29511 h4 ?_
  have hX : 0 ≤ (r : ℝ) * δ * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg r) aux_sym_6035) (Real.sqrt_nonneg _)
  have he1 : 0 ≤ aux_sym_7357.aux_decl_302 sc 1 := Real.rpow_nonneg aux_sym_4786 _
  have h_step_18935 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := Real.rpow_nonneg aux_sym_4786 _
  have hκ : 0 ≤ aux_sym_406 (sc.T ^ (-3 : ℝ)) ((Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * sc.T ^ (1 / 1000 : ℝ)) :=
    Real.sqrt_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_step_4308 : 0 ≤ ((r : ℝ) + 1) * r * (aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card σ₀)) +
      8 * ((r : ℝ) + 1) * r * aux_sym_406 (sc.T ^ (-3 : ℝ)) ((Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * sc.T ^ (1 / 1000 : ℝ)) +
      aux_sym_7357.aux_decl_302 sc 5 := by
    have ha : 0 ≤ ((r : ℝ) + 1) * r := mul_nonneg (by linarith) hr0
    exact add_nonneg (add_nonneg (mul_nonneg ha (mul_nonneg he1 (Real.sqrt_nonneg _)))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hr0) hκ)) h_step_18935
  have aux_sym_4595 := hc₁ c (le_trans (le_max_left c₁ 1000) hc) Θ sc (Fintype.card (σ₀ × Fin (r + 1))) r
    (Fintype.card σ₀) hT hΘ h_step_41210 h_step_45788 hrM h_step_32357
  have h_step_45487 := mul_le_mul_of_nonneg_right h_step_19795 (add_nonneg hX h_step_4308)
  have hCX := mul_nonneg (sub_nonneg.mpr hC) hX
  have hY : 0 ≤ C * r ^ 2 * o * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hr0 2)) h_step_6475) (Real.sqrt_nonneg _)
  linarith [h_step_45487, hCX, hY, aux_sym_4595]

end aux_sym_10207.AuxNs259.AuxNs6768

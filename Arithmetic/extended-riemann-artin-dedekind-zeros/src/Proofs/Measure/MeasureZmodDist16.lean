module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureLogSqrtLe7
public import Proofs.Measure.MeasureZmodFilter46
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Finset.LogSqrtNnrealLe2
public import Proofs.Measure.MeasureZmodDistLe54
public import Proofs.Measure.MeasureDistLog9

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs6849.AuxNs682

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

def distLogSqrtDef_3 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_38513 US zc : ℝ} {aux_sym_3342 Q h_step_49424 Q₂ aux_sym_4692 : ℕ} [NeZero aux_sym_3342] [NeZero Q] [NeZero h_step_49424] [NeZero Q₂] [NeZero aux_sym_4692],
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q ≤ aux_sym_3342 → 4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q₂ ≤ h_step_49424 →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h * sc.T ^ 2 * Q ≤ Q₂ →
    h_step_38513 ≤ Real.log aux_sym_3342 → Real.log aux_sym_3342 ≤ US → h_step_38513 ≤ Real.log h_step_49424 → Real.log h_step_49424 + 10 * Real.log sc.T ≤ US →
    ∀ J : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η), ∀ J₂ : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc h_step_49424 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η),
      ∀ (v : Fin 3) (A : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q₂) (B' : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q)
          (Z : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => aux_sym_4692), AuxNs2909 (fun o => (A o, (B' o, Z o))) →
          dist (((aux_sym_9018 (some (auxDef_8627 v)) Q₂ (AuxStruct302.aux_decl_151 fun x => (J₂ x).toAuxStruct96.toAuxStruct302)).Y A) ⊞₂ ((aux_sym_9018 (some (auxDef_8627 v)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodDef_292 (B' o) (Z o)))) (((aux_sym_9018 (some (auxDef_8627 v)) Q₂ (AuxStruct302.aux_decl_151 fun x => (J₂ x).toAuxStruct96.toAuxStruct302)).Y A) ⊞₂ ((aux_sym_9018 (some (auxDef_8627 v)) Q₂ (AuxStruct302.aux_decl_151 fun x => (J₂ x).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodDef_292 (A o) (zmodDef_292 (B' o) (Z o))))) ≤ C * aux_sym_7357.aux_decl_302 sc 5 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r) : ℝ)

set_option maxHeartbeats 800000 in
theorem aux_sym_4519 : distLogSqrtDef_3 := by
  obtain ⟨aux_sym_1123, hK⟩ := aux_sym_10207.AuxNs200.AuxNs1422.log_sqrt_le_lem_62
  obtain ⟨aux_sym_6792, CP, hP⟩ := AuxNs6500.aux_lem_7574
  refine ⟨max aux_sym_1123 aux_sym_6792, 4 + |CP|, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc aux_sym_3342 Q h_step_49424 Q₂ aux_sym_4692 _ _ _ _ _ hN hR h_step_31429 h_step_24491 hY h_step_2166 hl h_step_50655 hl₂ h_step_1485
    J J₂ v A B' Z hU
  have hRK := hR.mono (le_max_left aux_sym_1123 aux_sym_6792)
  have h_step_33053 := hR.mono (le_max_right aux_sym_1123 aux_sym_6792)
  have aux_sym_9897 : aux_sym_7357.auxDef_12108 sc := hR.env.aux_sym_4140
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_9897.1
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_40821 : Real.log h_step_49424 ≤ US := by linarith
  set B : aux_sym_1797 → aux_sym_5838.Box (fun _ : aux_sym_4585 Φ β r => Q) := fun o => zmodDef_292 (B' o) (Z o) with h_step_18648
  have hAB : AuxNs2909 fun o => (A o, B o) := by
    let e : (aux_sym_5838.Box (fun _ : aux_sym_4585 Φ β r => Q₂)) × ((aux_sym_5838.Box (fun _ : aux_sym_4585 Φ β r => Q)) ×
        (aux_sym_5838.Box (fun _ : aux_sym_4585 Φ β r => aux_sym_4692))) ≃
        ((aux_sym_5838.Box (fun _ : aux_sym_4585 Φ β r => Q₂)) × (aux_sym_5838.Box (fun _ : aux_sym_4585 Φ β r => Q))) ×
          (aux_sym_5838.Box (fun _ : aux_sym_4585 Φ β r => aux_sym_4692)) :=
      { toFun := fun p => ((p.1, zmodDef_292 p.2.1 p.2.2), p.2.2)
        invFun := fun p => (p.1.1, (fun α => p.1.2 α - ((p.2 α).val : ZMod Q), p.2))
        left_inv := fun p => Prod.ext rfl (Prod.ext (funext fun α => by simp [zmodDef_292]) rfl)
        right_inv := fun p => Prod.ext (Prod.ext rfl (funext fun α => by simp [zmodDef_292])) rfl }
    have h2 : AuxNs2909 fun o => ((A o, B o), Z o) := AuxNs2909.comp hU (aux_sym_1256.aux_lem_18682 e)
    exact ((aux_sym_3104 (E := fun o => (A o, B o)) (E' := Z)).1 h2).1
  have hA : AuxNs2909 A := ((aux_sym_3104 (E := A) (E' := B)).1 hAB).1
  have hB : AuxNs2909 B := ((aux_sym_3104 (E := A) (E' := B)).1 hAB).2.1
  have hAB' : AuxNs2909 fun o => zmodDef_292 (A o) (B o) :=
    of_zmod_lem_179 hAB (fun b : aux_sym_5838.Box (fun _ : aux_sym_4585 Φ β r => Q) => fun α => ((b α).val : ZMod Q₂))
  by_cases aux_sym_7333 : Fintype.card (aux_sym_4585 Φ β r) = 0
  · haveI : IsEmpty (aux_sym_4585 Φ β r) := Fintype.card_eq_zero_iff.mp aux_sym_7333
    rw [AuxNs1530.aux_eq_zero_lem_896 _ A hA, AuxNs1530.aux_eq_zero_lem_896 _ B hB,
      AuxNs1530.aux_eq_zero_lem_896 _ _ hAB', dist_self]
    simp [aux_sym_7333]
  have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr aux_sym_7333)
  obtain ⟨aux_sym_2506, h_step_36052⟩ := hK hN hRK hl h_step_50655 J
  obtain ⟨h_step_13851, h_step_36401⟩ := hK hN hRK hl₂ h_step_40821 J₂
  clear hK
  have hρ : ((aux_sym_3513 β r : ℝ≥0) : ℝ) ≠ 0 := by
    have : aux_sym_3513 β r ≠ 0 := by
      unfold aux_sym_3513
      have := hN.fld_2639
      omega
    exact_mod_cast this
  have h_step_42453 : ∀ {q h_step_48872 : ℕ} [NeZero q] [NeZero h_step_48872]
      (h_step_20908 : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc h_step_48872 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η))
      (h_step_55295 : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc h_step_48872 (aux_sym_10207.AuxNs200.AuxNs1422.aux_sym_8570 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))),
      AuxNs207.aux_sym_7087 (AuxStruct302.smul (aux_sym_3513 β r : ℝ≥0) (AuxStruct302.aux_decl_151 fun x => (h_step_20908 x).toAuxStruct96.toAuxStruct302)) (aux_sym_86.zmodNnrealDef_29 (2 * r : ℝ≥0) h_step_55295)
          ((aux_sym_3513 β r : ℝ) * aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))) →
        AuxNs207.aux_sym_7087 (aux_sym_9018 (Φ := Φ) (β := β) (r := r) (some (auxDef_8627 v)) q (AuxStruct302.aux_decl_151 fun x => (h_step_20908 x).toAuxStruct96.toAuxStruct302))
          (AuxStruct302.smul ((aux_sym_3513 β r : ℝ≥0)⁻¹)
            (aux_sym_86.aux_sym_201 (fun _ : aux_sym_4585 Φ β r => q) (some (auxDef_8627 v)) (2 * r : ℝ≥0) (aux_sym_86.zmodNnrealDef_29 (2 * r : ℝ≥0) h_step_55295)))
          (aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))) := by
    intro q h_step_48872 _ _ h_step_20908 h_step_55295 h_step_53014 X hX
    have hn := AuxNs207.aux_sym_7087.smul ((aux_sym_3513 β r : ℝ≥0)⁻¹)
      (aux_sym_86.of_zmod_nnreal_lem_5 (q' := fun _ : aux_sym_4585 Φ β r => q) (some (auxDef_8627 v)) (2 * r : ℝ≥0) h_step_53014)
    have h_step_54782 : (aux_sym_3513 β r : ℝ) ≠ 0 := by exact_mod_cast hρ
    refine (hn X hX).trans (le_of_eq ?_)
    rw [NNReal.coe_inv, NNReal.coe_natCast, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ h_step_54782, one_mul]
  have hS := hP hN h_step_33053 h_step_31429 h_step_24491 hY h_step_2166 hl h_step_50655 hl₂ h_step_40821 aux_sym_2506 h_step_13851 v A B hAB
  clear hP
  set h_step_6017 : ℝ≥0 := (aux_sym_3513 β r : ℝ≥0)⁻¹ with h_step_31008
  set x₂ := (aux_sym_86.aux_sym_201 (fun _ : aux_sym_4585 Φ β r => Q₂) (some (auxDef_8627 v)) (2 * r : ℝ≥0) (aux_sym_86.zmodNnrealDef_29 (2 * r : ℝ≥0) h_step_13851)).Y A
  set y₁ := (aux_sym_86.aux_sym_201 (fun _ : aux_sym_4585 Φ β r => Q) (some (auxDef_8627 v)) (2 * r : ℝ≥0) (aux_sym_86.zmodNnrealDef_29 (2 * r : ℝ≥0) aux_sym_2506)).Y B
  set y₂ := (aux_sym_86.aux_sym_201 (fun _ : aux_sym_4585 Φ β r => Q₂) (some (auxDef_8627 v)) (2 * r : ℝ≥0)
    (aux_sym_86.zmodNnrealDef_29 (2 * r : ℝ≥0) h_step_13851)).Y (fun o => zmodDef_292 (A o) (B o))
  have h_step_36804 : (h_step_6017 : ℝ) ≤ 1 := by
    rw [h_step_31008, NNReal.coe_inv]
    refine inv_le_one_of_one_le₀ ?_
    have : 1 ≤ aux_sym_3513 β r := by
      unfold aux_sym_3513
      have := hN.fld_2639
      omega
    exact_mod_cast this
  have hmid : dist (h_step_6017 • x₂ ⊞₂ h_step_6017 • y₁) (h_step_6017 • x₂ ⊞₂ h_step_6017 • y₂) ≤ |CP| * aux_sym_7357.aux_decl_302 sc 5 := by
    rw [← aux_sym_10020.aux_sym_7451, ← aux_sym_10020.aux_sym_7451, aux_sym_10020.aux_sym_9889]
    have h0 : 0 ≤ dist (x₂ ⊞₂ y₁) (x₂ ⊞₂ y₂) := dist_nonneg
    calc (h_step_6017 : ℝ) * dist (x₂ ⊞₂ y₁) (x₂ ⊞₂ y₂) ≤ 1 * dist (x₂ ⊞₂ y₁) (x₂ ⊞₂ y₂) :=
          mul_le_mul_of_nonneg_right h_step_36804 h0
      _ ≤ CP * aux_sym_7357.aux_decl_302 sc 5 := by rw [one_mul]; exact hS
      _ ≤ |CP| * aux_sym_7357.aux_decl_302 sc 5 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by linarith) _)
  have h_step_7494 : aux_sym_7357.aux_decl_302 sc 1 ≤ aux_sym_7357.aux_decl_302 sc 5 := by
    unfold aux_sym_7357.aux_decl_302
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_18935 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := Real.rpow_nonneg (by linarith) _
  set M := Real.sqrt (Fintype.card (aux_sym_4585 Φ β r) : ℝ) with hM
  set a := (aux_sym_9018 (Φ := Φ) (β := β) (r := r) (some (auxDef_8627 v)) Q₂ (AuxStruct302.aux_decl_151 fun x => (J₂ x).toAuxStruct96.toAuxStruct302)).Y A
    with ha
  set b := (aux_sym_9018 (Φ := Φ) (β := β) (r := r) (some (auxDef_8627 v)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)).Y B
    with hb
  set c := (aux_sym_9018 (Φ := Φ) (β := β) (r := r) (some (auxDef_8627 v)) Q₂ (AuxStruct302.aux_decl_151 fun x => (J₂ x).toAuxStruct96.toAuxStruct302)).Y
    (fun o => zmodDef_292 (A o) (B o)) with hc
  have n₁ : dist b (h_step_6017 • y₁) ≤ aux_sym_7357.aux_decl_302 sc 1 * M := h_step_42453 J aux_sym_2506 h_step_36052 B hB
  have n₂ : dist a (h_step_6017 • x₂) ≤ aux_sym_7357.aux_decl_302 sc 1 * M := h_step_42453 J₂ h_step_13851 h_step_36401 A hA
  have n₃ : dist c (h_step_6017 • y₂) ≤ aux_sym_7357.aux_decl_302 sc 1 * M := h_step_42453 J₂ h_step_13851 h_step_36401 _ hAB'
  have h_step_45233 : aux_sym_7357.aux_decl_302 sc 1 * M ≤ aux_sym_7357.aux_decl_302 sc 5 * M := mul_le_mul_of_nonneg_right h_step_7494 (Real.sqrt_nonneg _)
  have aux_sym_6491 : |CP| * aux_sym_7357.aux_decl_302 sc 5 ≤ |CP| * (aux_sym_7357.aux_decl_302 sc 5 * M) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right h_step_18935 hM1) (abs_nonneg _)
  have hsplit : (4 + |CP|) * aux_sym_7357.aux_decl_302 sc 5 * M = 4 * (aux_sym_7357.aux_decl_302 sc 5 * M) + |CP| * (aux_sym_7357.aux_decl_302 sc 5 * M) := by ring
  calc dist (a ⊞₂ b) (a ⊞₂ c)
      ≤ dist (a ⊞₂ b) (h_step_6017 • x₂ ⊞₂ h_step_6017 • y₁) + dist (h_step_6017 • x₂ ⊞₂ h_step_6017 • y₁) (h_step_6017 • x₂ ⊞₂ h_step_6017 • y₂) +
          dist (h_step_6017 • x₂ ⊞₂ h_step_6017 • y₂) (a ⊞₂ c) := dist_triangle4 _ _ _ _
    _ ≤ (dist a (h_step_6017 • x₂) + dist b (h_step_6017 • y₁)) + |CP| * aux_sym_7357.aux_decl_302 sc 5 +
          (dist (h_step_6017 • x₂) a + dist (h_step_6017 • y₂) c) :=
        add_le_add_three (aux_sym_10020.dist_lem_19 _ _ _ _) hmid (aux_sym_10020.dist_lem_19 _ _ _ _)
    _ ≤ (4 + |CP|) * aux_sym_7357.aux_decl_302 sc 5 * M := by
        rw [dist_comm (h_step_6017 • x₂) a, dist_comm (h_step_6017 • y₂) c, hsplit]
        linarith

end aux_sym_10207.AuxNs200.AuxNs6849.AuxNs682

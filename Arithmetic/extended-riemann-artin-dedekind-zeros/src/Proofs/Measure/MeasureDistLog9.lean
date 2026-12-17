module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureLogSqrtLe7
public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Measure.MeasureFilterLog6
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodFilterLe3
public import Proofs.Measure.MeasurableMeasureNnreal4
public import Proofs.Measure.MeasureMatrixDetEq16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs6849.AuxNs682.AuxNs6500

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

private theorem of_nnreal_lem_206 {n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : aux_sym_9833.AuxNs5949 n b) (t : ℝ≥0) :
    aux_sym_9833.AuxNs5949 n (t • b) := by
  obtain ⟨hm, ⟨B, hB⟩, ha, hz⟩ := hb
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (ha m μ) (by positivity)
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

private theorem aux_le_lem_10044 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) : (4 : ℝ) ≤ T ^ ((1 : ℝ) / 2000) := by
  have h1 : (4 : ℝ) ^ (2000 : ℕ) ≤ T :=
    le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (4 : ℝ) ≤ 10) 2000)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 2000 ≤ 5000))) hT
  have h2 : ((4 : ℝ) ^ (2000 : ℕ)) ^ ((1 : ℝ) / 2000) = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  calc (4 : ℝ) = ((4 : ℝ) ^ (2000 : ℕ)) ^ ((1 : ℝ) / 2000) := h2.symm
    _ ≤ T ^ ((1 : ℝ) / 2000) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)

private theorem aux_le_lem_1697 {x T : ℝ} (hx : 0 ≤ x) (h : x ^ 2000 ≤ T) : x ≤ T ^ ((1 : ℝ) / 2000) := by
  have := Real.rpow_le_rpow (pow_nonneg hx 2000) h (by norm_num : (0 : ℝ) ≤ 1 / 2000)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hx, show ((2000 : ℕ) : ℝ) * (1 / 2000) = 1 by norm_num,
    Real.rpow_one] at this

private theorem aux_eq_lem_675 {T : ℝ} (hT : 0 ≤ T) : T ^ ((1 : ℝ) / 1000) = (T ^ ((1 : ℝ) / 2000)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT]
  norm_num

private theorem aux_le_lem_864 {sc : AuxStruct286} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : aux_sym_7357.aux_decl_302 sc 5 ≤ 1 / 10 := by
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h1 : (10 : ℝ) ^ (243 : ℕ) ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 243 ≤ 5000)) hT
  have h2 : ((10 : ℝ) ^ (243 : ℕ)) ^ ((1 / 3 : ℝ) ^ 5) = 10 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h_step_42554 : (10 : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 5) := by
    calc (10 : ℝ) = ((10 : ℝ) ^ (243 : ℕ)) ^ ((1 / 3 : ℝ) ^ 5) := h2.symm
      _ ≤ sc.T ^ ((1 / 3 : ℝ) ^ 5) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have h3 : (sc.T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h_step_42554
  rw [aux_sym_7357.aux_decl_302, Real.rpow_neg aux_sym_4786.le]
  linarith

def distLogNnrealDef_5 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_38513 US zc : ℝ} {aux_sym_3342 Q h_step_49424 Q₂ : ℕ} [NeZero aux_sym_3342] [NeZero Q] [NeZero h_step_49424] [NeZero Q₂],
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q ≤ aux_sym_3342 → 4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q₂ ≤ h_step_49424 →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h * sc.T ^ 2 * Q ≤ Q₂ →
    h_step_38513 ≤ Real.log aux_sym_3342 → Real.log aux_sym_3342 ≤ US → h_step_38513 ≤ Real.log h_step_49424 → Real.log h_step_49424 ≤ US →
    ∀ (J : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 (aux_sym_10207.AuxNs200.AuxNs1422.aux_sym_8570 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)))
      (J₂ : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc h_step_49424 (aux_sym_10207.AuxNs200.AuxNs1422.aux_sym_8570 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (v : Fin 3)
      (B₂ : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q₂) (B : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q),
      AuxNs2909 (fun o => (B₂ o, B o)) →
      dist ((aux_sym_86.aux_sym_201 (fun _ : aux_sym_4585 Φ β r => Q₂) (some (auxDef_8627 v)) (2 * r : ℝ≥0)
              (aux_sym_86.zmodNnrealDef_29 (2 * r : ℝ≥0) J₂)).Y B₂ ⊞₂
            (aux_sym_86.aux_sym_201 (fun _ : aux_sym_4585 Φ β r => Q) (some (auxDef_8627 v)) (2 * r : ℝ≥0)
              (aux_sym_86.zmodNnrealDef_29 (2 * r : ℝ≥0) J)).Y B)
        ((aux_sym_86.aux_sym_201 (fun _ : aux_sym_4585 Φ β r => Q₂) (some (auxDef_8627 v)) (2 * r : ℝ≥0)
              (aux_sym_86.zmodNnrealDef_29 (2 * r : ℝ≥0) J₂)).Y B₂ ⊞₂
            (aux_sym_86.aux_sym_201 (fun _ : aux_sym_4585 Φ β r => Q₂) (some (auxDef_8627 v)) (2 * r : ℝ≥0)
              (aux_sym_86.zmodNnrealDef_29 (2 * r : ℝ≥0) J₂)).Y (fun o => zmodDef_292 (B₂ o) (B o))) ≤ C * aux_sym_7357.aux_decl_302 sc 5

theorem aux_lem_7574 : distLogNnrealDef_5 := by
  refine ⟨2000, 25, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc aux_sym_3342 Q h_step_49424 Q₂ _ _ _ _ hN hR h_step_31429 h_step_24491 h_step_30366 h_step_2166 hlo aux_sym_10764 h_step_43926 h_step_14052
    J J₂ v B₂ B hB
  have hT := hR.env.aux_sym_4140
  have aux_sym_8951 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_8951
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_6837 := aux_le_lem_10044 aux_sym_8951
  have hε := aux_le_lem_864 aux_sym_8951
  clear aux_sym_8951
  have hss := aux_eq_lem_675 aux_sym_4786.le
  have h_step_23845 : (0 : ℝ) ≤ Θ := le_trans (Nat.cast_nonneg _) hR.fld_2346
  have h_step_49391 : Θ ≤ sc.T ^ ((1 : ℝ) / 2000) := aux_le_lem_1697 h_step_23845 hR.env.fld_1300
  have h_step_12771 : (r : ℝ) ≤ aux_sym_637 β r := by
    have h_step_14821 : (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hN.fld_2271]
      linarith [mul_le_mul_of_nonneg_left (show β ≤ 60 by linarith [hN.fld_1526]) (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    exact h_step_14821.trans (Nat.le_ceil _)
  have hr1 : (aux_sym_637 β r : ℝ) ≤ sc.T ^ ((1 : ℝ) / 2000) := hR.fld_2346.trans h_step_49391
  have hsq : 3 * sc.T ^ ((1 : ℝ) / 2000) + 1 ≤ (sc.T ^ ((1 : ℝ) / 2000)) ^ 2 := by
    rw [sq]
    have := mul_le_mul_of_nonneg_right h_step_6837 (show (0 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 2000) by linarith)
    linarith
  have hc : ((1 : ℝ≥0) : ℝ) + aux_sym_637 β r + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ ((1 : ℝ) / 1000) := by
    rw [hss]
    push_cast
    linarith
  have hρ : (aux_sym_637 β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ ((1 : ℝ) / 1000) := by
    have : (0 : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by positivity
    linarith
  have hM : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ sc.T ^ ((1 : ℝ) / 1000) := hR.env.aux_sym_2731
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := le_trans aux_sym_9572 sc.aux_sym_10381
  have hΛ : sc.G ^ 1000 ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ aux_sym_4939 (by norm_num)) hR.env.fld_2092
  have hh : 0 < h := hN.h_pos
  have h_step_31128 : 0 < sc.τ := sc.aux_sym_3445
  have h_step_18337 : 1 ≤ h * sc.τ :=
    calc (1 : ℝ) = h * h⁻¹ := (mul_inv_cancel₀ hh.ne').symm
      _ ≤ h * sc.τ := mul_le_mul_of_nonneg_left hR.env.fld_2017 hh.le
  have h_step_23650 : 1 ≤ h := le_trans (one_le_pow₀ aux_sym_9572) hR.env.aux_sym_10381
  have h_step_8187 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q)
  have h_step_2501 : (1 : ℝ) ≤ Q₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q₂)
  have h_step_46730 : (Q : ℝ) ≤ Q₂ :=
    le_trans (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h_step_23650 (one_le_pow₀ aux_sym_9572))) h_step_2166
  have h_step_9247 : (Q : ℝ) ≤ sc.τ / sc.T * Q₂ :=
    calc (Q : ℝ) ≤ sc.T * Q := le_mul_of_one_le_left (by positivity) aux_sym_9572
      _ ≤ (h * sc.τ) * (sc.T * Q) := le_mul_of_one_le_left (by positivity) h_step_18337
      _ = sc.τ / sc.T * (h * sc.T ^ 2 * Q) := by
        rw [div_mul_eq_mul_div, eq_div_iff aux_sym_4786.ne']
        ring
      _ ≤ sc.τ / sc.T * Q₂ := mul_le_mul_of_nonneg_left h_step_2166 (by positivity)
  have h_step_27748 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    have h_step_55097 : 0 ≤ sc.τ * (Q : ℝ) := by positivity
    rcases le_total 0 (10 * sc.Y ^ sc.n) with ha | ha
    · exact (mul_le_mul_of_nonneg_left (le_self_pow₀ aux_sym_9572 (by norm_num : 2 ≠ 0)) ha).trans h_step_30366
    · exact (mul_nonpos_iff.2 (Or.inr ⟨ha, aux_sym_4786.le⟩)).trans h_step_55097
  have hq : 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * Q := by
    rw [div_mul_eq_mul_div, le_div_iff₀ aux_sym_4786]
    exact h_step_27748
  have h_step_47502 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₂ := h_step_27748.trans (mul_le_mul_of_nonneg_left h_step_46730 h_step_31128.le)
  have h_step_22731 : Real.log aux_sym_3342 ≤ sc.T ^ ((1 : ℝ) / 1000) := aux_sym_10764.trans hR.fld_2164
  have h_step_17597 : Real.log h_step_49424 ≤ sc.T ^ ((1 : ℝ) / 1000) := h_step_14052.trans hR.fld_2164
  have hfac : (1 : ℝ) ≤ 4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (by linarith [(Nat.cast_nonneg (aux_sym_637 β r) : (0 : ℝ) ≤ aux_sym_637 β r)])) (one_le_pow₀ aux_sym_9572)
  have h_step_28002 : Real.log Q ≤ sc.T ^ ((1 : ℝ) / 1000) :=
    (Real.log_le_log (by positivity) (le_trans (le_mul_of_one_le_left (by positivity) hfac) h_step_31429)).trans h_step_22731
  have h_step_44418 : Real.log Q₂ ≤ sc.T ^ ((1 : ℝ) / 1000) :=
    (Real.log_le_log (by positivity) (le_trans (le_mul_of_one_le_left (by positivity) hfac) h_step_24491)).trans h_step_17597
  have aux_sym_4030 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4) (aux_sym_637 β r)
  have h3 : 3 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * (Q : ℝ) * sc.T ^ 10 ≤ aux_sym_3342 := by
    have hp : (0 : ℝ) ≤ ((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 * Q := by positivity
    calc 3 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * (Q : ℝ) * sc.T ^ 10 = 3 ^ aux_sym_637 β r * (((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 * Q) := by
          ring
      _ ≤ 4 ^ aux_sym_637 β r * (((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 * Q) := mul_le_mul_of_nonneg_right aux_sym_4030 hp
      _ = 4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q := by ring
      _ ≤ aux_sym_3342 := h_step_31429
  have h_step_52483 : 3 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * (Q₂ : ℝ) * sc.T ^ 10 ≤ h_step_49424 := by
    have hp : (0 : ℝ) ≤ ((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 * Q₂ := by positivity
    calc 3 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * (Q₂ : ℝ) * sc.T ^ 10 = 3 ^ aux_sym_637 β r * (((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 * Q₂) := by
          ring
      _ ≤ 4 ^ aux_sym_637 β r * (((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 * Q₂) := mul_le_mul_of_nonneg_right aux_sym_4030 hp
      _ = 4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q₂ := by ring
      _ ≤ h_step_49424 := h_step_24491
  have aux_sym_6589 : ∀ u : ℤ, some (auxDef_8627 v) = some u → |u| ≤ 2 := by
    intro u hu
    have hu' : u = auxDef_8627 v := (Option.some_injective _ hu).symm
    subst hu'
    fin_cases v <;> norm_num [auxDef_8627]
  have hst : ∀ α : aux_sym_4585 Φ β r, aux_sym_9833.AuxNs5949 sc.n (AuxNs1422.aux_sym_8570 h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) :=
    fun α => MeasurableMeasureNs107.aux_lem_27327 hN hR.r_le _ _
  have hg : ∀ (α : aux_sym_4585 Φ β r) (m : ℕ) (μ : ℝ), AuxNs1422.aux_sym_8570 h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ) m μ ≤ 1 :=
    fun α m μ => MeasurableMeasureNs107.aux_le_lem_6324 hN _ _ m μ
  have h_step_7438 := aux_sym_86.of_log_nnreal_lem_16 (Φ := Φ × Fin (r + 1)) (r := aux_sym_637 β r) (Q := fun _ => h_step_49424)
    (Q' := fun _ => Q₂) (g := fun α : aux_sym_4585 Φ β r => AuxNs1422.aux_sym_8570 h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (auxDef_8627 v)) aux_sym_6589 (2 * r : ℝ≥0) hρ J₂ hst hg (fun _ _ => h_step_52483) (fun _ => h_step_47502) (fun _ => h_step_17597) hM
  have hyS := aux_sym_86.of_log_nnreal_lem_16 (Φ := Φ × Fin (r + 1)) (r := aux_sym_637 β r) (Q := fun _ => aux_sym_3342)
    (Q' := fun _ => Q) (g := fun α : aux_sym_4585 Φ β r => AuxNs1422.aux_sym_8570 h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (auxDef_8627 v)) aux_sym_6589 (2 * r : ℝ≥0) hρ J hst hg (fun _ _ => h3) (fun _ => h_step_27748) (fun _ => h_step_22731) hM
  have h_step_17294 := aux_sym_86.AuxNs4733.of_log_nnreal_lem_15 (Φ := Φ × Fin (r + 1)) (r := aux_sym_637 β r) (Q := fun _ => h_step_49424)
    (Q' := fun _ => Q₂) (g := fun α : aux_sym_4585 Φ β r => AuxNs1422.aux_sym_8570 h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (auxDef_8627 v)) aux_sym_6589 1 (2 * r : ℝ≥0) hc J₂ (fun _ _ => h_step_52483) (fun _ => h_step_47502) (fun _ => h_step_17597) hM
  have h_step_11081 := aux_sym_86.AuxNs4733.of_log_nnreal_lem_15 (Φ := Φ × Fin (r + 1)) (r := aux_sym_637 β r) (Q := fun _ => aux_sym_3342)
    (Q' := fun _ => Q) (g := fun α : aux_sym_4585 Φ β r => AuxNs1422.aux_sym_8570 h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (auxDef_8627 v)) aux_sym_6589 1 (2 * r : ℝ≥0) hc J (fun _ _ => h3) (fun _ => h_step_27748) (fun _ => h_step_22731) hM
  have h_step_23152 : sc.G ^ 20 ≤ sc.G ^ 30 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
  have h_step_37261 := aux_lem_32701 h_step_17294 le_rfl h_step_23152 le_rfl
  have h_step_17719 := aux_lem_32701 h_step_11081 le_rfl h_step_23152 le_rfl
  have h_step_25288 : AuxNs207.AuxNs243 (aux_sym_86.aux_sym_201 (fun _ : aux_sym_4585 Φ β r => Q₂) (some (auxDef_8627 v)) (2 * r : ℝ≥0)
      (aux_sym_86.zmodNnrealDef_29 (2 * r : ℝ≥0) J₂)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := fun X hX => by
    have h := h_step_37261 X hX
    simp only [AuxStruct302.smul] at h
    rwa [one_smul] at h
  have hyR : AuxNs207.AuxNs243 (aux_sym_86.aux_sym_201 (fun _ : aux_sym_4585 Φ β r => Q) (some (auxDef_8627 v)) (2 * r : ℝ≥0)
      (aux_sym_86.zmodNnrealDef_29 (2 * r : ℝ≥0) J)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := fun X hX => by
    have h := h_step_17719 X hX
    simp only [AuxStruct302.smul] at h
    rwa [one_smul] at h
  have aux_sym_10077 : ∀ φ, auxDef_3059 sc.n (aux_sym_86.nnrealDef_5 (2 * r : ℝ≥0)
      (fun α : aux_sym_4585 Φ β r => AuxNs1422.aux_sym_8570 h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) φ) :=
    fun φ i => of_nnreal_lem_206 (hst (φ, i)) _
  have key := MeasureZmodNs60.dist_le_of_zmod_log_lem_4 (σ := aux_sym_4585 Φ β r) (Q := fun _ => Q₂) (q := fun _ => Q) hT
    (τ' := sc.τ / sc.T) (by positivity) (div_le_self h_step_31128.le aux_sym_9572) hM (fun _ => hq) (fun _ => h_step_28002)
    (fun _ => h_step_9247) (fun _ => h_step_44418) hΛ hε (by positivity) ((div_le_one aux_sym_4786).2 aux_sym_9572)
    h_step_25288 hyR h_step_7438 hyS (fun P E E' h_step_266 => AuxNs802.of_zmod_lem_99 P sc.n _ aux_sym_10077 h_step_266 _) hB
  have he1 : aux_sym_7357.aux_decl_302 sc 1 ≤ aux_sym_7357.aux_decl_302 sc 5 :=
    Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_52891 : 1 / sc.T ≤ aux_sym_7357.aux_decl_302 sc 5 := by
    have := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num : (-1 : ℝ) ≤ -((1 / 3 : ℝ) ^ 5))
    rw [Real.rpow_neg_one] at this
    rw [one_div]
    exact this
  refine key.trans ?_
  push_cast
  linarith

end aux_sym_10207.AuxNs200.AuxNs6849.AuxNs682.AuxNs6500

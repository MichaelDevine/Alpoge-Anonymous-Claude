module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureZmodFilter46
public import Proofs.Measure.MeasureMatrixZmodEq17
public import Proofs.Measure.MeasureZmodFilter45
public import Proofs.Measure.MeasureLogNnreal11
public import Proofs.Measure.MeasureZmodDistLe61
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureZmodLogEqZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs6849.AuxNs682

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs200

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]

theorem sum_le_lem_379 {ι : Type} [Fintype ι] (E : ι → aux_sym_1797 → Prop) :
    aux_sym_297 (fun ω => ∃ i, E i ω) ≤ ∑ i, aux_sym_297 (E i) := by
  have h : {ω | ∃ i, E i ω} = ⋃ i ∈ (Finset.univ : Finset ι), {ω | E i ω} := by ext ω; simp
  unfold aux_sym_297
  rw [h]
  exact measureReal_biUnion_finset_le _ _

theorem of_zmod_lem_179 {Δ : Type} [Fintype Δ] {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {A : aux_sym_1797 → ∀ α, ZMod (q α)} {V : aux_sym_1797 → Δ} (h : AuxNs2909 fun o => (A o, V o))
    (g : Δ → ∀ α, ZMod (q α)) : AuxNs2909 fun o => A o + g (V o) := by
  let e : (∀ α, ZMod (q α)) × Δ ≃ (∀ α, ZMod (q α)) × Δ :=
    { toFun := fun p => (p.1 + g p.2, p.2)
      invFun := fun p => (p.1 - g p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h2 : AuxNs2909 fun o => (A o + g (V o), V o) := AuxNs2909.comp h (aux_sym_1256.aux_lem_18682 e)
  exact ((aux_sym_3104 (E := fun o => A o + g (V o)) (E' := V)).1 h2).1

theorem aux_le_lem_1745 (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) :
    sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := aux_sym_9897.1
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h2 : (2 : ℝ) ≤ sc.T ^ (8 / 1000 : ℝ) := by
    have h_step_42554 : (10 : ℝ) ^ (5000 * (8 / 1000 : ℝ)) ≤ sc.T ^ (8 / 1000 : ℝ) := by
      rw [Real.rpow_mul (by norm_num)]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hT) (by norm_num)
    have : (10 : ℝ) ^ (5000 * (8 / 1000 : ℝ)) = 10 ^ (40 : ℝ) := by norm_num
    rw [this] at h_step_42554
    have h_step_31637 : (2 : ℝ) ≤ 10 ^ (40 : ℝ) := by
      have : (10 : ℝ) ^ (40 : ℝ) = 10 ^ (40 : ℕ) := by norm_cast
      rw [this]; norm_num
    linarith
  have e1 : sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) = 2 * sc.T ^ (2 / 1000 : ℝ) := by
    rw [mul_left_comm, ← Real.rpow_add aux_sym_4786]; norm_num
  have e2 : sc.T ^ (1 / 100 : ℝ) = sc.T ^ (8 / 1000 : ℝ) * sc.T ^ (2 / 1000 : ℝ) := by
    rw [← Real.rpow_add aux_sym_4786]; norm_num
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg aux_sym_4786.le _)

theorem dist_log_le_of_nnreal_lem_5 (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) (hr : 1 ≤ r)
    (h_step_17569 : (aux_sym_3513 β r : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hM : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : aux_sym_4585 Φ β r → ℕ → ℝ → ℝ≥0} {h_step_49424 Q₃ Q₂ Q q₁ aux_sym_4692 : ℕ} [NeZero h_step_49424] [NeZero Q₃] [NeZero Q₂] [NeZero Q]
    [NeZero q₁] [NeZero aux_sym_4692]
    (J₂ : ∀ x, w.AuxNs3805 sc h_step_49424 (a x)) (aux_sym_1169 : ∀ x, w.AuxNs3805 sc Q₃ (a x))
    (ζ : ∀ x, ZmodDistLogStruct2 w sc q₁ (a x)) (hζ : ∀ x, aux_sym_7357.ZmodNnrealStruct (ζ x))
    (h23 : (h_step_49424 : ℝ) * sc.T ^ 10 ≤ Q₃) (h_step_4631 : Real.log Q₃ ≤ sc.T ^ (1 / 1000 : ℝ))
    (h12 : (q₁ : ℝ) * sc.T ^ 10 ≤ h_step_49424) (h_step_44298 : Real.log h_step_49424 ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_step_34759 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_step_49821 : 4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * aux_sym_4692 ≤ q₁) (hQ₂ : (Q : ℝ) * sc.T ^ 4 ≤ Q₂)
    (h_step_45632 : (aux_sym_4692 : ℝ) ≤ Q) (h_step_3981 : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) * aux_sym_4692 ≤ Q) (v : Fin 3)
    (A : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q₂) (B' : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q)
    (Z : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => aux_sym_4692) (hU : AuxNs2909 fun o => (A o, (B' o, Z o))) :
    dist ((aux_sym_9018 (some (auxDef_8627 v)) Q₂ (AuxStruct302.aux_decl_151 fun x => (J₂ x).toAuxStruct96.toAuxStruct302)).Y A ⊞₂
        ((aux_sym_9018 (some (auxDef_8627 v)) aux_sym_4692 (AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302)).Y Z ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B'))
      ((aux_sym_9018 (some (auxDef_8627 v)) Q₂ (AuxStruct302.aux_decl_151 fun x => (J₂ x).toAuxStruct96.toAuxStruct302)).Y
          (fun o => zmodDef_292 (A o) (zmodDef_292 (B' o) (Z o))) ⊞₂
        ((aux_sym_9018 (some (auxDef_8627 v)) aux_sym_4692 (AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302)).Y Z ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B')) ≤
      2 * aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) +
        8 * aux_sym_406 (sc.T ^ (-3 : ℝ)) ((Fintype.card (aux_sym_4585 Φ β r) : ℝ) * Real.log h_step_49424) +
        2 * aux_sym_7357.aux_decl_302 sc 5 / (aux_sym_3513 β r : ℝ) +
        2 * aux_sym_406 ((Fintype.card (aux_sym_4585 Φ β r) : ℝ) * aux_sym_4692 / Q)
          ((Fintype.card (aux_sym_4585 Φ β r) : ℝ) * Real.log h_step_49424) := by
  classical
  set M : ℝ := (Fintype.card (aux_sym_4585 Φ β r) : ℝ) with h_step_20107
  set ρ : ℝ≥0 := (aux_sym_3513 β r : ℝ≥0) with h_step_44124
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_43767 : ∀ x, Le (aux_sym_7357.zmodDef_178 h_step_49424 q₁) (J₂ x).toAuxStruct96.toAuxStruct302 (ζ x).toAuxStruct302 (aux_sym_7357.aux_decl_302 sc 1) := fun x =>
    aux_sym_7357.of_log_lem_28 (fun _ _ => le_rfl) (J₂ x) (J₂ x) h23 h_step_4631 (aux_sym_1169 x) (hζ x) h12 h_step_44298 aux_sym_9897
  have hpi := sqrt_sum_lem_2 (act := fun _ => aux_sym_7357.zmodDef_178 h_step_49424 q₁) h_step_43767
  have he1 : 0 ≤ aux_sym_7357.aux_decl_302 sc 1 := by unfold aux_sym_7357.aux_decl_302; exact Real.rpow_nonneg (by linarith) _
  have h_step_18935 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := by unfold aux_sym_7357.aux_decl_302; exact Real.rpow_nonneg (by linarith) _
  have hsq : Real.sqrt (∑ _x : aux_sym_4585 Φ β r, aux_sym_7357.aux_decl_302 sc 1 ^ 2) = aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt M := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq he1, mul_comm]
  rw [hsq] at hpi
  have hbase : Le zmodDef_292 (AuxStruct302.aux_decl_151 fun x => (J₂ x).toAuxStruct96.toAuxStruct302) (AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302)
      (aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt M) := hpi
  set S : ℝ := M * Real.log h_step_49424 with h_step_38171
  have hS : ∑ _x : aux_sym_4585 Φ β r, Real.log (h_step_49424 : ℝ) ≤ S := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have aux_sym_3024 := of_nnreal_lem_76 ρ (aux_sym_7357.card_of_log_nnreal_lem_13 aux_sym_9897 hM (fun _ => h_step_44298) J₂ hS)
  have h_step_39909 := aux_lem_6993 hbase ρ
  have h_step_23361 : Real.log (∏ _x : aux_sym_4585 Φ β r, (h_step_49424 : ℝ)) ≤ S := by
    rw [Finset.prod_const, Real.log_pow, Finset.card_univ]
  have aux_sym_6589 : ∀ u : ℤ, some (auxDef_8627 v) = some u → |u| ≤ 2 := by
    intro u hu
    rw [Option.some_inj] at hu
    subst hu
    fin_cases v <;> simp [auxDef_8627]
  have h_step_19766 : (aux_sym_637 β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T := by
    have h1 : (aux_sym_637 β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) = aux_sym_3513 β r := by
      push_cast [aux_sym_3513]; ring
    rw [h1]
    exact h_step_17569.trans (Real.rpow_le_self_of_one_le aux_sym_9572 (by norm_num))
  have aux_sym_2708 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ aux_sym_9572
  have h_step_53901 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have h_step_29981 : (0 : ℝ) ≤ aux_sym_4692 := Nat.cast_nonneg _
  have h_step_16455 : ∀ _α : aux_sym_4585 Φ β r, (aux_sym_4692 : ℝ) * sc.T ^ 4 ≤ Q₂ := fun _ =>
    (mul_le_mul_of_nonneg_right h_step_45632 (by positivity)).trans hQ₂
  have hq'' : ∀ _α _β : aux_sym_4585 Φ β r, 3 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * (aux_sym_4692 : ℝ) * sc.T ^ 4 ≤ q₁ := by
    intro _ _
    refine le_trans ?_ h_step_49821
    have aux_sym_4030 : (3 : ℝ) ^ aux_sym_637 β r ≤ 4 ^ aux_sym_637 β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hr0 : (0 : ℝ) ≤ aux_sym_637 β r + 1 := by positivity
    calc 3 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * (aux_sym_4692 : ℝ) * sc.T ^ 4
        = 3 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * (sc.T ^ 4 * aux_sym_4692) := by ring
      _ ≤ 4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * (sc.T ^ 10 * aux_sym_4692) := by
          gcongr
      _ = 4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * aux_sym_4692 := by ring
  have aux_sym_7333 : 0 ≤ M := Nat.cast_nonneg _
  have h_step_15026 : Real.log (∏ _α : aux_sym_4585 Φ β r, (Q₂ : ℝ)) + Real.log (∏ _α : aux_sym_4585 Φ β r, (h_step_49424 : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [Finset.prod_const, Finset.prod_const, Real.log_pow, Real.log_pow, Finset.card_univ]
    have hl : Real.log Q₂ + Real.log h_step_49424 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by linarith
    have hT' : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    calc ((Fintype.card (aux_sym_4585 Φ β r) : ℕ) : ℝ) * Real.log Q₂ + ((Fintype.card (aux_sym_4585 Φ β r) : ℕ) : ℝ) * Real.log h_step_49424
        = M * (Real.log Q₂ + Real.log h_step_49424) := by rw [h_step_20107]; ring
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) := by
          have h_step_17229 : 0 ≤ Real.log Q₂ + Real.log h_step_49424 := by
            have a1 : (1 : ℝ) ≤ Q₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
            have a2 : (1 : ℝ) ≤ h_step_49424 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
            have := Real.log_nonneg a1; have := Real.log_nonneg a2; linarith
          exact mul_le_mul hM hl h_step_17229 hT'
      _ ≤ sc.T ^ (1 / 100 : ℝ) := aux_le_lem_1745 aux_sym_9897
  have aux_sym_3652 := aux_sym_86.of_zmod_log_lem_5 (Q' := fun _ => Q₂) (q' := fun _ => aux_sym_4692) aux_sym_9897 (some (auxDef_8627 v)) aux_sym_6589
    (2 * r : ℝ≥0) h_step_19766 _ _ h_step_39909 aux_sym_3024 h_step_23361 h_step_16455 hq'' h_step_15026 hM
  have aux_sym_1538 := aux_lem_6993 aux_sym_3652 (ρ⁻¹)
  have h_step_46730 : (Q : ℝ) ≤ Q₂ := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) aux_sym_2708) hQ₂
  have h_step_6634 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)) h_step_46730).trans h_step_34759
  have h_step_33760 : ∀ (γ : aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q) (α : aux_sym_4585 Φ β r),
      (|aux_sym_86.lift γ α| : ℝ) * sc.T ^ 4 ≤ ((fun _ => Q₂) α : ℕ) := by
    intro γ α
    have aux_sym_10642 : (|aux_sym_86.lift γ α| : ℝ) ≤ Q := by
      simp only [aux_sym_86.lift, Int.cast_natCast]
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (ZMod.val_lt (γ α)).le
    exact (mul_le_mul_of_nonneg_right aux_sym_10642 (by positivity)).trans hQ₂
  have aux_sym_5010 : Real.log (∏ _α : aux_sym_4585 Φ β r, (h_step_49424 : ℝ)) + Real.log (∏ _α : aux_sym_4585 Φ β r, (Q₂ : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by linarith [h_step_15026]
  have hΓ : Real.log (Fintype.card (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have hc : Fintype.card (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q) = Q ^ Fintype.card (aux_sym_4585 Φ β r) := by
      simp [aux_sym_5838.Box, Fintype.card_pi, ZMod.card]
    rw [hc]
    push_cast
    rw [Real.log_pow]
    have h0 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q))
    have hT' : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    calc ((Fintype.card (aux_sym_4585 Φ β r) : ℕ) : ℝ) * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) :=
          mul_le_mul hM (by linarith) h0 hT'
      _ ≤ sc.T ^ (1 / 100 : ℝ) := aux_le_lem_1745 aux_sym_9897
  have aux_sym_2947 := aux_sym_86.nnreal_of_zmod_log_lem_2 (q' := fun _ => Q₂) aux_sym_9897 (some (auxDef_8627 v)) (2 * r : ℝ≥0) h_step_19766
    (AuxStruct302.smul ρ (AuxStruct302.aux_decl_151 fun x => (J₂ x).toAuxStruct96.toAuxStruct302)) (fun γ => aux_sym_86.lift γ) h_step_33760 aux_sym_5010 hΓ hM
  have aux_sym_5488 := aux_lem_6993 aux_sym_2947 (ρ⁻¹)
  set x₂ := aux_sym_9018 (β := β) (some (auxDef_8627 v)) Q₂ (AuxStruct302.aux_decl_151 fun x => (J₂ x).toAuxStruct96.toAuxStruct302) with hx₂
  set aux_sym_3591 := aux_sym_9018 (β := β) (some (auxDef_8627 v)) aux_sym_4692 (AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302) with hxo
  set pa : AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q) :=
    AuxStruct302.smul ρ⁻¹ (aux_sym_86.nnrealDef_222 ((aux_sym_637 β r : ℝ≥0) + (2 * r : ℝ≥0)) fun γ => aux_sym_86.lift γ) with hpa
  have h_step_47959 : Le zmodDef_292 x₂ aux_sym_3591 _ := aux_sym_1538
  have h_step_54728 : Le (fun Z γ => aux_sym_86.zmodDef_66 Z (aux_sym_86.lift γ)) x₂ pa _ := aux_sym_5488
  have hc1 := aux_lem_278
    (aux_lem_28672 h_step_47959 (aux_lem_22134 (Φ := aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q)))
    (aux_sym_254 Prod.fst (aux_lem_22755 (Φ := aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => aux_sym_4692)) pa)
  have h_step_42453 : aux_sym_7087 (add (aux_sym_254 Prod.fst (aux_lem_22755 (Φ := aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => aux_sym_4692)) pa)
      (aux_sym_254 Prod.snd (aux_lem_22134 (Φ := aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q)) aux_sym_3591))
      (add (aux_sym_254 Prod.snd (aux_lem_22134 (Φ := aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q)) aux_sym_3591)
      (aux_sym_254 Prod.fst (aux_lem_22755 (Φ := aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => aux_sym_4692)) pa)) 0 := by
    intro X _
    show dist (_ ⊞₂ _) (_ ⊞₂ _) ≤ 0
    rw [aux_sym_7494, dist_self]
  have aux_sym_514 := aux_lem_32163 (aux_lem_278
    (aux_lem_28672 h_step_54728 (aux_lem_22755 (Φ := aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => aux_sym_4692)))
    (aux_sym_254 Prod.snd (aux_lem_22134 (Φ := aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q)) aux_sym_3591)) h_step_42453
  have hcomp := aux_lem_6171 hc1 aux_sym_514
  have aux_sym_398 := hcomp.2 A (fun o => (B' o, Z o)) hU
  have hlift : aux_sym_9505 w.A.toAuxStruct53 (fun o => aux_sym_86.lift (B' o)) = aux_sym_9505 w.A.toAuxStruct53 B' := by
    refine aux_eq_lem_12077 (fun ω ω' h => by simp only [h]) (fun ω ω' h => ?_)
    funext α
    have h1 := congrFun h α
    simp only [aux_sym_86.lift, Nat.cast_inj] at h1
    exact ZMod.val_injective _ h1
  have h_step_22640 : (ρ : ℝ≥0) ≠ 0 := by
    rw [h_step_44124]; unfold aux_sym_3513; positivity
  have aux_sym_2202 : (add (aux_sym_254 Prod.snd (aux_lem_22134 (Φ := aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q)) aux_sym_3591)
      (aux_sym_254 Prod.fst (aux_lem_22755 (Φ := aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => aux_sym_4692)) pa)).Y
        (fun o => (B' o, Z o)) = aux_sym_3591.Y Z ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B' := by
    show aux_sym_3591.Y (fun o => Z o) ⊞₂ pa.Y (fun o => B' o) = _
    congr 1
    show ρ⁻¹ • (((aux_sym_637 β r : ℝ≥0) + (2 * r : ℝ≥0)) • aux_sym_9505 w.A.toAuxStruct53 fun o => aux_sym_86.lift (B' o)) = _
    have hsum : (aux_sym_637 β r : ℝ≥0) + (2 * r : ℝ≥0) = ρ := by rw [h_step_44124]; push_cast [aux_sym_3513]; ring
    rw [hsum, smul_smul, inv_mul_cancel₀ h_step_22640, one_smul, hlift]
  rw [aux_sym_2202] at aux_sym_398
  set V : aux_sym_1797 → (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q) × (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => aux_sym_4692) :=
    fun o => (B' o, Z o) with hV
  set X₁ : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q₂ :=
    fun o => aux_sym_86.zmodDef_66 (zmodDef_292 (A o) (Z o)) (aux_sym_86.lift (B' o)) with hX₁
  set X₂ : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q₂ := fun o => zmodDef_292 (A o) (zmodDef_292 (B' o) (Z o)) with hX₂
  have h_step_30149 : AuxNs2909 X₁ := by
    have := of_zmod_lem_179 (A := A) (V := V) hU
      (fun d α => (((d.2 α).val : ℕ) : ZMod Q₂) + (((d.1 α).val : ℤ) : ZMod Q₂))
    convert this using 2 with o
    funext α
    simp only [X₁, V, aux_sym_86.zmodDef_66, zmodDef_292, aux_sym_86.lift, Pi.add_apply]
    ring
  have h_step_48574 : AuxNs2909 X₂ := by
    have := of_zmod_lem_179 (A := A) (V := V) hU (fun d α => (((zmodDef_292 d.1 d.2 α).val : ℕ) : ZMod Q₂))
    convert this using 2 with o
    funext α
    rfl
  have h_step_22935 : AuxNs2909 V := ((aux_sym_3104 (E := A) (E' := V)).1 hU).2.1
  have h_step_40667 : ∀ α : aux_sym_4585 Φ β r, AuxNs2909 fun o => (B' o α, Z o α) := by
    let e : (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q) × (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => aux_sym_4692) ≃
        (∀ _ : aux_sym_4585 Φ β r, ZMod Q × ZMod aux_sym_4692) :=
      { toFun := fun p α => (p.1 α, p.2 α)
        invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
        left_inv := fun p => rfl
        right_inv := fun f => rfl }
    have h1 : AuxNs2909 fun o α => (B' o α, Z o α) := AuxNs2909.comp h_step_22935 (aux_sym_1256.aux_lem_18682 e)
    exact ((aux_iff_lem_1763 (E := fun α o => (B' o α, Z o α))).1 h1).1
  have hsub : ∀ o, X₁ o ≠ X₂ o → ∃ α, Q ≤ (B' o α).val + (Z o α).val := by
    intro o ho
    by_contra hn
    simp only [not_exists, not_le] at hn
    apply ho
    funext α
    have hz : (Z o α).val < Q := lt_of_lt_of_le (ZMod.val_lt _) (by exact_mod_cast h_step_45632)
    have h_step_45611 : (((Z o α).val : ZMod Q)).val = (Z o α).val := ZMod.val_natCast_of_lt hz
    have aux_sym_1264 : (B' o α + ((Z o α).val : ZMod Q)).val = (B' o α).val + (Z o α).val := by
      rw [ZMod.val_add_of_lt (by rw [h_step_45611]; exact hn α), h_step_45611]
    simp only [X₁, X₂, aux_sym_86.zmodDef_66, zmodDef_292, aux_sym_86.lift, aux_sym_1264]
    push_cast
    ring
  have h_step_3873 : aux_sym_297 (fun o => X₁ o ≠ X₂ o) ≤ M * aux_sym_4692 / Q := by
    calc aux_sym_297 (fun o => X₁ o ≠ X₂ o) ≤ aux_sym_297 (fun o => ∃ α, Q ≤ (B' o α).val + (Z o α).val) :=
          measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ α, aux_sym_297 (fun o => Q ≤ (B' o α).val + (Z o α).val) := sum_le_lem_379 _
      _ ≤ ∑ _α : aux_sym_4585 Φ β r, (aux_sym_4692 : ℝ) / Q :=
          Finset.sum_le_sum fun α _ => aux_sym_5838.aux_sym_6449.le_of_zmod_lem_51 _ _ (h_step_40667 α)
      _ = M * aux_sym_4692 / Q := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_step_33680 := of_nnreal_lem_76 ρ⁻¹ (aux_sym_86.of_zmod_log_lem_3 (q' := fun _ => Q₂) (some (auxDef_8627 v)) (2 * r : ℝ≥0)
    (AuxStruct302.smul ρ (AuxStruct302.aux_decl_151 fun x => (J₂ x).toAuxStruct96.toAuxStruct302)) h_step_23361)
  have h_step_17208 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_step_31128 : 0 ≤ M * aux_sym_4692 / Q := by positivity
  have hτ1 : M * aux_sym_4692 / Q ≤ 1 := (div_le_one h_step_17208).2 h_step_3981
  have hm := h_step_33680 X₁ X₂ h_step_30149 h_step_48574 _ h_step_31128 hτ1 h_step_3873
  have h_step_49983 : ((ρ : ℝ≥0) : ℝ) = (aux_sym_3513 β r : ℝ) := by rw [h_step_44124]; rfl
  have h_step_8789 : (0 : ℝ) < (aux_sym_3513 β r : ℝ) := by
    have : (0 : ℝ) < ((ρ : ℝ≥0) : ℝ) := by positivity
    rwa [h_step_49983] at this
  have hinv : ((ρ⁻¹ : ℝ≥0) : ℝ) = (aux_sym_3513 β r : ℝ)⁻¹ := by rw [NNReal.coe_inv, h_step_49983]
  have hsum : ((aux_sym_637 β r : ℝ) + ((2 * (r : ℝ≥0) : ℝ≥0) : ℝ)) = (aux_sym_3513 β r : ℝ) := by
    push_cast [aux_sym_3513]; ring
  rw [← h_step_20107] at aux_sym_398
  have hm' : dist (x₂.Y X₁) (x₂.Y X₂) ≤ 2 * aux_sym_406 (M * aux_sym_4692 / Q) S := by
    refine hm.trans (le_of_eq ?_)
    rw [hinv, hsum]
    field_simp
    ring
  have h_step_33668 : dist (x₂.Y A ⊞₂ (aux_sym_3591.Y Z ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B'))
      (x₂.Y X₁ ⊞₂ (aux_sym_3591.Y Z ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B')) ≤
      2 * aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt M + 8 * aux_sym_406 (sc.T ^ (-3 : ℝ)) S + 2 * aux_sym_7357.aux_decl_302 sc 5 / (aux_sym_3513 β r : ℝ) := by
    refine aux_sym_398.trans (le_of_eq ?_)
    rw [hinv, h_step_49983]
    field_simp
    ring
  have aux_sym_903 := dist_lem_19 (x₂.Y X₁) (aux_sym_3591.Y Z ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B') (x₂.Y X₂)
    (aux_sym_3591.Y Z ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B')
  rw [dist_self, add_zero] at aux_sym_903
  have h_step_35581 := dist_triangle (x₂.Y A ⊞₂ (aux_sym_3591.Y Z ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B'))
    (x₂.Y X₁ ⊞₂ (aux_sym_3591.Y Z ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B')) (x₂.Y X₂ ⊞₂ (aux_sym_3591.Y Z ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B'))
  linarith

end aux_sym_10207.AuxNs200.AuxNs6849.AuxNs682

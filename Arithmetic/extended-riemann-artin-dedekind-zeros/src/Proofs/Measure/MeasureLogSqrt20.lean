module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureNnrealFinset6
public import Proofs.Measure.MeasureDistNnrealLe
public import Proofs.Measure.MeasureZmodDistLe54
public import Proofs.Measure.MeasureZmodDist16
public import Proofs.Measure.MeasureZmodLogEq4
public import Proofs.Measure.MeasureZmodLog7
public import Proofs.Measure.MeasureZmodNnreal3
public import Proofs.Measure.MeasureExpLog16
public import Proofs.Measure.MeasureNnrealExists
public import Proofs.Measure.MeasureSqrtNnrealLe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs6849

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

def logCardDef : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_38513 US zc : ℝ} {aux_sym_3342 Q q₁ aux_sym_4692 : ℕ} [NeZero aux_sym_3342] [NeZero Q] [NeZero q₁] [NeZero aux_sym_4692],
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q ≤ aux_sym_3342 → 4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * aux_sym_4692 ≤ q₁ →
    sc.T ^ C * aux_sym_4692 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_step_38513 ≤ Real.log aux_sym_3342 → Real.log aux_sym_3342 + Real.log h + 40 * Real.log sc.T ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log aux_sym_4692 → h_step_38513 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η),
      ∀ ζ : ∀ x : aux_sym_4585 Φ β r, ZmodDistLogStruct2 w sc q₁ ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η), (∀ x, aux_sym_7357.ZmodNnrealStruct (ζ x)) →
        ∀ (v : Fin 3) (B' : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q) (Z : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => aux_sym_4692),
          AuxNs2909 (fun o => (B' o, Z o)) →
            aux_sym_2804 ((aux_sym_9018 (some (auxDef_8627 v)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodDef_292 (B' o) (Z o))) ^ 2 - C * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ aux_sym_6129 (((aux_sym_9018 (some (auxDef_8627 v)) aux_sym_4692 (AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302)).Y Z) ⊞₂ (aux_sym_9505 w.A.toAuxStruct53 B')) ((aux_sym_9018 (some (auxDef_8627 v)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodDef_292 (B' o) (Z o)))

set_option maxHeartbeats 800000 in
theorem aux_lem_2337 : logCardDef := by
  obtain ⟨aux_sym_9065, hL⟩ := AuxNs682.aux_lem_10241
  obtain ⟨cS, aux_sym_2308, hS⟩ := AuxNs682.aux_sym_4519
  obtain ⟨cN, aux_sym_2962, h_step_10881⟩ := AuxNs682.aux_lem_491
  obtain ⟨aux_sym_519, aux_sym_5273, hB⟩ := AuxNs682.aux_sym_5639
  refine ⟨max (max aux_sym_9065 cS) (max (max cN aux_sym_519) 2000),
    max 10 (|aux_sym_2962| + 14 * Real.sqrt |aux_sym_5273| + 3 * Real.sqrt |aux_sym_5273| * |aux_sym_2308|), ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc aux_sym_3342 Q q₁ aux_sym_4692 _ _ _ _ hN hR h_step_31429 hq₁ hQ hY hl₁ hl₂ h_step_894 h_step_52479 h_step_214 h_step_10529
    J ζ hζ v B' Z hU
  have h_step_18731 := hR.mono ((le_max_left aux_sym_9065 cS).trans (le_max_left _ _))
  have hRS := hR.mono ((le_max_right aux_sym_9065 cS).trans (le_max_left _ _))
  have h_step_14946 := hR.mono ((le_max_left cN aux_sym_519).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have h_step_30675 := hR.mono ((le_max_right cN aux_sym_519).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have h_step_51444 : 2000 ≤ max (max aux_sym_9065 cS) (max (max cN aux_sym_519) 2000) := (le_max_right _ 2000).trans (le_max_right _ _)
  set K : ℝ := |aux_sym_2962| + 14 * Real.sqrt |aux_sym_5273| + 3 * Real.sqrt |aux_sym_5273| * |aux_sym_2308| with hK
  set M : ℝ := (Fintype.card (aux_sym_4585 Φ β r) : ℝ) with h_step_20107
  have aux_sym_9897 : aux_sym_7357.auxDef_12108 sc := hR.env.aux_sym_4140
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith [sc.aux_sym_5686]
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_35219 : M ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.aux_sym_2731
  have aux_sym_7333 : 0 ≤ M := Nat.cast_nonneg _
  have hUS : US ≤ sc.T ^ (1 / 1000 : ℝ) := hR.fld_2164
  have h_step_29533 : sc.T ^ 2 ≤ h :=
    le_trans (pow_le_pow_right₀ aux_sym_9572 (le_trans (by norm_num) h_step_51444)) hR.env.aux_sym_10381
  have h_step_23650 : 1 ≤ h := le_trans (one_le_pow₀ aux_sym_9572) h_step_29533
  have h_step_32202 : 0 ≤ Real.log h := Real.log_nonneg h_step_23650
  have hf : (1 : ℝ) ≤ 4 ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith [(Nat.cast_nonneg (aux_sym_637 β r) : (0 : ℝ) ≤ _)]))
      (one_le_pow₀ aux_sym_9572)
  have h_step_18664 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_step_25629 : (0 : ℝ) < aux_sym_4692 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne aux_sym_4692)
  have h_step_40299 : (Q : ℝ) ≤ aux_sym_3342 := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hf) h_step_31429
  have h_step_52865 : Real.log aux_sym_3342 ≤ US := by linarith
  have h_step_28002 : Real.log Q ≤ US := (Real.log_le_log h_step_18664 h_step_40299).trans h_step_52865
  obtain ⟨Q₂, h_step_49424, Q₃, i₁, i₂, i₃, hQ₂, h_step_24491, h_step_22544, h_step_42637, h_step_43926, h_step_17597, h_step_26050, ⟨J₂⟩, ⟨aux_sym_1169⟩⟩ :=
    hL hN h_step_18731 h_step_31429 hl₁ hl₂ h_step_10529
  obtain ⟨A, hAU⟩ := AuxNs682.aux_sym_2695 (Q₂ := Q₂) B' Z hU
  have h_step_9729 : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have h_step_46186 : (0 : ℝ) < h_step_49424 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h_step_49424)
  have h_step_18325 : (Q₂ : ℝ) ≤ h_step_49424 := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hf) h_step_24491
  have h_step_44298 : Real.log h_step_49424 ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_44873 : 0 ≤ Real.log h_step_49424 := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne h_step_49424))
  have h_step_34759 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := (Real.log_le_log h_step_9729 h_step_18325).trans h_step_44298
  have h_step_4631 : Real.log Q₃ ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_26050.trans hUS
  have h_step_53135 : (Q : ℝ) * sc.T ^ 4 ≤ Q₂ := by
    calc (Q : ℝ) * sc.T ^ 4 = sc.T ^ 2 * sc.T ^ 2 * Q := by ring
      _ ≤ h * sc.T ^ 2 * Q := by gcongr
      _ ≤ Q₂ := hQ₂
  set C : ℝ := max 10 K with h_step_29206
  have h_step_13491 : (10 : ℝ) ≤ C := le_max_left _ _
  have h_step_45494 : (1 : ℝ) ≤ sc.T ^ C := Real.one_le_rpow aux_sym_9572 (by linarith)
  have h_step_6843 : (aux_sym_4692 : ℝ) ≤ Q := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) h_step_45494) hQ
  have h_step_26114 : M ≤ sc.T ^ C := h_step_35219.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by linarith))
  have h_step_11034 : M * aux_sym_4692 ≤ Q := le_trans (mul_le_mul_of_nonneg_right h_step_26114 (Nat.cast_nonneg _)) hQ
  have h_step_17569 := AuxNs682.aux_le_lem_4449 h_step_51444 hN hR
  have h_step_12883 := AuxNs682.dist_log_le_of_nnreal_lem_5 aux_sym_9897 hN.fld_2639 h_step_17569 h_step_35219 J₂ aux_sym_1169 ζ hζ h_step_42637 h_step_4631 h_step_22544 h_step_44298 h_step_34759 hq₁
    h_step_53135 h_step_6843 h_step_11034 v A B' Z hAU
  have h_step_54327 := hS hN hRS h_step_31429 h_step_24491 hY hQ₂ hl₁ h_step_52865 h_step_43926 h_step_17597 J J₂ v A B' Z hAU
  have h_step_10895 := h_step_10881 hN h_step_14946 h_step_31429 h_step_24491 hY hQ₂ hl₁ h_step_52865 h_step_43926 h_step_17597 J J₂ v A B' Z hAU
  have h_step_14542 := hB hN h_step_30675 h_step_24491 h_step_43926 h_step_17597 h_step_28002 h_step_894 h_step_10529 J₂ ζ hζ v A B' Z hAU
  have hSp := AuxNs682.split (aux_sym_9018 (some (auxDef_8627 v)) Q₂ (AuxStruct302.aux_decl_151 fun x => (J₂ x).toAuxStruct96.toAuxStruct302))
    (aux_sym_9018 (some (auxDef_8627 v)) aux_sym_4692 (AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302)) (aux_sym_9018 (some (auxDef_8627 v)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302))
    A B' Z hAU
  have hC := AuxNs682.le_of_dist_lem_32 _ _ _ _ le_rfl le_rfl hSp.1 hSp.2.1 hSp.2.2.1 hSp.2.2.2
  have aux_sym_6595 := AuxNs682.aux_sym_4207 sc 5
  have hκ₁ : aux_sym_406 (sc.T ^ (-3 : ℝ)) (M * Real.log h_step_49424) ≤ aux_sym_7357.aux_decl_302 sc 5 := by
    refine AuxNs682.aux_le_lem_4476 aux_sym_9897 (by positivity)
      (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)) (by positivity) ?_
    have e : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      rw [← Real.rpow_add aux_sym_4786]
      exact (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num : (1 / 1000 + 1 / 1000 : ℝ) ≤ 1)).trans
        (Real.rpow_one _).le
    exact (mul_le_mul h_step_35219 h_step_44298 h_step_44873 (by positivity)).trans e
  have hτ₂ : M * aux_sym_4692 / Q ≤ sc.T ^ (-2 : ℝ) := by
    rw [div_le_iff₀ h_step_18664]
    have e1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (-2 : ℝ) * sc.T ^ C := by
      rw [← Real.rpow_add aux_sym_4786]; exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by linarith)
    calc M * aux_sym_4692 ≤ sc.T ^ (1 / 1000 : ℝ) * aux_sym_4692 := mul_le_mul_of_nonneg_right h_step_35219 (Nat.cast_nonneg _)
      _ ≤ sc.T ^ (-2 : ℝ) * sc.T ^ C * aux_sym_4692 := mul_le_mul_of_nonneg_right e1 (Nat.cast_nonneg _)
      _ = sc.T ^ (-2 : ℝ) * (sc.T ^ C * aux_sym_4692) := by ring
      _ ≤ sc.T ^ (-2 : ℝ) * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
  have hκ₂ : aux_sym_406 (M * aux_sym_4692 / Q) (M * Real.log h_step_49424) ≤ aux_sym_7357.aux_decl_302 sc 5 := by
    refine AuxNs682.aux_le_lem_4476 aux_sym_9897 (by positivity) hτ₂ (by positivity) ?_
    have e : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      rw [← Real.rpow_add aux_sym_4786]
      exact (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num : (1 / 1000 + 1 / 1000 : ℝ) ≤ 1)).trans
        (Real.rpow_one _).le
    exact (mul_le_mul h_step_35219 h_step_44298 h_step_44873 (by positivity)).trans e
  have h_step_36804 : (1 : ℝ) ≤ aux_sym_3513 β r := by
    have : 1 ≤ aux_sym_3513 β r := by unfold aux_sym_3513; have := hN.fld_2639; omega
    exact_mod_cast this
  have h_step_10896 : aux_sym_7357.aux_decl_302 sc 5 / (aux_sym_3513 β r : ℝ) ≤ aux_sym_7357.aux_decl_302 sc 5 := div_le_self aux_sym_6595 h_step_36804
  have h_step_7494 : aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt M ≤ aux_sym_7357.aux_decl_302 sc 5 * Real.sqrt M :=
    mul_le_mul_of_nonneg_right (AuxNs682.aux_le_lem_10249 sc) (Real.sqrt_nonneg _)
  have t1 : 2 * aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt M ≤ 2 * aux_sym_7357.aux_decl_302 sc 5 * Real.sqrt M := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left h_step_7494 (by norm_num)
  have t2 : 8 * aux_sym_406 (sc.T ^ (-3 : ℝ)) (M * Real.log h_step_49424) ≤ 8 * aux_sym_7357.aux_decl_302 sc 5 :=
    mul_le_mul_of_nonneg_left hκ₁ (by norm_num)
  have aux_sym_9222 : 2 * aux_sym_7357.aux_decl_302 sc 5 / (aux_sym_3513 β r : ℝ) ≤ 2 * aux_sym_7357.aux_decl_302 sc 5 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h_step_10896 (by norm_num)
  have aux_sym_8421 : 2 * aux_sym_406 (M * aux_sym_4692 / Q) (M * Real.log h_step_49424) ≤ 2 * aux_sym_7357.aux_decl_302 sc 5 :=
    mul_le_mul_of_nonneg_left hκ₂ (by norm_num)
  have h_step_53108 : 2 * aux_sym_7357.aux_decl_302 sc 5 * Real.sqrt M + 8 * aux_sym_7357.aux_decl_302 sc 5 + 2 * aux_sym_7357.aux_decl_302 sc 5 + 2 * aux_sym_7357.aux_decl_302 sc 5 =
      2 * aux_sym_7357.aux_decl_302 sc 5 * Real.sqrt M + 12 * aux_sym_7357.aux_decl_302 sc 5 := by ring
  have hδ := h_step_12883.trans ((add_le_add (add_le_add (add_le_add t1 t2) aux_sym_9222) aux_sym_8421).trans h_step_53108.le)
  have hA := AuxNs682.aux_le_lem_10585 (aux_sym_6881 _) aux_sym_4786.le aux_sym_7333 h_step_14542.1
  have hX := AuxNs682.aux_le_lem_10585 (aux_sym_6881 _) aux_sym_4786.le aux_sym_7333 h_step_14542.2.1
  have hF := AuxNs682.aux_le_lem_10585 (aux_sym_6881 _) aux_sym_4786.le aux_sym_7333 h_step_14542.2.2
  have hP := (aux_sym_10207.aux_sym_7357.aux_sym_7504.aux_le_lem_3726 ((aux_sym_9018 (some (auxDef_8627 v)) Q₂ (AuxStruct302.aux_decl_151 fun x => (J₂ x).toAuxStruct96.toAuxStruct302)).Y A)
    ((aux_sym_9018 (some (auxDef_8627 v)) aux_sym_4692 (AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302)).Y Z ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B')).trans
    (add_le_add le_rfl (aux_sym_10207.aux_sym_7357.aux_sym_7504.aux_le_lem_3726 ((aux_sym_9018 (some (auxDef_8627 v)) aux_sym_4692 (AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302)).Y Z)
      (aux_sym_9505 w.A.toAuxStruct53 B')))
  have hε := h_step_54327.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self aux_sym_2308) aux_sym_6595)
    (Real.sqrt_nonneg M))
  have hfin := AuxNs682.aux_le_lem_8524 hC h_step_10895 (aux_sym_6881 _) hA (aux_sym_6881 _) (by linarith) dist_nonneg hδ dist_nonneg hε
    (by positivity) aux_sym_6595 (AuxNs682.aux_le_lem_8989 sc) aux_sym_7333 (aux_sym_10207.aux_sym_7357.aux_sym_7504.aux_le_lem_1939 _)
  have hKC : K * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M ≤ C * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) aux_sym_7333
  linarith

end aux_sym_10207.AuxNs200.AuxNs6849

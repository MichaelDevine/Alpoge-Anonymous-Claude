module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.General.ExpLogNnrealDefs3
public import Proofs.Measure.MeasureZmodLog9
public import Proofs.Measure.MeasureZmodLog5
public import Proofs.Measure.MeasureZmodDistEq
public import Proofs.Measure.MeasureDistLogEq6
public import Proofs.Measure.MeasureZmodDist39

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.aux_sym_6797.ZmodDistNs6

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' Q : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)]

def nnrealDef_202 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {Q : ℕ} [NeZero Q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3805 sc Q a) (c : ℝ≥0) (hc : c ≤ 1) : w.AuxNs3805 sc Q (c • a) where
  Y X := c • J.Y X
  eqv := (AuxStruct302.smul c J.toAuxStruct96.toAuxStruct302).eqv
  mean := (AuxStruct302.smul c J.toAuxStruct96.toAuxStruct302).mean
  fix := (AuxStruct302.smul c J.toAuxStruct96.toAuxStruct302).fix
  approx X hX := w.of_nnreal_lem_461 (J.approx X hX) hc (by linarith [sc.aux_sym_5686, sc.aux_sym_10381])
  names X hX := by
    have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
    refine AuxNs26.AuxNs6603.mono sc.ω (J.names X hX) le_rfl fun P _ hP E hE => ?_
    rw [aux_sym_279.eq_of_nnreal_lem_449]
    show dist (c • w.A.auxDef_6224 P (J.Y X)) (w.aux_decl_194 P sc.n (fun m μ => c * a m μ) E) ≤ sc.e
    rw [w.eq_of_zmod_nnreal_lem_55 P J.aux_sym_3831 c hE.1, aux_sym_10020.dist_eq_of_nnreal_lem]
    exact (mul_le_of_le_one_left dist_nonneg hc').trans (hP E hE)
  aux_sym_3831 := J.aux_sym_3831.smul c
  le_one m μ := (mul_le_of_le_one_left (by positivity) hc).trans (J.le_one m μ)
  supp m μ h := J.supp m μ fun h0 => h (by rw [Pi.smul_apply, Pi.smul_apply, h0, _root_.smul_zero])
  hat := J.hat
  log_fld_15 := J.log_fld_15

theorem eq_of_nnreal_lem_189 (c : ℝ≥0) {Γ : σ → Type} [∀ α, Fintype (Γ α)] (F : ∀ α, AuxStruct302 w (Γ α))
    (X : aux_sym_1797 → ∀ α, Γ α) : (AuxStruct302.smul c (AuxStruct302.aux_decl_151 F)).Y X = (AuxStruct302.aux_decl_151 fun α => AuxStruct302.smul c (F α)).Y X := by
  show c • aux_sym_4518 Finset.univ (fun α => (F α).Y fun o => X o α) =
    aux_sym_4518 Finset.univ (fun α => c • (F α).Y fun o => X o α)
  unfold aux_sym_4518
  induction (Finset.univ : Finset σ).toList with
  | nil => exact aux_sym_10020.eq_zero_of_nnreal_lem c
  | cons α l ih => rw [List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons, aux_sym_10020.aux_sym_7451, ih]

theorem sqrt_sum_eq_lem_2 (e : ℝ) (he : 0 ≤ e) :
    Real.sqrt (∑ _α : σ, e ^ 2) = e * Real.sqrt (Fintype.card σ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he,
    mul_comm]

theorem aux_le_lem_5180 (hT : auxDef_12108 sc) : 3 * aux_decl_302 sc 2 + aux_decl_302 sc 3 ≤ aux_decl_302 sc 4 := by
  have aux_sym_4786 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_4786
  have h_step_18917 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h23 : aux_decl_302 sc 2 ≤ aux_decl_302 sc 3 := by
    unfold aux_decl_302
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_44630 : (2 : ℝ) ^ 81 ≤ sc.T := le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 81)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) aux_sym_4786
  have h4 : (4 : ℝ) ≤ sc.T ^ ((2 : ℝ) / 81) := by
    have aux_sym_755 : ((2 : ℝ) ^ 81) ^ ((2 : ℝ) / 81) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← aux_sym_755]
    exact Real.rpow_le_rpow (by positivity) h_step_44630 (by norm_num)
  have hsplit : aux_decl_302 sc 3 = aux_decl_302 sc 4 * (sc.T ^ ((2 : ℝ) / 81))⁻¹ := by
    unfold aux_decl_302
    rw [← Real.rpow_neg h_step_18917.le, ← Real.rpow_add h_step_18917]
    norm_num
  have h_step_19541 : (0 : ℝ) < aux_decl_302 sc 4 := by unfold aux_decl_302; positivity
  have hinv : (sc.T ^ ((2 : ℝ) / 81))⁻¹ ≤ 1 / 4 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h4
  have h3 : aux_decl_302 sc 3 ≤ aux_decl_302 sc 4 / 4 := by
    rw [hsplit]
    calc aux_decl_302 sc 4 * (sc.T ^ ((2 : ℝ) / 81))⁻¹ ≤ aux_decl_302 sc 4 * (1 / 4) :=
          mul_le_mul_of_nonneg_left hinv h_step_19541.le
      _ = aux_decl_302 sc 4 / 4 := by ring
  linarith

theorem card_of_log_nnreal_lem_8 {a : σ → ℕ → ℝ → ℝ≥0} (hT : auxDef_12108 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (ζ : ∀ α, ZmodDistLogStruct2 w sc (q α) (a α)) (ζ' : ∀ α, ZmodDistLogStruct2 w sc (q' α) (a α)) (hζ : ∀ α, ZmodNnrealStruct (ζ α))
    (hζ' : ∀ α, ZmodNnrealStruct (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_step_49029 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : ∀ α, w.AuxNs3805 sc (Q α) (a α))
    (h_step_20908 : ∀ α, w.AuxNs3805 sc (q α) (a α)) (h_step_52269 : ∀ α, w.AuxNs3805 sc (q' α) (a α)) :
    aux_sym_7087 (zmod_nnreal_aux (1 / 2) q' (AuxNs207.add (AuxStruct302.aux_sym_8746 (1 / 2)) (AuxStruct302.smul (1 / 2) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302))))
      (AuxStruct302.box (AuxStruct302.aux_sym_8746 (1 / 2)) (AuxStruct302.smul (1 / 2) (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302)))
      (aux_decl_302 sc 4 * √(Fintype.card σ)) := by
  have aux_sym_4786 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_4786
  have h_step_18917 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have aux_sym_2708 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ aux_sym_9572
  have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
  have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hc1 : (1 / 2 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe, hc, NNReal.coe_one]; norm_num
  have h_step_31210 : (3 / 4 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, NNReal.coe_div]; norm_num
  have h_step_14040 : (sc.T)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [hc]
    have h2 : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) aux_sym_4786
    calc (sc.T)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
      _ = 1 / 2 := by norm_num
  have aux_sym_4030 : ∀ α, (3 / 4 : ℝ≥0) • a α = (1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α) := fun α => by
    funext m μ
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [← NNReal.coe_inj]
    push_cast
    ring
  have h_step_36984 : ∀ α, w.AuxNs3805 sc (Q α) ((1 / 2 : ℝ≥0) • a α) := fun α => nnrealDef_202 (_J α) _ hc1
  have h_step_28174 : ∀ α, w.AuxNs3805 sc (Q α) ((1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α)) := fun α =>
    aux_sym_4030 α ▸ nnrealDef_202 (_J α) _ h_step_31210
  have h_step_48119 : ∀ α, w.AuxNs3805 sc (q α) ((1 / 2 : ℝ≥0) • a α) := fun α => nnrealDef_202 (h_step_20908 α) _ hc1
  have h_step_29623 : ∀ α, w.AuxNs3805 sc (q α) ((1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α)) := fun α =>
    aux_sym_4030 α ▸ nnrealDef_202 (h_step_20908 α) _ h_step_31210
  have h_step_25256 : ∀ α, w.AuxNs3805 sc (q' α) ((1 / 2 : ℝ≥0) • a α) := fun α => nnrealDef_202 (h_step_52269 α) _ hc1
  have h_step_46377 : ∀ α, w.AuxNs3805 sc (q' α) ((1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α)) := fun α =>
    aux_sym_4030 α ▸ nnrealDef_202 (h_step_52269 α) _ h_step_31210
  have h_step_3981 : ∀ α, (q α : ℝ) ≤ Q α := fun α =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_53901) (hQ α)
  have h_step_22689 : ∀ α, (q' α : ℝ) ≤ q α := fun α =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) aux_sym_2708) (hq α)
  have hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α =>
    le_trans (Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos _)) (h_step_3981 α)) (h_step_49029 α)
  have h_step_12648 : ∀ α, Real.log (q' α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α =>
    le_trans (Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos _)) (h_step_22689 α)) (hlq α)
  have h_step_39112 : ∀ α, (q' α : ℝ) * sc.T ^ 10 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (h_step_22689 α) (by positivity)) (hQ α)
  choose h_step_47861 _ h_step_23313 using fun α => eq_of_log_nnreal_lem_2 hT (hlq α) (h_step_48119 α)
  choose h_step_42567 _ h_step_50914 using fun α => eq_of_log_nnreal_lem_2 hT (hlq α) (h_step_29623 α)
  choose h_step_2980 _ h_step_16108 using fun α => eq_of_log_nnreal_lem_2 hT (h_step_12648 α) (h_step_25256 α)
  choose h_step_25248 _ h_step_53479 using fun α => eq_of_log_nnreal_lem_2 hT (h_step_12648 α) (h_step_46377 α)
  have hA := fun α => of_log_nnreal_lem_8 (1 / 2) (hQ α) (h_step_49029 α) hT (_J α) (h_step_36984 α) (h_step_28174 α) (h_step_50914 α) (hζ α) (h_step_23313 α)
  have hA' := fun α => of_log_nnreal_lem_8 (1 / 2) (h_step_39112 α) (h_step_49029 α) hT (_J α) (h_step_36984 α) (h_step_28174 α) (h_step_53479 α) (hζ' α) (h_step_16108 α)
  have h_step_7756 : 0 ≤ aux_decl_302 sc 2 := by unfold aux_decl_302; positivity
  set E2 := (1 + ((1 / 2 : ℝ≥0) : ℝ)) * aux_decl_302 sc 2 with aux_sym_2947
  have h_step_30445 : 0 ≤ E2 := by rw [aux_sym_2947, hc]; positivity
  have h_step_21912 : aux_sym_7087 (AuxStruct302.aux_decl_151 fun α => AuxStruct302.smul (1 / 2) (ζ α).toAuxStruct302) (AuxStruct302.aux_decl_151 fun α => (h_step_47861 α).toAuxStruct302)
      (E2 * √(Fintype.card σ)) := by
    have h := AuxNs207.aux_sym_7087.aux_decl_151 (e := fun _ => E2) hA
    beta_reduce at h
    rwa [sqrt_sum_eq_lem_2 E2 h_step_30445] at h
  have h_step_47474 : aux_sym_7087 (AuxStruct302.aux_decl_151 fun α => AuxStruct302.smul (1 / 2) (ζ' α).toAuxStruct302) (AuxStruct302.aux_decl_151 fun α => (h_step_2980 α).toAuxStruct302)
      (E2 * √(Fintype.card σ)) := by
    have h := AuxNs207.aux_sym_7087.aux_decl_151 (e := fun _ => E2) hA'
    beta_reduce at h
    rwa [sqrt_sum_eq_lem_2 E2 h_step_30445] at h
  have hB := card_of_log_nnreal_lem (q := q) (q' := q') (Q := Q) (a := fun α => (1 / 2 : ℝ≥0) • a α)
    (θ := 1 / 2) h_step_14040 hc1 hT hσ h_step_47861 h_step_2980 h_step_23313 h_step_16108 hq hQ h_step_49029 h_step_36984
  have h_step_42453 : aux_sym_7087 (AuxNs207.add (AuxStruct302.aux_sym_8746 (1 / 2)) (AuxStruct302.smul (1 / 2) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)))
      (nnreal_aux (1 / 2) id (AuxStruct302.aux_decl_151 fun α => (h_step_47861 α).toAuxStruct302)) (E2 * √(Fintype.card σ)) := by
    intro X hX
    have e1 : (AuxNs207.add (AuxStruct302.aux_sym_8746 (1 / 2)) (AuxStruct302.smul (1 / 2) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302))).Y X =
        (1 / 2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X ⊞₂ (AuxStruct302.smul (1 / 2) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)).Y X := rfl
    have e2 : (nnreal_aux (1 / 2) id (AuxStruct302.aux_decl_151 fun α => (h_step_47861 α).toAuxStruct302)).Y X =
        (AuxStruct302.aux_decl_151 fun α => (h_step_47861 α).toAuxStruct302).Y X ⊞₂ (1 / 2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X := rfl
    rw [e1, e2, aux_sym_7494 ((AuxStruct302.aux_decl_151 fun α => (h_step_47861 α).toAuxStruct302).Y X)]
    refine le_trans (dist_lem_19 _ _ _ _) ?_
    rw [dist_self, zero_add, eq_of_nnreal_lem_189]
    exact h_step_21912 X hX
  intro V hV
  have hV2 : AuxNs2909 fun o => (V o).2 := aux_sym_10511 (E := fun o => (V o).1) (E' := fun o => (V o).2) hV
  have h1 := aux_sym_7357.aux_sym_7087.zmod_nnreal_aux (q' := q') (1 / 2) h_step_42453 V hV
  have h2 := hB V hV
  have h3 : dist ((AuxStruct302.box (AuxStruct302.aux_sym_8746 (1 / 2)) (AuxStruct302.aux_decl_151 fun α => (h_step_2980 α).toAuxStruct302)).Y V)
      ((AuxStruct302.box (AuxStruct302.aux_sym_8746 (1 / 2)) (AuxStruct302.smul (1 / 2) (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302))).Y V) ≤
        E2 * √(Fintype.card σ) := by
    have aux_sym_7858 : ∀ (y : AuxStruct302 w (∀ α, ZMod (q' α))),
        (AuxStruct302.box (AuxStruct302.aux_sym_8746 (1 / 2)) y).Y V =
          (AuxStruct302.aux_sym_8746 (1 / 2) : AuxStruct302 w (∀ α, ZMod (q α))).Y (fun o => (V o).1) ⊞₂ y.Y (fun o => (V o).2) :=
      fun _ => rfl
    rw [aux_sym_7858, aux_sym_7858]
    refine le_trans (dist_lem_19 _ _ _ _) ?_
    rw [dist_self, zero_add, eq_of_nnreal_lem_189, dist_comm]
    exact h_step_47474 _ hV2
  have hs := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  have hE := aux_le_lem_5180 hT
  calc _ ≤ _ := dist_triangle4 _ _ _ _
    _ ≤ E2 * √(Fintype.card σ) + aux_decl_302 sc 3 * √(Fintype.card σ) + E2 * √(Fintype.card σ) := by
      gcongr
    _ = (3 * aux_decl_302 sc 2 + aux_decl_302 sc 3) * √(Fintype.card σ) := by rw [aux_sym_2947, hc]; ring
    _ ≤ aux_decl_302 sc 4 * √(Fintype.card σ) := mul_le_mul_of_nonneg_right hE hs

end aux_sym_10207.AuxNs259.aux_sym_6797.ZmodDistNs6

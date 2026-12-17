module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureZmodDistLe64
public import Proofs.Measure.MeasurePrimeFilterEq6
public import Proofs.Measure.MeasureZmodPrime83
public import Proofs.Measure.MeasureExpLog19
public import Proofs.Measure.MeasureZmodPrimeNeZero6
public import Proofs.Measure.MeasureDistSqrtLe
public import Proofs.Measure.MeasureZmodCoprimeLe2
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Metric.DistNnrealFinset19
public import Proofs.Metric.DistNnrealFinset16
public import Proofs.Measure.MeasureZmodPrimeEq51
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.General.LogLt4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section



namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

theorem dist_log_le_lem_49 (hH : expNnrealDef_4) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, aux_sym_2776 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α),
    ∀ (B' : aux_sym_1797 → aux_sym_2880 (κ := κ) Q) (X : aux_sym_1797 → aux_sym_8954 𝓔 N), AuxNs2909 (aux_sym_352 B' X) →
      dist ((aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302).Y X ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B')
        ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun o => zmodFinsetDef_12 1 (B' o) (X o)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B') ≤
        aux_sym_7357.aux_decl_302 sc 5 := by
  classical
  obtain ⟨aux_sym_2291, h_step_39555⟩ := aux_sym_10207.AuxNs4430.MeasureExpNs9.aux_lem_5180 hH 100
  obtain ⟨cF, h_step_36154⟩ := aux_sym_10207.AuxNs204.zmod_prime_ne_zero_lem_5 hH 100
  refine ⟨10, aux_sym_2291 + cF + 100, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS 𝓔 hinj aux_sym_2776 h_step_15686 h_step_33487 Q _ hQ h_step_6634 J B' X hU
  have hε := hS.ε_pos
  obtain ⟨q₀, h_step_13674, h_step_50341, h_step_50826⟩ : ∃ q₀ : ℕ, q₀.Prime ∧ 4 / ε ≤ q₀ ∧ (q₀ : ℝ) ≤ 10 / ε := by
    have hn : ⌈4 / ε⌉₊ ≠ 0 := by
      have : 0 < 4 / ε := by positivity
      exact (Nat.ceil_pos.2 this).ne'
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul _ hn
    refine ⟨p, hp, ?_, ?_⟩
    · have h1 : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈4 / ε⌉₊ : ℝ) < p := by exact_mod_cast hlt
      linarith
    · have h1 : (⌈4 / ε⌉₊ : ℝ) < 4 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (p : ℝ) ≤ 2 * ⌈4 / ε⌉₊ := by exact_mod_cast hle
      have h3 : 2 ≤ 2 / ε := by
        rw [le_div_iff₀ hε]; nlinarith [hS.aux_sym_4997]
      have h4 : (10 : ℝ) / ε = 2 * (4 / ε) + 2 / ε := by ring
      linarith
  have h_step_35940 : ∀ α : AuxStruct196 κ m, aux_sym_10207.AuxNs4430.AuxNs1802 aux_sym_2291 sc g q₀ (i₀ - kl) (kl + aux_sym_2565) m (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) N :=
    fun α => aux_sym_10207.AuxNs1335.of_prime_nnreal_lem_4 hE hS (by norm_num) (by omega) h_step_13674 h_step_50341 h_step_50826 α
  have h_step_20047 : ∀ α : AuxStruct196 κ m, aux_sym_10207.AuxNs4430.AuxNs1802 cF sc g q₀ (i₀ - kl) (kl + aux_sym_2565) m (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) N :=
    fun α => aux_sym_10207.AuxNs1335.of_prime_nnreal_lem_4 hE hS (by norm_num) (by omega) h_step_13674 h_step_50341 h_step_50826 α
  have h_step_44532 : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 12 ≤ 5000)) hE.aux_sym_4140.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_step_44532
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_13241 : sc.T ^ 100 ≤ sc.T ^ (aux_sym_2291 + cF + 100) := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_49552 : 2 * sc.T ^ 10 ≤ sc.T ^ 100 := by
    have h1 : sc.T ^ 100 = sc.T ^ 90 * sc.T ^ 10 := by rw [← pow_add]
    have h2 : (2 : ℝ) ≤ sc.T ^ 90 := le_trans (by norm_num) (le_trans h_step_44532 (le_self_pow₀ aux_sym_9572 (by norm_num)))
    rw [h1]; nlinarith [pow_pos aux_sym_4786 10]
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 : (1 : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      push_cast
      linarith [hS.aux_sym_4997]
    have h2 : (1 : ℝ) ≤ (((10 : ℕ) : ℝ) / ε) ^ r := one_le_pow₀ h1
    have h3 : sc.T ≤ sc.T ^ (aux_sym_2291 + cF + 100) := le_self_pow₀ aux_sym_9572 (by omega)
    have h4 := hS.aux_sym_3267
    have h5 : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) h_step_44532
    have aux_sym_10106 : sc.T ^ (aux_sym_2291 + cF + 100) ≤ (((10 : ℕ) : ℝ) / ε) ^ r * sc.T ^ (aux_sym_2291 + cF + 100) :=
      le_mul_of_one_le_left (by positivity) h2
    linarith
  have h_step_28403 : (N : ℝ) / 2 ≤ aux_sym_2776 := by
    obtain ⟨h_step_36316⟩ : Nonempty aux_sym_1797 := inferInstance
    have hκ' : 0 < κ := by
      rw [hS.fld_690]
      exact Nat.ceil_pos.2 (by positivity)
    let α₁ : AuxStruct196 κ m := (⟨0, hκ'⟩, 0)
    let e := (X h_step_36316).1
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) ≤ N := by linarith
      exact_mod_cast this
    have aux_sym_1515 : (((N - 1 : ℕ) : ZMod N)).val = N - 1 := ZMod.val_natCast_of_lt (by omega)
    have h1 := h_step_15686 (e, fun _ => 0) α₁
    have h2 := h_step_15686 (e, fun _ => ((N - 1 : ℕ) : ZMod N)) α₁
    simp only [finsetDef_400, ZMod.val_zero, aux_sym_1515] at h1 h2
    push_cast [Nat.cast_sub hN1] at h1 h2
    set z : ℤ := (e : AuxStruct196 κ m → ℤ) α₁
    rcases le_or_gt 0 z with hz | hz
    · have hz' : (0 : ℝ) ≤ z := by exact_mod_cast hz
      have h3 := le_abs_self ((N : ℝ) * z + ((N : ℝ) - 1))
      have h4 : (0 : ℝ) ≤ N * z := by positivity
      linarith
    · have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      rw [add_zero] at h1
      have h3 := neg_le_abs ((N : ℝ) * z)
      have h4 : (N : ℝ) * z ≤ -N := by nlinarith
      linarith
  have h_step_17581 : ∀ i, (N : ℝ) * sc.T ^ 10 ≤ Q i := by
    intro i
    refine le_trans ?_ (hQ i)
    have aux_sym_6804 : (0 : ℝ) ≤ N := by linarith
    calc (N : ℝ) * sc.T ^ 10 = (N / 2) * (2 * sc.T ^ 10) := by ring
      _ ≤ aux_sym_2776 * sc.T ^ (aux_sym_2291 + cF + 100) := by
        apply mul_le_mul h_step_28403 (h_step_49552.trans h_step_13241) (by positivity) (by linarith)
  have h_step_42729 : ∀ i, Real.log (Q i) ≤ sc.T / 2 := by
    intro i
    refine (h_step_6634 i).trans ?_
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  have hκ : 0 < κ := by
    rw [hS.fld_690]
    exact Nat.ceil_pos.2 (by positivity)
  let α₀ : AuxStruct196 κ m := (⟨0, hκ⟩, 0)
  choose hG he hJ' Q₂ h_step_25039 hQ₂ h_step_44939 h_step_18401 using fun α : AuxStruct196 κ m =>
    h_step_39555 w sc g q₀ (i₀ - kl) (kl + aux_sym_2565) m (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) N (h_step_35940 α) (Q α.2) (h_step_17581 α.2) (h_step_42729 α.2) (J α)
  have : ∀ α, NeZero (Q₂ α) := h_step_25039
  let sc' := aux_sym_10207.AuxNs4430.MeasureExpNs9.aux_decl_670 sc 100 (hG α₀) (he α₀)
  let J' : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc' (Q α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) := fun α => (hJ' α).choose
  have h_step_40512 : ∀ α, (J' α).Y = (J α).Y := fun α => (hJ' α).choose_spec
  let J₂ : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc' (Q₂ α) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) := fun α => (h_step_18401 α).some
  obtain ⟨I, hI⟩ : Loc (aux_sym_352 B' X) := hU.1
  obtain ⟨D, JD, hdisj, h_step_32482, h_step_12696⟩ := aux_lem_31689 (∀ α : AuxStruct196 κ m, ZMod (Q₂ α)) I
  have h_step_26455 : Indep (aux_sym_352 B' X) D :=
    of_finset_lem_76 hI (aux_sym_1069.aux_sym_10659 h_step_12696) hdisj
  have hB' : AuxNs2909 B' := ((aux_sym_3104).1 hU).1
  have hX : AuxNs2909 X := ((aux_sym_3104).1 hU).2.1
  have hB'X : Indep B' X := ((aux_sym_3104).1 hU).2.2
  have h_step_29993 : AuxNs2909 (aux_sym_352 (aux_sym_352 B' X) D) := (aux_sym_3104).2 ⟨hU, h_step_32482, h_step_26455⟩
  have h_step_832 : AuxNs2909 fun ω => (B' ω, X ω, D ω) :=
    AuxNs207.aux_lem_24513 (aux_lem_11283 (Equiv.prodAssoc _ _ _).bijective) _ h_step_29993
  let ι : aux_sym_2880 (κ := κ) Q → ∀ α : AuxStruct196 κ m, ZMod (Q₂ α) := fun b α => (((b α).val : ℤ) : ZMod (Q₂ α))
  let B'' : aux_sym_1797 → ∀ α : AuxStruct196 κ m, ZMod (Q₂ α) := fun ω => D ω + ι (B' ω)
  let F : ∀ α : AuxStruct196 κ m, AuxStruct302 w (ZMod (Q α.2)) := fun α => (J α).toAuxStruct96.toAuxStruct302
  let F₂ : ∀ α : AuxStruct196 κ m, AuxStruct302 w (ZMod (Q₂ α)) := fun α => (J₂ α).toAuxStruct96.toAuxStruct302
  let V : aux_sym_1797 → aux_sym_2880 (κ := κ) Q := fun o => zmodFinsetDef_12 1 (B' o) (X o)
  let V₂ : aux_sym_1797 → ∀ α : AuxStruct196 κ m, ZMod (Q₂ α) := fun ω α => D ω α + ((((B' ω α).val : ℤ) + finsetDef_400 𝓔 N (X ω) α : ℤ) : ZMod (Q₂ α))
  have h_step_22935 : AuxNs2909 V := AuxNs207.aux_lem_24513 of_finset_lem_362 (aux_sym_352 B' X) hU
  have h_step_47127 : AuxNs2909 V₂ := by
    have h1 : AuxNs2909 (aux_sym_352 D (aux_sym_352 B' X)) := (aux_sym_3104).2 ⟨h_step_32482, hU, h_step_26455.symm⟩
    have h2 := AuxNs2909.aux_lem_5600 h1 (fun p : aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N => fun α : AuxStruct196 κ m =>
      ((((p.1 α).val : ℤ) + finsetDef_400 𝓔 N p.2 α : ℤ) : ZMod (Q₂ α)))
    exact ((aux_sym_3104).1 h2).1
  set a := (AuxStruct302.aux_decl_151 F).Y V with h_step_6211
  set a₂ := (AuxStruct302.aux_decl_151 F₂).Y V₂ with h_step_16453
  have ha : a.aux_sym_181 = 0 := (AuxStruct302.aux_decl_151 F).mean V h_step_22935
  have aux_sym_8343 : aux_sym_34 (aux_sym_352 B' X) a := aux_sym_34.mono ((AuxStruct302.aux_decl_151 F).fix V h_step_22935) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [V, h.1, h.2])
  have ha₂ : a₂.aux_sym_181 = 0 := (AuxStruct302.aux_decl_151 F₂).mean V₂ h_step_47127
  have h_step_13395 : aux_sym_34 (aux_sym_352 (fun ω => D ω + ι (B' ω)) X) a₂ := aux_sym_34.mono ((AuxStruct302.aux_decl_151 F₂).fix V₂ h_step_47127) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    funext α
    have h1 := congrFun h.1 α
    simp only [V₂, ι, Pi.add_apply] at h1 ⊢
    push_cast at h1 ⊢
    rw [← add_assoc, ← add_assoc, h1, h.2])
  have hcard : ∀ α, (Q₂ α : ℝ) ≤ Real.exp sc'.T := by
    intro α
    have hpos : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α))
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.2
    show Real.log (Q₂ α) ≤ 4 * sc.T
    linarith [h_step_44939 α]
  have aux_sym_6679 : ∀ α : AuxStruct196 κ m, aux_sym_2776 / (Q α.2 : ℝ) ≤ 1 / 8 := by
    intro α
    have hpos : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α.2))
    rw [div_le_iff₀ hpos]
    have h_step_21241 : (8 : ℝ) ≤ sc.T ^ (aux_sym_2291 + cF + 100) := le_trans (le_trans (by norm_num) h_step_44532) (le_self_pow₀ aux_sym_9572 (by omega))
    have := hQ α.2
    nlinarith
  have aux_sym_6653 := aux_sym_10207.AuxNs1335.zmod_dist_le_of_exp_lem w J' J₂ (fun α => hQ₂ α) hcard h_step_832 (fun x α => finsetDef_400 𝓔 N x α)
    (fun x α => h_step_15686 x α) aux_sym_6679
  have hA : (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302).Y
      (fun ω α => B' ω α + ((finsetDef_400 𝓔 N (X ω) α : ℤ) : ZMod (Q α.2))) = a := by
    show AuxStruct302.auxDef_6884 _ _ = AuxStruct302.auxDef_6884 _ _
    unfold AuxStruct302.auxDef_6884
    congr 1
    funext α
    show (J' α).Y _ = (J α).Y _
    rw [h_step_40512 α]
    congr 1
    funext ω
    simp [V, zmodFinsetDef_12]
  rw [hA] at aux_sym_6653
  have h_step_19489 : ∀ α (B₀ : aux_sym_1797 → ZMod (Q α.2)) (X₀ : aux_sym_1797 → ZMod N), AuxNs2909 (aux_sym_352 B₀ X₀) →
      aux_sym_6129 ((F α).Y (aux_sym_76 B₀ (aux_sym_1850 X₀))) (aux_sym_9505 w.A.toAuxStruct53 B₀) ≤ (sc.T ^ 100)⁻¹ := by
    intro α B₀ X₀ hu
    obtain ⟨hR, h_step_32086, hp, h_step_26731, h_step_40477, aux_sym_4200, hmn, hst, h_step_22516, hon, hsupp, h_step_23624, -⟩ := h_step_20047 α
    exact h_step_36154 w sc g hR h_step_32086 q₀ hp h_step_26731 (i₀ - kl) (kl + aux_sym_2565) h_step_40477 aux_sym_4200 (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) m hmn hst h_step_22516 hon
      hsupp N h_step_23624 (Q α.2) (h_step_17581 α.2) (h_step_42729 α.2) (J α) B₀ X₀ hu
  have h_step_43524 := aux_sym_10207.AuxNs1335.zmod_card_le_lem_7 w F (N := N) (B := B') (E := fun ω => (X ω).1)
    (Ξ := fun ω => (X ω).2) hU (fun e α => (N : ℤ) * e.1 α) h_step_19489
  have hV : (fun ω α => B' ω α + (((N : ℤ) * ((X ω).1 : AuxStruct196 κ m → ℤ) α + (((X ω).2 α).val : ℤ) : ℤ) :
      ZMod (Q α.2))) = V := by
    funext ω α
    simp [V, zmodFinsetDef_12, finsetDef_400]
  rw [hV] at h_step_43524
  have h_step_13266 := aux_sym_10207.AuxNs204.dist_sqrt_le_lem w.A h_step_832 ι ha aux_sym_8343 ha₂ h_step_13395 aux_sym_6653 h_step_43524
  have h_step_35565 : (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302).Y X = aux_decl_921 X (a ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B') := by
    unfold aux_sym_5996
    rw [aux_sym_10207.AuxStruct302.aux_eq_lem_10801 _ B' X hU]
    simp only [AuxNs207.nnreal_aux, AuxNs207.aux_sym_254, AuxStruct302.aux_sym_254, one_smul]
    rfl
  rw [h_step_35565, dist_comm]
  refine h_step_13266.2.2.trans ?_
  have hΘ := hS.aux_sym_1209
  have h_step_26114 : (Fintype.card (AuxStruct196 κ m) : ℝ) ≤ sc.T := by
    have hcard : (Fintype.card (AuxStruct196 κ m) : ℝ) = κ * (m + 1) := by
      simp [AuxStruct196, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h1 : (κ : ℝ) ≤ Θ := hS.fld_2473
    have h2 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.fld_1062) hS.r_le
    have h3 : Θ ^ 3 ≤ Θ ^ (aux_sym_2291 + cF + 100) := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 := hS.fld_748
    have h5 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul h1 (by linarith) (by positivity) (by linarith)
    have aux_sym_10106 : Θ * (Θ + 1) ≤ Θ ^ 3 := by nlinarith
    linarith
  have h_step_14151 : H B' ≤ sc.T ^ 2 := by
    rw [AuxNs2909.H hB']
    have hc : (Fintype.card (aux_sym_2880 (κ := κ) Q) : ℝ) = ∏ α : AuxStruct196 κ m, (Q α.2 : ℝ) := by
      simp [aux_sym_2880, Fintype.card_pi, ZMod.card]
    rw [hc, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α.2))]
    calc ∑ α : AuxStruct196 κ m, Real.log (Q α.2) ≤ ∑ _α : AuxStruct196 κ m, sc.T / 2 :=
          Finset.sum_le_sum fun α _ => h_step_42729 α.2
      _ = (Fintype.card (AuxStruct196 κ m) : ℝ) * (sc.T / 2) := by simp
      _ ≤ sc.T ^ 2 := by nlinarith
  have h_step_28532 : sc'.e ≤ (sc.T ^ 21)⁻¹ := by
    show ((4 * sc.T) ^ (100 + 1))⁻¹ ≤ (sc.T ^ 21)⁻¹
    apply inv_anti₀ (by positivity)
    calc sc.T ^ 21 ≤ sc.T ^ (100 + 1) := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
      _ ≤ (4 * sc.T) ^ (100 + 1) := pow_le_pow_left₀ aux_sym_4786.le (by linarith) _
  have h_step_13443 : sc'.τ ≤ (sc.T ^ 84)⁻¹ := by
    show sc.τ ≤ (sc.T ^ 84)⁻¹
    have h_step_50953 : sc.e ≤ (sc.T ^ 20)⁻¹ := by
      have h0 := hE.aux_sym_4140.2.2
      have h_step_41701 : sc.T ^ (20 : ℝ) = sc.T ^ (20 : ℕ) := by
        rw [← Real.rpow_natCast]
        norm_num
      rwa [Real.rpow_neg aux_sym_4786.le, h_step_41701] at h0
    have hq : sc.e / sc.T ≤ (sc.T ^ 21)⁻¹ := by
      rw [div_le_iff₀ aux_sym_4786]
      calc sc.e ≤ (sc.T ^ 20)⁻¹ := h_step_50953
        _ = (sc.T ^ 21)⁻¹ * sc.T := by
          rw [show sc.T ^ 21 = sc.T ^ 20 * sc.T from pow_succ _ _, mul_inv, mul_assoc, inv_mul_cancel₀ aux_sym_4786.ne',
            mul_one]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.fld_2523
      _ ≤ ((sc.T ^ 21)⁻¹) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.aux_sym_1729.le aux_sym_4786.le) hq 4
      _ = (sc.T ^ 84)⁻¹ := by rw [inv_pow, ← pow_mul]
  have h_step_21995 : 0 < aux_sym_2776 := by linarith
  have hy0 : ∀ α : AuxStruct196 κ m, 0 ≤ aux_sym_2776 / (Q α.2 : ℝ) := fun α => div_nonneg h_step_21995.le (Nat.cast_nonneg _)
  have hy : ∀ α : AuxStruct196 κ m, aux_sym_2776 / (Q α.2 : ℝ) ≤ (sc.T ^ 100)⁻¹ := by
    intro α
    have hpos : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α.2))
    rw [div_le_iff₀ hpos, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have := hQ α.2
    nlinarith
  have hfin := aux_sym_10207.AuxNs1335.card_sum_le_lem_4 (fun α : AuxStruct196 κ m => aux_sym_2776 / (Q α.2 : ℝ)) h_step_44532 sc'.aux_sym_1729.le h_step_28532 sc'.aux_sym_3445.le h_step_13443 hy0 hy
    h_step_26114 h_step_14151
  exact hfin

end aux_sym_10207.Filter

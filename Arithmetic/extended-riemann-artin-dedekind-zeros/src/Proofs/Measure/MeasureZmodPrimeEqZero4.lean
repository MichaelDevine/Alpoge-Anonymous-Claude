module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureZmodDistLe64
public import Proofs.Measure.MeasurePrimeFilterEq6
public import Proofs.Measure.MeasureZmodPrime83
public import Proofs.Measure.MeasureZmodPrimeNeZero6
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.General.NnrealEqZero3
public import Proofs.Finset.NnrealFinsetCard19
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Measure.MeasureLinIndepZmodEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureZmodNs96

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem zmod_log_eq_zero_lem_2 (hH : expNnrealDef_4) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, aux_sym_2776 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
    ∀ (X₀ : aux_sym_1797 → aux_sym_8954 𝓔 N) (D : aux_sym_1797 → (AuxStruct196 κ m → ZMod N₁)) (B' : aux_sym_1797 → aux_sym_2880 (κ := κ) Q),
      AuxNs2909 (fun o => (X₀ o, D o, B' o)) →
      aux_sym_6129 ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y
            (fun o => zmodDef_292 (Q := fun α : AuxStruct196 κ m => Q α.2) (q := fun _ => N₁) (zmodFinsetDef_12 1 (B' o) (X₀ o)) (D o)))
               (aux_sym_9505 w.A.toAuxStruct53 (fun o => zmodFinsetDef_12 1 (B' o) (X₀ o))) ≤ aux_sym_7357.aux_decl_302 sc 1 ∧
      aux_sym_6129 ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y
            (fun o => zmodDef_292 (Q := fun α : AuxStruct196 κ m => Q α.2) (q := fun _ => N₁) (zmodFinsetDef_12 1 (B' o) (X₀ o)) (D o)))
               (aux_sym_9505 w.A.toAuxStruct53 X₀) = 0 ∧
      aux_sym_6129 ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y
            (fun o => zmodDef_292 (Q := fun α : AuxStruct196 κ m => Q α.2) (q := fun _ => N₁) (zmodFinsetDef_12 1 (B' o) (X₀ o)) (D o)))
               (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (fun o => zmodFinsetDef_12 1 (B' o) (X₀ o)) X₀)) =
        aux_sym_6129 ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y
                 (fun o => zmodDef_292 (Q := fun α : AuxStruct196 κ m => Q α.2) (q := fun _ => N₁) (zmodFinsetDef_12 1 (B' o) (X₀ o)) (D o)))
          (aux_sym_9505 w.A.toAuxStruct53 (fun o => zmodFinsetDef_12 1 (B' o) (X₀ o))) := by
  classical
  obtain ⟨cF, h_step_36154⟩ := aux_sym_10207.AuxNs204.zmod_prime_ne_zero_lem_5 hH 100
  refine ⟨10, cF + 100, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS 𝓔 hinj aux_sym_2776 h_step_15686 h_step_33487 Q _ hQ h_step_6634 J N₁ _ h_step_26125 hN₁ X₀ D B' hU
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
  have h_step_20047 : ∀ α : AuxStruct196 κ m, aux_sym_10207.AuxNs4430.AuxNs1802 cF sc g q₀ (i₀ - kl) (kl + aux_sym_2565) m (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) N :=
    fun α => aux_sym_10207.AuxNs1335.of_prime_nnreal_lem_4 hE hS (by norm_num) (by omega) h_step_13674 h_step_50341 h_step_50826 α
  have h_step_44532 : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 12 ≤ 5000)) hE.aux_sym_4140.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_step_44532
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 : (1 : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      push_cast
      linarith [hS.aux_sym_4997]
    have h2 : (1 : ℝ) ≤ (((10 : ℕ) : ℝ) / ε) ^ r := one_le_pow₀ h1
    have h3 : sc.T ≤ sc.T ^ (cF + 100) := le_self_pow₀ aux_sym_9572 (by omega)
    have h4 := hS.aux_sym_3267
    have h5 : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) h_step_44532
    have aux_sym_10106 : sc.T ^ (cF + 100) ≤ (((10 : ℕ) : ℝ) / ε) ^ r * sc.T ^ (cF + 100) :=
      le_mul_of_one_le_left (by positivity) h2
    linarith
  have h_step_28403 : (N : ℝ) / 2 ≤ aux_sym_2776 := by
    obtain ⟨h_step_36316⟩ : Nonempty aux_sym_1797 := inferInstance
    have hκ' : 0 < κ := by
      rw [hS.fld_690]
      exact Nat.ceil_pos.2 (by positivity)
    let α₁ : AuxStruct196 κ m := (⟨0, hκ'⟩, 0)
    let e := (X₀ h_step_36316).1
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
  have h_step_17581 : ∀ i, (N₁ : ℝ) * sc.T ^ 10 ≤ Q i := by
    intro i
    refine le_trans h_step_26125 (le_trans ?_ (hQ i))
    have h2 : (2 : ℝ) ≤ sc.T ^ (cF + 100) :=
      le_trans (le_trans (by norm_num) h_step_44532) (le_self_pow₀ aux_sym_9572 (by omega))
    have aux_sym_6804 : (0 : ℝ) ≤ N := by linarith
    calc (N : ℝ) = (N / 2) * 2 := by ring
      _ ≤ aux_sym_2776 * sc.T ^ (cF + 100) := mul_le_mul h_step_28403 h2 (by norm_num) (by linarith)
  have h_step_42729 : ∀ i, Real.log (Q i) ≤ sc.T / 2 := by
    intro i
    refine (h_step_6634 i).trans ?_
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  have h_step_9803 : (q₀ : ℝ) ^ m * sc.T ^ cF ≤ N₁ := by
    have h_step_42554 : (1 : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      push_cast
      linarith [hS.aux_sym_4997]
    have h_step_32044 : (q₀ : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by push_cast; exact h_step_50826
    have h1 : (q₀ : ℝ) ^ m ≤ (((10 : ℕ) : ℝ) / ε) ^ r :=
      le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_32044 m) (pow_le_pow_right₀ h_step_42554 hS.fld_1062)
    have h2 : sc.T ^ cF ≤ sc.T ^ (cF + 100) := pow_le_pow_right₀ aux_sym_9572 (by omega)
    refine le_trans ?_ hN₁
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have h_step_26114 : (Fintype.card (AuxStruct196 κ m) : ℝ) ≤ sc.T := by
    have hΘ := hS.aux_sym_1209
    have hcard : (Fintype.card (AuxStruct196 κ m) : ℝ) = κ * (m + 1) := by
      simp [AuxStruct196, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h1 : (κ : ℝ) ≤ Θ := hS.fld_2473
    have h2 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.fld_1062) hS.r_le
    have h3 : Θ ^ 3 ≤ Θ ^ (cF + 100) := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 := hS.fld_748
    have h5 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul h1 (by linarith) (by positivity) (by linarith)
    have aux_sym_10106 : Θ * (Θ + 1) ≤ Θ ^ 3 := by nlinarith
    linarith
  let B'' : aux_sym_1797 → aux_sym_2880 (κ := κ) Q := fun o => zmodFinsetDef_12 1 (B' o) (X₀ o)
  have hU' : AuxNs2909 (aux_sym_352 B' (aux_sym_352 X₀ D)) := by
    let e : aux_sym_8954 𝓔 N × ((AuxStruct196 κ m → ZMod N₁) × aux_sym_2880 (κ := κ) Q) ≃ aux_sym_2880 (κ := κ) Q × (aux_sym_8954 𝓔 N × (AuxStruct196 κ m → ZMod N₁)) :=
      { toFun := fun p => (p.2.2, p.1, p.2.1), invFun := fun p => (p.2.1, p.2.2, p.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact AuxNs207.aux_lem_24513 (aux_lem_11283 e.bijective) _ hU
  have hV : AuxNs2909 (aux_sym_352 B'' (aux_sym_352 X₀ D)) := by
    have h := AuxNs2909.aux_lem_5600 hU' (fun p : aux_sym_8954 𝓔 N × (AuxStruct196 κ m → ZMod N₁) =>
      (fun α => (((1 : ℤ) * finsetDef_400 𝓔 N p.1 α : ℤ) : ZMod (Q α.2)) : aux_sym_2880 (κ := κ) Q))
    exact h
  obtain ⟨h_step_18922, hXD, h_step_7789⟩ := (aux_sym_3104).1 hV
  obtain ⟨h_step_47121, h_step_32482, h_step_4760⟩ := (aux_sym_3104).1 hXD
  have h_step_32438 : Indep B'' D := h_step_7789.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [aux_sym_352, Prod.mk.injEq] at h; exact h.2)
  have h_step_1891 : Indep B'' X₀ := h_step_7789.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [aux_sym_352, Prod.mk.injEq] at h; exact h.1)
  have h_step_5263 : Indep X₀ (aux_sym_352 B'' D) := (Indep.aux_lem_58 h_step_7789 h_step_4760).2
  have h_step_29481 : AuxNs2909 (aux_sym_352 B'' D) := (aux_sym_3104).2 ⟨h_step_18922, h_step_32482, h_step_32438⟩
  let F : ∀ α : AuxStruct196 κ m, AuxStruct302 w (ZMod (Q α.2)) := fun α => (J α).toAuxStruct96.toAuxStruct302
  let aux_sym_4576 : aux_sym_1797 → aux_sym_2880 (κ := κ) Q := fun o => zmodDef_292 (Q := fun α : AuxStruct196 κ m => Q α.2) (q := fun _ => N₁) (B'' o) (D o)
  have h_step_44201 : AuxNs2909 aux_sym_4576 := by
    have h := AuxNs2909.aux_lem_5600 h_step_29481 (fun d : AuxStruct196 κ m → ZMod N₁ =>
      (fun α => (((d α).val : ℕ) : ZMod (Q α.2)) : aux_sym_2880 (κ := κ) Q))
    exact ((aux_sym_3104).1 h).1
  set f := (AuxStruct302.aux_decl_151 F).Y aux_sym_4576 with h_step_3303
  have hfN : AuxNs3846 f := aux_lem_17726 ((AuxStruct302.aux_decl_151 F).mean aux_sym_4576 h_step_44201)
  have h_step_50720 : aux_sym_34 (aux_sym_352 B'' D) f := aux_sym_34.mono ((AuxStruct302.aux_decl_151 F).fix aux_sym_4576 h_step_44201) (fun ω ω' h => by
    simp only [aux_sym_352, Prod.mk.injEq] at h
    simp only [aux_sym_4576, h.1, h.2])
  have h_step_50614 : Loc X₀ := h_step_47121.1
  have h_step_27821 : Loc B'' := h_step_18922.1
  have h_step_54836 : aux_sym_6129 f (aux_sym_9505 w.A.toAuxStruct53 X₀) = 0 :=
    aux_sym_10207.aux_sym_7357.AuxNs3855.aux_eq_zero_lem_2159 h_step_5263.symm hfN h_step_50720 (aux_sym_9660 (W := w.A.toAuxStruct53) h_step_50614)
  have h_step_43326 : aux_sym_34 (aux_sym_352 B'' D) (aux_sym_9505 w.A.toAuxStruct53 B'') := aux_sym_34.mono (aux_sym_9660 (W := w.A.toAuxStruct53) h_step_27821)
    (fun ω ω' h => by simp only [aux_sym_352, Prod.mk.injEq] at h; exact h.1)
  have h_step_25854 : aux_sym_6129 f (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 B'' X₀)) = aux_sym_6129 f (aux_sym_9505 w.A.toAuxStruct53 B'') := by
    rw [(aux_sym_9780 (W := w.A.toAuxStruct53) h_step_1891).1, aux_sym_7494, aux_sym_876,
      aux_sym_4366.aux_eq_lem_10659 h_step_5263 (aux_lem_13361 (W := w.A.toAuxStruct53) h_step_50614) (aux_sym_9660 (W := w.A.toAuxStruct53) h_step_50614)
        h_step_43326 h_step_50720, aux_sym_876]
  have h_step_19489 : ∀ α (B₀ : aux_sym_1797 → ZMod (Q α.2)) (Y₀ : aux_sym_1797 → ZMod N₁), AuxNs2909 (aux_sym_352 B₀ Y₀) →
      aux_sym_6129 ((F α).Y (aux_sym_76 B₀ (aux_sym_1850 Y₀))) (aux_sym_9505 w.A.toAuxStruct53 B₀) ≤ (sc.T ^ 100)⁻¹ := by
    intro α B₀ Y₀ hu
    obtain ⟨hR, h_step_32086, hp, h_step_26731, h_step_40477, aux_sym_4200, hmn, hst, h_step_22516, hon, hsupp, -, -⟩ := h_step_20047 α
    exact h_step_36154 w sc g hR h_step_32086 q₀ hp h_step_26731 (i₀ - kl) (kl + aux_sym_2565) h_step_40477 aux_sym_4200 (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) m hmn hst h_step_22516 hon
      hsupp N₁ h_step_9803 (Q α.2) (h_step_17581 α.2) (h_step_42729 α.2) (J α) B₀ Y₀ hu
  have h_step_43524 := aux_sym_10207.AuxNs1335.zmod_card_le_lem_7 w F (N := N₁) (B := B'') (E := X₀) (Ξ := D) hV
    (fun _ _ => (0 : ℤ)) h_step_19489
  have h_step_4081 : (fun ω α => B'' ω α + ((((0 : ℤ) + (((D ω α).val : ℤ) : ℤ)) : ℤ) : ZMod (Q α.2))) = aux_sym_4576 := by
    funext ω α
    simp [aux_sym_4576, zmodDef_292]
  rw [h_step_4081] at h_step_43524
  have h_step_44927 : aux_sym_6129 f (aux_sym_9505 w.A.toAuxStruct53 B'') ≤ aux_sym_7357.aux_decl_302 sc 1 := by
    refine h_step_43524.trans ?_
    have h1 : (Fintype.card (AuxStruct196 κ m) : ℝ) * (sc.T ^ 100)⁻¹ ≤ sc.T⁻¹ := by
      rw [mul_inv_le_iff₀ (by positivity)]
      rw [show sc.T ^ 100 = sc.T * sc.T ^ 99 by ring, ← mul_assoc, inv_mul_cancel₀ aux_sym_4786.ne', one_mul]
      exact h_step_26114.trans (le_self_pow₀ aux_sym_9572 (by norm_num))
    refine h1.trans ?_
    unfold aux_sym_7357.aux_decl_302
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  exact ⟨h_step_44927, h_step_54836, h_step_25854⟩

end aux_sym_10207.Filter.MeasureZmodNs96

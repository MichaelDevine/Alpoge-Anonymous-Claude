module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureZmodDistLe64
public import Proofs.Measure.MeasurePrimeFilterEq6
public import Proofs.Measure.MeasureZmodPrimeNeZero6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs4755

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem log_nnreal_le_lem_47 (hH : expNnrealDef_4) (c₁ : ℕ) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, aux_sym_2776 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α),
    ∀ (B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q) (X : aux_sym_1797 → aux_sym_8954 𝓔 N), AuxNs2909 (aux_sym_352 B X) →
      aux_sym_6129 ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun o => zmodFinsetDef_12 1 (B o) (X o)))
        (aux_sym_9505 w.A.toAuxStruct53 B) ≤ (sc.T ^ c₁)⁻¹ := by
  classical
  obtain ⟨cF, h_step_36154⟩ := aux_sym_10207.AuxNs204.zmod_prime_ne_zero_lem_5 hH (c₁ + 1)
  refine ⟨10, cF + c₁ + 100, ?_⟩
  intro C c hC hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS 𝓔 hinj aux_sym_2776 h_step_15686 h_step_33487 Q _ hQ h_step_6634 J B X hU
  have hε := hS.ε_pos
  have h_step_13491 : (10 : ℝ) ≤ C := by exact_mod_cast hC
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
    fun α => aux_sym_10207.AuxNs1335.of_prime_nnreal_lem_4 hE hS hC (by omega) h_step_13674 h_step_50341 h_step_50826 α
  have h_step_44532 : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 12 ≤ 5000)) hE.aux_sym_4140.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_step_44532
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_13241 : sc.T ^ 100 ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_49552 : 2 * sc.T ^ 10 ≤ sc.T ^ 100 := by
    have h1 : sc.T ^ 100 = sc.T ^ 90 * sc.T ^ 10 := by rw [← pow_add]
    have h2 : (2 : ℝ) ≤ sc.T ^ 90 := le_trans (by norm_num) (le_trans h_step_44532 (le_self_pow₀ aux_sym_9572 (by norm_num)))
    rw [h1]; nlinarith [pow_pos aux_sym_4786 10]
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 : (1 : ℝ) ≤ (C : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      linarith [hS.aux_sym_4997]
    have h2 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ r := one_le_pow₀ h1
    have h3 : sc.T ≤ sc.T ^ c := le_self_pow₀ aux_sym_9572 (by omega)
    have h4 := hS.aux_sym_3267
    have h5 : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) h_step_44532
    have aux_sym_10106 : sc.T ^ c ≤ ((C : ℝ) / ε) ^ r * sc.T ^ c := le_mul_of_one_le_left (by positivity) h2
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
      _ ≤ aux_sym_2776 * sc.T ^ c := by
        apply mul_le_mul h_step_28403 (h_step_49552.trans h_step_13241) (by positivity) (by linarith)
  have h_step_42729 : ∀ i, Real.log (Q i) ≤ sc.T / 2 := by
    intro i
    refine (h_step_6634 i).trans ?_
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  have h_step_19489 : ∀ α (B₀ : aux_sym_1797 → ZMod (Q α.2)) (X₀ : aux_sym_1797 → ZMod N), AuxNs2909 (aux_sym_352 B₀ X₀) →
      aux_sym_6129 ((J α).toAuxStruct96.toAuxStruct302.Y (aux_sym_76 B₀ (aux_sym_1850 X₀))) (aux_sym_9505 w.A.toAuxStruct53 B₀) ≤ (sc.T ^ (c₁ + 1))⁻¹ := by
    intro α B₀ X₀ hu
    obtain ⟨hR, h_step_32086, hp, h_step_26731, h_step_40477, aux_sym_4200, hmn, hst, h_step_22516, hon, hsupp, h_step_23624, -⟩ := h_step_20047 α
    exact h_step_36154 w sc g hR h_step_32086 q₀ hp h_step_26731 (i₀ - kl) (kl + aux_sym_2565) h_step_40477 aux_sym_4200 (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) m hmn hst h_step_22516 hon
      hsupp N h_step_23624 (Q α.2) (h_step_17581 α.2) (h_step_42729 α.2) (J α) B₀ X₀ hu
  have h_step_43524 := aux_sym_10207.AuxNs1335.zmod_card_le_lem_7 w (fun α => (J α).toAuxStruct96.toAuxStruct302) (N := N) (B := B)
    (E := fun ω => (X ω).1) (Ξ := fun ω => (X ω).2) hU (fun e α => (N : ℤ) * e.1 α) h_step_19489
  have hV : (fun ω α => B ω α + (((N : ℤ) * ((X ω).1 : AuxStruct196 κ m → ℤ) α + (((X ω).2 α).val : ℤ) : ℤ) :
      ZMod (Q α.2))) = fun o => zmodFinsetDef_12 1 (B o) (X o) := by
    funext ω α
    simp [zmodFinsetDef_12, finsetDef_400]
  rw [hV] at h_step_43524
  have hΘ := hS.aux_sym_1209
  have h_step_26114 : (Fintype.card (AuxStruct196 κ m) : ℝ) ≤ sc.T := by
    have hcard : (Fintype.card (AuxStruct196 κ m) : ℝ) = κ * (m + 1) := by
      simp [AuxStruct196, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h1 : (κ : ℝ) ≤ Θ := hS.fld_2473
    have h2 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.fld_1062) hS.r_le
    have h3 : Θ ^ 3 ≤ Θ ^ c := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 := hS.fld_748
    have h5 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul h1 (by linarith) (by positivity) (by linarith)
    have aux_sym_10106 : Θ * (Θ + 1) ≤ Θ ^ 3 := by nlinarith
    linarith
  have hlast : sc.T * (sc.T ^ (c₁ + 1))⁻¹ = (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ]
    field_simp
  calc _ ≤ (Fintype.card (AuxStruct196 κ m) : ℝ) * (sc.T ^ (c₁ + 1))⁻¹ := h_step_43524
    _ ≤ sc.T * (sc.T ^ (c₁ + 1))⁻¹ := mul_le_mul_of_nonneg_right h_step_26114 (by positivity)
    _ = (sc.T ^ c₁)⁻¹ := hlast

end aux_sym_10207.Filter.AuxNs4755

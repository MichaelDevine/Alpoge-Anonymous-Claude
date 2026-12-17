module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureZmodFilter19
public import Proofs.Measure.MeasurePrimeFilter12
public import Proofs.Measure.MeasurableMeasureFilterEq11
public import Proofs.Measure.MeasureFilterExpLe10
public import Proofs.Topology.FilterSqrtNnrealLe2
public import Proofs.Measure.MeasureZmodPrime65

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs4755

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem aux_lem_6477 (hH : expNnrealDef_4) (c₁ : ℕ) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ h_step_24671 : Fin (m + 1) → ℕ, (∀ i, Real.log (h_step_24671 i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∃ (Q₂ : Fin (m + 1) → ℕ) (_ : ∀ i, NeZero (Q₂ i)) (K : ∀ α : AuxStruct196 κ m, AuxStruct302 w (ZMod (Q₂ α.2))),
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, aux_sym_2776 * sc.T ^ c ≤ Q i) → (∀ i, Q i ≤ h_step_24671 i) →
    ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α),
    ∀ (B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q) (X : aux_sym_1797 → aux_sym_8954 𝓔 N) (D : aux_sym_1797 → aux_sym_2880 (κ := κ) Q₂),
      AuxNs2909 (fun o => (B o, X o, D o)) →
      dist ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun o => zmodFinsetDef_12 1 (B o) (X o)) ⊞₂
          aux_sym_9505 w.A.toAuxStruct53 D)
        ((AuxStruct302.aux_decl_151 K).Y (fun o => zmodFinsetDef_12 1 (fun α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) ⊞₂
          aux_sym_9505 w.A.toAuxStruct53 D) ≤ (sc.T ^ c₁)⁻¹ := by

  classical
  obtain ⟨aux_sym_9065, hL⟩ := MeasureFilterNs7.aux_lem_25103 hH (c₁ + 2)
  refine ⟨0, aux_sym_9065 + 4 * c₁ + 40, ?_⟩
  intro C c _ hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS 𝓔 _ aux_sym_2776 h_step_15686 _ h_step_24671 h_step_30683
  obtain ⟨hR, h_step_34892, -, -⟩ := hE
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans hR.2.2.2.1
  have aux_sym_10160 : aux_sym_9065 ≤ c := by omega
  have h_step_18731 : AuxNs1240 aux_sym_9065 sc g := AuxNs1240.mono aux_sym_10160 hR
  have h_step_38070 : (g.β * sc.T) ^ aux_sym_9065 ≤ sc.G :=
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ aux_sym_9572) aux_sym_10160).trans h_step_34892
  have h_step_18305 : sc.T ^ (1 / 1000 : ℝ) / 2 ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    linarith
  have h_step_36670 : ∀ i, NeZero (max (h_step_24671 i) 1) := fun i => ⟨(Nat.lt_of_lt_of_le Nat.one_pos (le_max_right _ _)).ne'⟩
  have h_step_27957 : ∀ i, Real.log ((max (h_step_24671 i) 1 : ℕ) : ℝ) ≤ sc.T / 2 := by
    intro i
    rcases le_total (h_step_24671 i) 1 with h | h
    · rw [max_eq_right h, Nat.cast_one, Real.log_one]; linarith
    · rw [max_eq_left h]; exact (h_step_30683 i).trans h_step_18305
  have hex := fun i => @hL w sc g h_step_18731 h_step_38070 (max (h_step_24671 i) 1) (h_step_36670 i) (h_step_27957 i)
  choose hG he Q₂ hQ₂ h4 h_step_34759 h_step_20624 using hex
  haveI : ∀ i, NeZero (Q₂ i) := hQ₂
  haveI : ∀ α : AuxStruct196 κ m, NeZero (Q₂ α.2) := fun α => hQ₂ α.2
  set sc' : AuxStruct286 := aux_sym_10207.AuxNs4430.MeasureExpNs9.aux_decl_670 sc (c₁ + 2) (hG 0) (he 0) with h_step_31198
  have hst : ∀ α : AuxStruct196 κ m, AuxNs5949 sc.n (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) := fun α =>
    aux_sym_9833.Cone.MeasureZmodNs46.of_nnreal_lem_328 (aux_sym_10207.AuxNs1335.aux_lem_11386 g i₀ kl aux_sym_2565 α) (hS.fld_1062.trans hS.r_le_n)
  have hon : ∀ α : AuxStruct196 κ m, g.AuxNs4445 (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) := fun α =>
    aux_sym_10207.AuxNs1335.aux_lem_13028 i₀ kl aux_sym_2565 hS.fld_750 α
  have hle : ∀ α : AuxStruct196 κ m, ∀ j μ, nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α j μ ≤ 1 := fun α j μ =>
    aux_sym_10207.Filter.AuxNs3637.aux_le_lem_8767 i₀ kl aux_sym_2565 α j μ
  have h_step_18401 : ∀ α : AuxStruct196 κ m, Nonempty (w.AuxNs3805 sc' (Q₂ α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α)) := fun α =>
    h_step_20624 α.2 (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) (hst α) (hon α) (hle α)
  have J₂ : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc' (Q₂ α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) := fun α => (h_step_18401 α).some
  refine ⟨Q₂, hQ₂, fun α => (J₂ α).toAuxStruct96.toAuxStruct302, ?_⟩
  intro Q _ hQ h_step_12739 J B X D hU
  have hJ' : ∀ α : AuxStruct196 κ m, ∃ J' : w.AuxNs3805 sc' (Q α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α), J'.Y = (J α).Y := fun α =>
    aux_sym_9833.AuxNs1686.AuxNs3805.aux_decl_337 w (J α) (sc' := sc') rfl rfl rfl rfl (by show sc.T ≤ 4 * sc.T; linarith)
      (by show sc.e ≤ ((4 * sc.T) ^ (c₁ + 2 + 1))⁻¹; linarith [sc.aux_sym_1729, he 0]) le_rfl le_rfl (J α).hat
  choose J' h_step_40512 using hJ'
  have h_step_13241 : (0 : ℝ) < sc.T ^ c := by positivity
  set t : ℝ := (sc.T ^ c)⁻¹ with ht
  have h_step_18664 : ∀ i, (0 : ℝ) < Q i := fun i => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q i))
  have h_step_19783 : ∀ i, aux_sym_2776 / Q i ≤ t := by
    intro i
    rw [div_le_iff₀ (h_step_18664 i), ht]
    calc aux_sym_2776 = aux_sym_2776 * sc.T ^ c * (sc.T ^ c)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ h_step_13241.ne', mul_one]
      _ ≤ Q i * (sc.T ^ c)⁻¹ := mul_le_mul_of_nonneg_right  (hQ i) (inv_nonneg.2 h_step_13241.le)
      _ = (sc.T ^ c)⁻¹ * Q i := mul_comm _ _
  have hc3 : 3 ≤ c := by omega
  have h_step_14085 : (4 : ℝ) ≤ sc.T ^ c := le_trans (by linarith) (le_self_pow₀ aux_sym_9572 (by omega))
  have aux_sym_4785 : t ≤ 1 / 4 := by rw [ht, one_div]; exact inv_anti₀ (by norm_num) h_step_14085
  have h_step_45210 : ∀ α : AuxStruct196 κ m, 4 * (Q α.2 : ℝ) ≤ sc'.τ * Q₂ α.2 := by
    intro α
    have h1 : (Q α.2 : ℝ) ≤ ((max (h_step_24671 α.2) 1 : ℕ) : ℝ) := by
      exact_mod_cast (h_step_12739 α.2).trans (le_max_left _ _)
    calc 4 * (Q α.2 : ℝ) ≤ 4 * ((max (h_step_24671 α.2) 1 : ℕ) : ℝ) := by linarith
      _ ≤ sc.τ * Q₂ α.2 := h4 α.2
  have hcard : ∀ α : AuxStruct196 κ m, (Q₂ α.2 : ℝ) ≤ Real.exp sc'.T := by
    intro α
    have hpos : (0 : ℝ) < Q₂ α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α.2))
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.2 (by show Real.log (Q₂ α.2) ≤ 4 * sc.T; linarith [h_step_34759 α.2])
  have hU' : AuxNs2909 (aux_sym_352 D (aux_sym_352 B X)) :=
    AuxNs2909.comp hU (f := fun p : aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N × aux_sym_2880 (κ := κ) Q₂ => (p.2.2, (p.1, p.2.1)))
      (aux_lem_18682
        { toFun := fun p => (p.2.2, (p.1, p.2.1)), invFun := fun q => (q.2.1, q.2.2, q.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  have h_step_50472 := aux_sym_10207.AuxNs1335.zmod_dist_le_of_exp_lem_3 J' (Q₂ := fun α : AuxStruct196 κ m => Q₂ α.2) J₂ h_step_45210 hcard h_step_15686 h_step_19783 aux_sym_4785 B X D hU'
  have aux_sym_9303 : (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun o => zmodFinsetDef_12 1 (B o) (X o)) =
      (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302).Y (fun o => zmodFinsetDef_12 1 (B o) (X o)) := by
    show AuxStruct302.auxDef_6884 _ _ = AuxStruct302.auxDef_6884 _ _
    unfold AuxStruct302.auxDef_6884
    congr 1
    funext α
    exact congrFun (h_step_40512 α).symm _
  have hR1 : (fun o => zmodFinsetDef_12 1 (fun α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) =
      (fun o α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2)) +
        ((finsetDef_400 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α.2))) := by
    funext o α
    simp [zmodFinsetDef_12]
  rw [aux_sym_9303, hR1]
  refine h_step_50472.trans ?_
  have hΘ : (100 : ℝ) ≤ Θ := hS.aux_sym_1209
  have h_step_7507 : Θ ^ 3 ≤ sc.T := (pow_le_pow_right₀ (by linarith) hc3).trans hS.fld_748
  have hM : (Fintype.card (AuxStruct196 κ m) : ℝ) ≤ sc.T := by
    have h_step_24792 : (Fintype.card (AuxStruct196 κ m) : ℝ) = (κ : ℝ) * (m + 1) := by
      simp [AuxStruct196, Fintype.card_prod, Fintype.card_fin]
    rw [h_step_24792]
    have hm : (m : ℝ) ≤ Θ := (Nat.cast_le.2 hS.fld_1062).trans hS.r_le
    have hk : (κ : ℝ) ≤ Θ := hS.fld_2473
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hk (by linarith) (by positivity) (by linarith)
    nlinarith
  have h_step_13612 : sc.τ ≤ t := by
    have he1 : sc.e ≤ 1 := sc.aux_sym_2272.trans (by rw [div_le_one aux_sym_4786]; exact aux_sym_9572)
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self sc.aux_sym_1729.le aux_sym_9572
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.aux_sym_1729.le aux_sym_4786.le) (h1.trans he1) (by norm_num)
    exact sc.fld_2523.trans (h2.trans (h1.trans hR.1.1))
  have hf := FilterSqrtNs3.aux_le_lem_1023 hT (b := c₁ + 2) (c := c) (by omega) (inv_nonneg.2 h_step_13241.le) le_rfl
    sc.aux_sym_3445.le h_step_13612
  have aux_sym_706 : 0 ≤ aux_sym_2300 (2 * t + 2 * sc.τ) (4 * sc.T) := Real.sqrt_nonneg _
  exact FilterSqrtNs3.aux_sym_6813 hT (Nat.cast_nonneg _) hM c₁ aux_sym_706 hf

end aux_sym_10207.Filter.AuxNs4755

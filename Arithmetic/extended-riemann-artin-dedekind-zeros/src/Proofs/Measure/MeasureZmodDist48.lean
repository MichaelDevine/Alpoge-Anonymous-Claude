module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureLogNnreal12
public import Proofs.Measure.MeasureExpLog9
public import Proofs.Measure.MeasureLogSqrt17
public import Proofs.Measure.MeasureZmodDist47
public import Proofs.Measure.MeasureZmodNnrealEq2
public import Proofs.Measure.MeasureSqrtNnreal
public import Proofs.Measure.MeasureDistNnreal3
public import Proofs.Measure.MeasureZmodLog24

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829

def logSqrtCardDef_2 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_38513 US zc : ℝ} {q₁ aux_sym_4692 q₂ : ℕ} [NeZero q₁] [NeZero aux_sym_4692] [NeZero q₂] {R₀ : ℕ},
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * aux_sym_4692 ≤ q₁ → (q₂ : ℝ) * sc.T ^ 10 ≤ aux_sym_4692 → zc ≤ Real.log q₁ →
    zc ≤ Real.log q₂ → Real.log q₁ ≤ z → aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ ζ : ∀ x : aux_sym_4585 Φ β r, ZmodDistLogStruct2 w sc q₁ ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η), (∀ x, aux_sym_7357.ZmodNnrealStruct (ζ x)) →
      ∀ ζ₂ : ∀ x : aux_sym_4585 Φ β r, ZmodDistLogStruct2 w sc q₂ ((auxDef_1082 (β := β) h η k₀ x).aux_sym_3831 h η), (∀ x, aux_sym_7357.ZmodNnrealStruct (ζ₂ x)) →
        Le zmodDef_292 (auxDef_9483 h aux_sym_4692 R₀ (AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302)) (AuxStruct302.aux_decl_151 fun x => (ζ₂ x).toAuxStruct302)
          ((C * aux_sym_7357.aux_decl_302 sc 8 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)))

set_option maxHeartbeats 800000 in
theorem aux_lem_18474 : logSqrtCardDef_2 := by
  obtain ⟨aux_sym_10311, CA, hCA, hA⟩ := MeasureLogNs4.aux_lem_17441
  obtain ⟨aux_sym_519, aux_sym_5273, hCB, hB⟩ := MeasureZmodNs110.aux_lem_18425
  obtain ⟨aux_sym_9789, aux_sym_1549, hCE, hE⟩ := MeasureSqrtNs.aux_lem_12713
  obtain ⟨aux_sym_10316, hD⟩ := MeasureExpNs4.aux_lem_27711 aux_sym_5273
  refine ⟨max aux_sym_10311 (max aux_sym_519 (max aux_sym_10316 aux_sym_9789)), CA + 2 * aux_sym_5273 + aux_sym_1549, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc q₁ aux_sym_4692 q₂ _ _ _ R₀ hN hR hq₁ hq₂ hz₁ hz₂ h_step_26775 hR₀ h_step_30779 ζ hζ ζ₂ hζ₂
  have hRA := AuxNs1240.mono (le_max_left _ _) hR
  have h_step_30675 := AuxNs1240.mono (le_max_of_le_right (le_max_left _ _)) hR
  have h_step_30612 := AuxNs1240.mono (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) hR
  have hRE := AuxNs1240.mono (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) hR
  have hbij : ∀ d : aux_sym_5838.Box (fun _ : aux_sym_4585 Φ β r => q₂),
      Function.Bijective fun b : aux_sym_5838.Box (fun _ : aux_sym_4585 Φ β r => aux_sym_4692) => zmodDef_292 b d := by
    intro d
    refine ⟨fun a b hab => funext fun α => ?_, fun c => ⟨fun α => c α - ((d α).val : ZMod aux_sym_4692), funext fun α => ?_⟩⟩
    · have := congrFun hab α
      simpa [zmodDef_292] using this
    · simp [zmodDef_292]
  by_cases aux_sym_7333 : Fintype.card (aux_sym_4585 Φ β r) = 0
  · haveI : IsEmpty (aux_sym_4585 Φ β r) := Fintype.card_eq_zero_iff.mp aux_sym_7333
    refine ⟨hbij, fun A X _ => ?_⟩
    have hA : (fun o => zmodDef_292 (A o) (X o)) = A := funext fun o => funext fun α => isEmptyElim α
    have hz : Real.sqrt (Fintype.card (aux_sym_4585 Φ β r) : ℝ) = 0 := by rw [aux_sym_7333]; simp
    simp only [hA, dist_self, hz, mul_zero, le_refl]
  have hM1 : 1 ≤ (Fintype.card (aux_sym_4585 Φ β r) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr aux_sym_7333
  obtain ⟨Q₂, Q, aux_sym_3342, h_step_11263, h_step_17208, h_step_10997, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, aux_sym_8362, aux_sym_4723, aux_sym_6905, aux_sym_9427, aux_sym_5558, aux_sym_8388, aux_sym_629, aux_sym_6260, h_step_37315, h_step_34366, h_step_19274, aux_sym_5952⟩ :=
    hD hN h_step_30612 hq₁ hq₂ hz₁ hz₂ h_step_26775
  haveI : NeZero Q₂ := ⟨h_step_11263.ne'⟩
  haveI : NeZero Q := ⟨h_step_17208.ne'⟩
  haveI : NeZero aux_sym_3342 := ⟨h_step_10997.ne'⟩
  obtain ⟨J⟩ := aux_sym_5952
  have h_step_32148 := hA hN hRA m1 aux_sym_1112 aux_sym_4723 aux_sym_9427 aux_sym_5558 aux_sym_6260 h_step_37315 h_step_34366 aux_sym_8362 hz₂ h_step_19274 hR₀ h_step_30779 J ζ₂ hζ₂
  have h_step_27821 := hB hN h_step_30675 hM1 m1 hq₁ aux_sym_9946 aux_sym_3185 aux_sym_4723 aux_sym_6905 aux_sym_9427 aux_sym_5558 hz₁ aux_sym_8388 aux_sym_629 h_step_26775 hR₀ h_step_30779 J ζ hζ
  have aux_sym_4786 : 0 < sc.T := by linarith [sc.aux_sym_5686]
  have hn : aux_sym_7087 (nnreal_aux 1 Prod.fst (aux_sym_254 (fun p : (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q) ×
        (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => aux_sym_4692) => zmodDef_292 p.1 p.2)
        (AuxNs1723.zmod_lem_5 (q := fun _ : aux_sym_4585 Φ β r => Q) (fun _ => aux_sym_4692))
        (auxDef_9483 h Q R₀ (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302))))
      (nnreal_aux 1 Prod.fst (aux_sym_254 Prod.snd aux_lem_22134 (auxDef_9483 h aux_sym_4692 R₀ (AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302))))
      (aux_sym_5273 * aux_sym_7357.aux_decl_302 sc 8 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))) := by
    intro X hX
    have h1 := h_step_27821 (fun o => (X o).1) (fun o => (X o).2) hX
    show dist ((auxDef_9483 h Q R₀ _).Y (fun o => zmodDef_292 (X o).1 (X o).2) ⊞₂
        (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun o => (X o).1))
      ((auxDef_9483 h aux_sym_4692 R₀ _).Y (fun o => (X o).2) ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun o => (X o).1)) ≤ _
    simpa only [one_smul] using h1
  have h_step_29463 : 0 ≤ Real.log (aux_sym_3342 : ℝ) := Real.log_nonneg (by exact_mod_cast h_step_10997)
  have h_step_26927 : Real.log (∏ _x : aux_sym_4585 Φ β r, (aux_sym_3342 : ℝ)) = Fintype.card (aux_sym_4585 Φ β r) * Real.log aux_sym_3342 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have hMod := of_log_prod_lem (q' := Q) hN.h_pos hN.fld_2639 R₀ (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302) le_rfl
  have aux_sym_7333 : (0 : ℝ) ≤ Fintype.card (aux_sym_4585 Φ β r) := Nat.cast_nonneg _
  have hS0 : 0 ≤ Real.log (∏ _x : aux_sym_4585 Φ β r, (aux_sym_3342 : ℝ)) := by rw [h_step_26927]; positivity
  have hS1 : Real.log (∏ _x : aux_sym_4585 Φ β r, (aux_sym_3342 : ℝ)) ≤ Fintype.card (aux_sym_4585 Φ β r) * sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_step_26927]
    have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) aux_sym_7333
  have h_step_16026 := hE hN hRE hM1 hS0 hS1
  have hTm : sc.T ^ (-10 : ℝ) = (sc.T ^ 10)⁻¹ := by
    rw [Real.rpow_neg aux_sym_4786.le]; norm_cast
  have ht : (q₂ : ℝ) ≤ sc.T ^ (-10 : ℝ) * aux_sym_4692 := by
    rw [hTm, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact hq₂
  have hτ := MeasureZmodNs126.finset_card_le_lem_76 (σ := aux_sym_4585 Φ β r) (Q := Q) (aux_sym_4692 := aux_sym_4692) (q₂ := q₂) ht
  have h_step_31128 : 0 ≤ (Fintype.card (aux_sym_4585 Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) := by positivity
  have hτ1 : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 := by
    have hc := hR.card_le
    have h2 : sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add aux_sym_4786]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sc.aux_sym_5686]) (by norm_num)
    calc (Fintype.card (aux_sym_4585 Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) ≤ sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ 1 := h2
  have hdesc := aux_lem_32676 (act := zmodDef_292) (act' := zmodDef_292) hbij
    (AuxNs1723.zmod_lem_5 (q := fun _ : aux_sym_4585 Φ β r => Q) (fun _ => aux_sym_4692)) 1 hn hMod h_step_31128 hτ1 (by convert hτ using 2 <;> simp) h_step_32148
  refine ⟨hdesc.1, fun A X h_step_34477 => (hdesc.2 A X h_step_34477).trans ?_⟩
  have hη : 0 ≤ η := hN.fld_2681.le
  have hx : 0 ≤ (2 * aux_sym_5273 + aux_sym_1549) * η * Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hη) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  linarith [h_step_16026, hx]

end aux_sym_10207.AuxNs200

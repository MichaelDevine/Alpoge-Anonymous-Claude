module

public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureLogSqrt19
public import Proofs.Measure.MeasureZmodLog18
public import Proofs.Measure.MeasureLogNnreal12
public import Proofs.Measure.MeasureSqrtNnreal
public import Proofs.General.NnrealLe4
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.MeasureLogNs4

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829

def logSqrtCardDef_15 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_38513 US zc : ℝ} {aux_sym_3342 Q Q₂ q₂ : ℕ} [NeZero aux_sym_3342] [NeZero Q] [NeZero Q₂] [NeZero q₂] {R₀ : ℕ},
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q ≤ aux_sym_3342 → h * sc.T ^ 2 * Q₂ ≤ Q → h_step_38513 ≤ Real.log aux_sym_3342 →
    Real.log aux_sym_3342 ≤ US → 2 * Real.log aux_sym_3342 ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → h_step_38513 ≤ Real.log Q₂ →
    Real.log Q₂ ≤ US → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ → zc ≤ Real.log q₂ → (q₂ : ℝ) * sc.T ^ 10 ≤ Q₂ →
    aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η),
      ∀ ζ₂ : ∀ x : aux_sym_4585 Φ β r, ZmodDistLogStruct2 w sc q₂ ((auxDef_1082 (β := β) h η k₀ x).aux_sym_3831 h η), (∀ x, aux_sym_7357.ZmodNnrealStruct (ζ₂ x)) →
        Le zmodDef_292 (auxDef_9483 h Q R₀ (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)) (AuxStruct302.aux_decl_151 fun x => (ζ₂ x).toAuxStruct302)
          ((C * aux_sym_7357.aux_decl_302 sc 8 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)))

set_option maxHeartbeats 800000 in
theorem aux_lem_17441 : logSqrtCardDef_15 := by
  obtain ⟨cH, aux_sym_8136, hH⟩ := aux_lem_1819
  obtain ⟨aux_sym_10075, aux_sym_9258, h_step_7433⟩ := aux_lem_18475
  obtain ⟨cS, aux_sym_2308, hCS, h_step_16026⟩ := MeasureSqrtNs.aux_lem_12713
  refine ⟨max cH (max aux_sym_10075 cS), 2 * |aux_sym_8136| + |aux_sym_9258| * aux_sym_2308 + |aux_sym_9258|, by positivity, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc aux_sym_3342 Q Q₂ q₂ _ _ _ _ R₀ hN hR h_step_31429 hQ hA1 hA2 aux_sym_5044 hB1 aux_sym_4104 aux_sym_8842 hY
    aux_sym_1386 aux_sym_5010 hR₀ h_step_30779 J ζ₂ hζ₂
  have h_step_2868 := AuxNs1240.mono (le_max_left _ _) hR
  have hRT := AuxNs1240.mono (le_max_of_le_right (le_max_left _ _)) hR
  have hRS := AuxNs1240.mono (le_max_of_le_right (le_max_right _ _)) hR
  obtain ⟨h1, -, h3⟩ := hH hN h_step_2868 h_step_31429 hQ hA1 hA2 aux_sym_5044 hB1 aux_sym_4104 aux_sym_8842 hY hR₀ h_step_30779 J
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have hMod := of_log_prod_lem (q' := Q) hN.h_pos hN.fld_2639 R₀ (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302) le_rfl
  have ha : 0 ≤ 2 / (aux_sym_9400 h * aux_sym_3513 β r) := by
    have hh := hN.h_pos
    unfold aux_sym_9400
    positivity
  have h_step_45494 := h_step_7433 (σ := aux_sym_4585 Φ β r) (g := auxDef_1082 (β := β) h η k₀) hRT.env hRT.aux_sym_8401
    (fun x => AuxNs5531.aux_lem_30944 hN.h_pos hN.fld_2681 hN.fld_2271 hN.fld_1526 hN.fld_2639 hN.fld_2185 x)
    aux_sym_1386 aux_sym_5010 aux_sym_4104 aux_sym_8842 hRT.fld_2164 ha (by norm_num) h1 h3 hMod ζ₂ hζ₂
  by_cases aux_sym_7333 : Fintype.card (aux_sym_4585 Φ β r) = 0
  · haveI : IsEmpty (aux_sym_4585 Φ β r) := Fintype.card_eq_zero_iff.mp aux_sym_7333
    refine ⟨h_step_45494.1, fun A X _ => ?_⟩
    have hA : (fun o => zmodDef_292 (A o) (X o)) = A := funext fun o => funext fun α => isEmptyElim α
    have hz : Real.sqrt (Fintype.card (aux_sym_4585 Φ β r) : ℝ) = 0 := by rw [aux_sym_7333]; simp
    simp only [hA, dist_self, hz, mul_zero, le_refl]
  have hM1 : 1 ≤ (Fintype.card (aux_sym_4585 Φ β r) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr aux_sym_7333
  have h_step_29463 : 0 ≤ Real.log (aux_sym_3342 : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne aux_sym_3342))
  have h_step_26927 : Real.log (∏ _x : aux_sym_4585 Φ β r, (aux_sym_3342 : ℝ)) = Fintype.card (aux_sym_4585 Φ β r) * Real.log aux_sym_3342 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have h_step_28705 : (0 : ℝ) ≤ Fintype.card (aux_sym_4585 Φ β r) := Nat.cast_nonneg _
  have hS0 : 0 ≤ Real.log (∏ _x : aux_sym_4585 Φ β r, (aux_sym_3342 : ℝ)) := by rw [h_step_26927]; positivity
  have hS1 : Real.log (∏ _x : aux_sym_4585 Φ β r, (aux_sym_3342 : ℝ)) ≤ Fintype.card (aux_sym_4585 Φ β r) * sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_step_26927]
    have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) h_step_28705
  have aux_sym_9614 := h_step_16026 hN hRS hM1 hS0 hS1
  have h_step_1806 : ∀ {k k' : ℕ}, k ≤ k' → aux_sym_7357.aux_decl_302 sc k ≤ aux_sym_7357.aux_decl_302 sc k' := fun hk => by
    unfold aux_sym_7357.aux_decl_302
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572
      (neg_le_neg (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk))
  have h_step_13333 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := by unfold aux_sym_7357.aux_decl_302; positivity
  have h_step_15339 : 0 ≤ aux_sym_7357.aux_decl_302 sc 6 := by unfold aux_sym_7357.aux_decl_302; positivity
  have h_step_26524 : aux_sym_7357.aux_decl_302 sc 6 ≤ aux_sym_7357.aux_decl_302 sc 8 := h_step_1806 (by norm_num)
  have h_step_47911 : aux_sym_7357.aux_decl_302 sc 5 ≤ aux_sym_7357.aux_decl_302 sc 8 := h_step_1806 (by norm_num)
  have hs : 0 ≤ Real.sqrt (Fintype.card (aux_sym_4585 Φ β r) : ℝ) := Real.sqrt_nonneg _
  have hp : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.fld_2681.le (Real.sqrt_nonneg _)
  have hκ : 0 ≤ aux_sym_9833.aux_sym_406 (Fintype.card (aux_sym_4585 Φ β r) * sc.T ^ (-10 : ℝ)) (Real.log (∏ _x : aux_sym_4585 Φ β r, (aux_sym_3342 : ℝ))) :=
    Real.sqrt_nonneg _
  have a1 : aux_sym_8136 * aux_sym_7357.aux_decl_302 sc 6 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤
      |aux_sym_8136| * aux_sym_7357.aux_decl_302 sc 8 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self aux_sym_8136) h_step_26524 h_step_15339 (abs_nonneg _)) hs
  have a2 : aux_sym_8136 * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤
      |aux_sym_8136| * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hp) hs
  have a3 : aux_sym_9258 * (2 / (aux_sym_9400 h * aux_sym_3513 β r) + 2 * aux_sym_9833.aux_sym_406 (Fintype.card (aux_sym_4585 Φ β r) * sc.T ^ (-10 : ℝ))
        (Real.log (∏ _x : aux_sym_4585 Φ β r, (aux_sym_3342 : ℝ)))) ≤
      |aux_sym_9258| * (aux_sym_2308 * aux_sym_7357.aux_decl_302 sc 8 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r) : ℝ)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left aux_sym_9614 (abs_nonneg _))
  have aux_sym_6438 : aux_sym_9258 * aux_sym_7357.aux_decl_302 sc 5 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤
      |aux_sym_9258| * aux_sym_7357.aux_decl_302 sc 8 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self aux_sym_9258) h_step_47911 h_step_13333 (abs_nonneg _)) hs
  have h_step_27643 : |aux_sym_8136| ≤ 2 * |aux_sym_8136| + |aux_sym_9258| * aux_sym_2308 + |aux_sym_9258| := by
    have := abs_nonneg aux_sym_9258
    have := mul_nonneg (abs_nonneg aux_sym_9258) hCS
    linarith [abs_nonneg aux_sym_8136]
  have aux_sym_6135 : |aux_sym_8136| * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤
      (2 * |aux_sym_8136| + |aux_sym_9258| * aux_sym_2308 + |aux_sym_9258|) * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_27643 hp) hs
  refine AuxNs207.aux_lem_29511 h_step_45494 ?_
  linarith [a1, a2, a3, aux_sym_6438, aux_sym_6135]

end aux_sym_10207.AuxNs200.MeasureLogNs4

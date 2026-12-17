module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureLogSqrtLe7
public import Proofs.Measure.MeasureDistLog10
public import Proofs.Measure.MeasureZmodDist53
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureZmodFilterMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs2300

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

def logSqrtCardDef_16 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_38513 US zc : ℝ} {aux_sym_3342 Q Q₂ : ℕ} [NeZero aux_sym_3342] [NeZero Q] [NeZero Q₂] {R₀ : ℕ},
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q ≤ aux_sym_3342 → h * sc.T ^ 2 * Q₂ ≤ Q → h_step_38513 ≤ Real.log aux_sym_3342 →
    Real.log aux_sym_3342 ≤ US → 2 * Real.log aux_sym_3342 ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → h_step_38513 ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ →
    aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η),
    ∀ J₂ : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc Q₂ ((auxDef_1082 (β := β) h η k₀ x).aux_sym_3831 h η),
      Le zmodDef_292 (auxDef_9483 h Q R₀ (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)) (AuxStruct302.aux_decl_151 fun x => (J₂ x).toAuxStruct96.toAuxStruct302)
        ((C * aux_sym_7357.aux_decl_302 sc 6 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)))

theorem aux_lem_16370 : logSqrtCardDef_16 := by
  obtain ⟨c₁, hK1⟩ := AuxNs1422.log_sqrt_le_lem_62
  obtain ⟨c₂, hK2⟩ := AuxNs1422.sqrt_nnreal_le_lem_3
  obtain ⟨h_step_17870, C₅, h_step_24722⟩ := AuxNs1422.aux_sym_1373
  refine ⟨max c₁ (max c₂ h_step_17870), |C₅| + 2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc aux_sym_3342 Q Q₂ _ _ _ R₀ hN hR h_step_31429 hQ h_step_1110 h_step_43926 h_step_31031 aux_sym_1439 h_step_43851 h_step_3156
    hY hR₁ hR₂ J J₂
  have hR1 := hR.mono (le_max_left c₁ (max c₂ h_step_17870))
  have h_step_2433 := hR.mono ((le_max_left c₂ h_step_17870).trans (le_max_right c₁ (max c₂ h_step_17870)))
  have h_step_45356 := hR.mono ((le_max_right c₂ h_step_17870).trans (le_max_right c₁ (max c₂ h_step_17870)))
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_24773 : 0 ≤ aux_sym_7357.aux_decl_302 sc 6 := Real.rpow_nonneg (by linarith) _
  have hΘ : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hR.fld_2346
  have h_step_8765 : 0 ≤ (r : ℝ) * Θ := mul_nonneg (Nat.cast_nonneg _) hΘ
  have hη : 0 ≤ η := hN.fld_2681.le
  by_cases aux_sym_7333 : Fintype.card (aux_sym_4585 Φ β r) = 0
  · haveI : IsEmpty (aux_sym_4585 Φ β r) := Fintype.card_eq_zero_iff.mp aux_sym_7333
    refine ⟨fun _ => ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩, fun A X _ => ?_⟩
    rw [show (fun o => zmodDef_292 (A o) (X o)) = A from funext fun o => Subsingleton.elim _ _, dist_self]
    simp [aux_sym_7333]
  have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) :=
    Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr aux_sym_7333))
  have h_step_23650 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ aux_sym_9572) hR.env.aux_sym_10381
  have h_step_36435 : (1 : ℝ) ≤ h * sc.T ^ 2 := one_le_mul_of_one_le_of_one_le h_step_23650 (one_le_pow₀ aux_sym_9572)
  have h_step_11471 : (Q₂ : ℝ) ≤ Q := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) h_step_36435) hQ
  have h_step_30366 : 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q := hY.trans (mul_le_mul_of_nonneg_left h_step_11471 sc.aux_sym_3445.le)
  have hS : AuxNs1422.AuxNs6424 β r sc h_step_38513 US aux_sym_3342 Q := ⟨h_step_31429, h_step_1110, h_step_43926, h_step_31031, h_step_30366⟩
  obtain ⟨aux_sym_2506, h_step_36052⟩ := hK1 hN hR1 h_step_1110 h_step_43926 J
  have hB := hK2 hN h_step_2433 hS hR₁ hR₂ J aux_sym_2506 h_step_36052
  have hL := fun α => h_step_24722 hN h_step_45356 hS hQ aux_sym_1439 h_step_43851 h_step_3156 hY aux_sym_2506 J₂ α
  have hc := AuxNs207.aux_lem_17874 (AuxNs207.aux_lem_28672 (AuxNs207.sqrt_sum_lem_2 hL)
    (AuxNs207.aux_lem_18682 (AuxNs1422.auxDef_13167 β r Φ Q₂))) (AuxNs1422.auxDef_13167 β r Φ Q)
  have hc' : Le zmodDef_292 (AuxNs207.aux_sym_254 (AuxNs1422.auxDef_13167 β r Φ Q) (AuxNs207.aux_lem_18682 (AuxNs1422.auxDef_13167 β r Φ Q))
      (AuxStruct302.aux_decl_151 fun α => AuxNs1422.aux_sym_7739 h η β r k₀ Q aux_sym_2506 α))
      (AuxNs207.aux_sym_254 (AuxNs1422.auxDef_13167 β r Φ Q₂) (AuxNs207.aux_lem_18682 (AuxNs1422.auxDef_13167 β r Φ Q₂))
        (AuxStruct302.aux_decl_151 fun α => AuxStruct302.aux_decl_151 fun b : Unit × Fin (aux_sym_637 β r + 1) => (J₂ (α, b.2)).toAuxStruct96.toAuxStruct302)) _ := hc
  have hn1 : aux_sym_7087 (AuxNs207.aux_sym_254 (AuxNs1422.auxDef_13167 β r Φ Q) (AuxNs207.aux_lem_18682 (AuxNs1422.auxDef_13167 β r Φ Q))
      (AuxStruct302.aux_decl_151 fun α => AuxNs1422.aux_sym_7739 h η β r k₀ Q aux_sym_2506 α))
      (auxDef_9483 h Q R₀ (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)) (aux_sym_7357.aux_decl_302 sc 6) := fun X hX => by
    rw [dist_comm]; exact hB X hX
  have hn2 : aux_sym_7087 (AuxNs207.aux_sym_254 (AuxNs1422.auxDef_13167 β r Φ Q₂) (AuxNs207.aux_lem_18682 (AuxNs1422.auxDef_13167 β r Φ Q₂))
      (AuxStruct302.aux_decl_151 fun α => AuxStruct302.aux_decl_151 fun b : Unit × Fin (aux_sym_637 β r + 1) => (J₂ (α, b.2)).toAuxStruct96.toAuxStruct302))
      (AuxStruct302.aux_decl_151 fun x => (J₂ x).toAuxStruct96.toAuxStruct302) 0 := fun X hX => by
    rw [dist_comm]
    exact aux_sym_142.AuxNs1618.of_zmod_lem_51 (q := fun _ : aux_sym_4585 Φ β r => Q₂) (fun x => (J₂ x).toAuxStruct96.toAuxStruct302) X hX
  have hfin := AuxNs207.aux_lem_32163 (AuxNs207.aux_lem_9056 hc' hn1) hn2
  refine AuxNs207.aux_lem_29511 hfin ?_
  set h_step_51710 : ℝ := C₅ * aux_sym_7357.aux_decl_302 sc 6 + C₅ * η * Real.sqrt (r * Θ * (aux_sym_637 β r + 1)) with h_step_19025
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hN'
  have hMN : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) = (N : ℝ) * ((aux_sym_637 β r : ℝ) + 1) := by
    simp only [hN', Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hsum : Real.sqrt (∑ _α : Φ × Fin (r + 1), h_step_51710 ^ 2) = Real.sqrt N * |h_step_51710| := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq_eq_abs]
  rw [hsum]
  have hu1 : (1 : ℝ) ≤ Real.sqrt ((aux_sym_637 β r : ℝ) + 1) :=
    Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) (aux_sym_637 β r)]))
  have hsq : Real.sqrt (r * Θ * (aux_sym_637 β r + 1)) = Real.sqrt (r * Θ) * Real.sqrt ((aux_sym_637 β r : ℝ) + 1) :=
    Real.sqrt_mul h_step_8765 _
  have h_step_35520 : Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) = Real.sqrt N * Real.sqrt ((aux_sym_637 β r : ℝ) + 1) := by
    rw [hMN, Real.sqrt_mul (Nat.cast_nonneg _)]
  have aux_sym_1930 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hNM : Real.sqrt N ≤ Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by
    rw [h_step_35520]; exact le_mul_of_one_le_right aux_sym_1930 hu1
  have ha0 : 0 ≤ Real.sqrt ((r : ℝ) * Θ) := Real.sqrt_nonneg _
  have habs : |h_step_51710| ≤ |C₅| * aux_sym_7357.aux_decl_302 sc 6 + |C₅| * (η * (Real.sqrt (r * Θ) * Real.sqrt ((aux_sym_637 β r : ℝ) + 1))) := by
    have hpos : 0 ≤ aux_sym_7357.aux_decl_302 sc 6 + η * (Real.sqrt (r * Θ) * Real.sqrt ((aux_sym_637 β r : ℝ) + 1)) := by positivity
    have : h_step_51710 = C₅ * (aux_sym_7357.aux_decl_302 sc 6 + η * (Real.sqrt (r * Θ) * Real.sqrt ((aux_sym_637 β r : ℝ) + 1))) := by
      rw [h_step_19025, hsq]; ring
    rw [this, abs_mul, abs_of_nonneg hpos, mul_add]
  have f1 := mul_le_mul_of_nonneg_left habs aux_sym_1930
  have f2 : Real.sqrt N * (|C₅| * aux_sym_7357.aux_decl_302 sc 6) ≤ Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) * (|C₅| * aux_sym_7357.aux_decl_302 sc 6) :=
    mul_le_mul_of_nonneg_right hNM (mul_nonneg (abs_nonneg _) h_step_24773)
  have aux_sym_2616 : Real.sqrt N * (|C₅| * (η * (Real.sqrt (r * Θ) * Real.sqrt ((aux_sym_637 β r : ℝ) + 1)))) =
      |C₅| * η * Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by
    rw [h_step_35520]; ring
  have aux_sym_9157 : aux_sym_7357.aux_decl_302 sc 6 ≤ aux_sym_7357.aux_decl_302 sc 6 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := le_mul_of_one_le_right h_step_24773 hM1
  have aux_sym_3991 : 0 ≤ η * Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by positivity
  have aux_sym_2362 : 0 ≤ aux_sym_7357.aux_decl_302 sc 6 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by positivity
  nlinarith [f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991, aux_sym_2362, abs_nonneg C₅]

end aux_sym_10207.AuxNs200.AuxNs2300

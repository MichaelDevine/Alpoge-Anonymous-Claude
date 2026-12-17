module

public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureZmodFilter46
public import Proofs.Measure.MeasureDistLogEq5
public import Proofs.Topology.EventuallyFilterDistDefs3
public import Proofs.Topology.SubgroupFilterDistLe
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Metric.DistSqrtNnrealLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1530

theorem log_le_lem_322 {t S : ℝ} (ht : 10 ^ 9 ≤ t) (hS : t ^ 8 ≤ S) :
    t ^ 7 * Real.log S ≤ 2 * S := by
  have aux_sym_9449 : 0 < t := by linarith
  have h_step_43133 : 0 < t ^ 8 := by positivity
  have hS0 : 0 < S := lt_of_lt_of_le h_step_43133 hS
  have hsq : 16 ≤ Real.sqrt t := by
    rw [Real.le_sqrt (by norm_num) aux_sym_9449.le]; linarith
  have h_step_52458 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h_step_15171 : Real.log t = 2 * Real.log (Real.sqrt t) := by
    rw [Real.log_sqrt aux_sym_9449.le]; ring
  have hst : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt aux_sym_9449.le
  have h_step_21241 : 8 * Real.log t ≤ t := by nlinarith
  have hsplit : Real.log S = Real.log (S / t ^ 8) + 8 * Real.log t := by
    rw [Real.log_div hS0.ne' h_step_43133.ne', Real.log_pow]; push_cast; ring
  have hq : Real.log (S / t ^ 8) ≤ S / t ^ 8 := by
    have := Real.log_le_sub_one_of_pos (div_pos hS0 h_step_43133); linarith
  have h1 : t ^ 7 * (S / t ^ 8) ≤ S := by
    have e : t ^ 7 * (S / t ^ 8) = S / t := by field_simp
    rw [e]; exact div_le_self hS0.le (by linarith)
  have h2 : t ^ 7 * (8 * Real.log t) ≤ t ^ 8 := by
    have e : t ^ 8 = t ^ 7 * t := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left h_step_21241 (by positivity)
  have h3 := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ t ^ 7)
  rw [hsplit, mul_add]
  linarith

theorem aux_le_lem_5712 {a ρ rr R D' o aux_sym_1409 S₁ δ L P s σ W t : ℝ} (ha : 0 ≤ a) (hρ : ρ = a + 2 * rr)
    (h_step_12771 : 1 ≤ rr) (hR : 0 ≤ R) (hD' : 0 ≤ D') (ho : 0 ≤ o) (hSR : 0 ≤ aux_sym_1409)
    (aux_sym_6035 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hL : 1 ≤ L) (hP0 : 0 ≤ P) (hK : S₁ * P ≤ 2 * aux_sym_1409) (hs : 1 ≤ s)
    (h_step_41279 : 0 ≤ σ) (hσ : σ ≤ s * (a + 1)) (ht : 0 ≤ t)
    (h_step_7688 : 10 ^ 12 * ρ * (R + 1 + s * L) * (a + 1) ≤ S₁) (h_step_3639 : ρ * (a + 1) ^ 2 * D' ≤ aux_sym_1409 / 10 ^ 10)
    (hW : W ≤ a + 1) :
    (a + 1) * (R + 1) ≤ S₁ ∧ (a + 1) * D' + (a + 1) * P ≤ aux_sym_1409 ∧ ρ ≤ S₁ ∧
    W * D' + (a + 1) * P ≤ aux_sym_1409 / 10 ^ 9 ∧
    ρ * ((a + 1) * (R + δ)) + δ ≤ 2 * (ρ * (R + 1 + s * L) * (a + 1)) ∧
    ρ * (W * D' + (a + 1) * P) + P ≤ aux_sym_1409 / 10 ^ 10 + 4 * aux_sym_1409 / 10 ^ 12 ∧ σ ≤ S₁ ∧
    2 * (ρ * (R + 1 + s * L) * (a + 1)) + 20 * (ρ + 1) * σ * (3 * L) + a + 2 ≤
      123 * (ρ * (R + 1 + s * L) * (a + 1)) ∧
    123 * (ρ * (R + 1 + s * L) * (a + 1)) ≤ S₁ ∧
    aux_sym_1409 / 10 ^ 10 + 4 * aux_sym_1409 / 10 ^ 12 + (a + 2) * P ≤ aux_sym_1409 / 10 ^ 9 ∧ ρ⁻¹ ≤ S₁ ∧
    ρ⁻¹ * (123 * (ρ * (R + 1 + s * L) * (a + 1))) + δ ≤ 10 ^ 12 * (R + 1 + s * L) * (a + 1) ∧
    ρ⁻¹ * (aux_sym_1409 / 10 ^ 10 + 4 * aux_sym_1409 / 10 ^ 12 + (a + 2) * P) + P ≤ aux_sym_1409 / 10 ^ 8 ∧
    ρ⁻¹ * (ρ * (t * o + δ) + δ + (2 * ρ + a + 3) * δ) + δ ≤ 10 ^ 12 * (t * o + δ) := by
  have hsL : 1 ≤ s * L := by nlinarith
  have hB1 : 1 ≤ R + 1 + s * L := by linarith
  have aux_sym_4153 : 1 ≤ a + 1 := by linarith
  have h_step_18911 : 2 ≤ ρ := by linarith
  have h_step_30364 : a + 2 ≤ ρ := by linarith
  have h_step_22640 : 0 < ρ := by linarith
  have h_step_21886 : 0 ≤ ρ * a := mul_nonneg h_step_22640.le ha
  have hV1 : 2 ≤ ρ * (a + 1) := by linarith
  have pB : 0 ≤ ρ * (a + 1) * (R + 1 + s * L - 1) := mul_nonneg (by linarith) (by linarith)
  have hVU : ρ * (a + 1) ≤ ρ * (R + 1 + s * L) * (a + 1) := by linarith
  have h_step_20369 : ρ * (a + 1) ≤ S₁ / 10 ^ 12 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have h_step_38647 : ρ * (a + 1) * P ≤ 2 * aux_sym_1409 / 10 ^ 12 := by
    have h1 := mul_le_mul_of_nonneg_right h_step_20369 hP0
    have h2 : S₁ / 10 ^ 12 * P = S₁ * P / 10 ^ 12 := by ring
    have h3 : S₁ * P / 10 ^ 12 ≤ 2 * aux_sym_1409 / 10 ^ 12 := div_le_div_of_nonneg_right hK (by norm_num)
    linarith
  have h_step_24478 : 0 ≤ a * P := mul_nonneg ha hP0
  have h_step_42067 : (a + 1) * P ≤ ρ * (a + 1) * P := by
    have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ ρ - 1) (by linarith : (0:ℝ) ≤ a + 1)) hP0
    linarith
  have h_step_11217 : (a + 1) * D' ≤ ρ * (a + 1) ^ 2 * D' := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ ρ * (a + 1) - 1) (mul_nonneg (by linarith : (0:ℝ) ≤ a + 1) hD')
    linarith
  have h_step_15989 : W * D' ≤ (a + 1) * D' := mul_le_mul_of_nonneg_right hW hD'
  have hc1 : (a + 1) * (R + 1) ≤ ρ * (R + 1 + s * L) * (a + 1) := by
    have p1 := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ a + 1) (by linarith : (0:ℝ) ≤ ρ - 1))
      (by linarith : (0:ℝ) ≤ R + 1 + s * L)
    have p2 := mul_nonneg (by linarith : (0:ℝ) ≤ a + 1) (by linarith : (0:ℝ) ≤ s * L)
    linarith
  have h_step_34880 : σ ≤ s * L * (a + 1) := by
    have := mul_le_mul_of_nonneg_left hL (by nlinarith : (0:ℝ) ≤ s * (a + 1)); linarith
  have h_step_29290 : σ * L ≤ (R + 1 + s * L) * (a + 1) := by
    have h1 := mul_le_mul_of_nonneg_right hσ (by linarith : (0:ℝ) ≤ L)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : s * L ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1)
    linarith
  have h_step_37978 : 1 ≤ (R + 1 + s * L) * (a + 1) := one_le_mul_of_one_le_of_one_le hB1 aux_sym_4153
  have h_step_31218 : σ ≤ ρ * (R + 1 + s * L) * (a + 1) := by
    have := mul_le_mul_of_nonneg_right (by linarith : s * L ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1)
    have p := mul_nonneg (by linarith : (0:ℝ) ≤ ρ - 1)
      (mul_nonneg (by linarith : (0:ℝ) ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1))
    linarith
  have hE : 20 * (ρ + 1) * σ * (3 * L) ≤ 120 * (ρ * (R + 1 + s * L) * (a + 1)) := by
    have h1 := mul_le_mul_of_nonneg_left h_step_29290 (by linarith : (0:ℝ) ≤ 60 * (ρ + 1))
    have h2 := mul_le_mul_of_nonneg_right (by linarith : ρ + 1 ≤ 2 * ρ)
      (mul_nonneg (by linarith : (0:ℝ) ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1))
    linarith
  have h_step_20786 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h_step_17844 : 0 ≤ ρ⁻¹ := inv_nonneg.2 h_step_22640.le
  have h_step_27195 : (a + 2) * P ≤ ρ * (a + 1) * P := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ ρ * (a + 1) - (a + 2)) hP0; linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_, by linarith, by linarith,
    by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (by linarith : R + δ ≤ R + 1) (by linarith : (0:ℝ) ≤ ρ * (a + 1))
    have h2 := mul_nonneg (by linarith : (0:ℝ) ≤ ρ * (a + 1)) (by linarith : (0:ℝ) ≤ s * L)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left 
      (by linarith : W * D' + (a + 1) * P ≤ (a + 1) * D' + (a + 1) * P) h_step_22640.le
    have h2 := mul_nonneg (mul_nonneg h_step_22640.le (by linarith : (0:ℝ) ≤ a + 1)) (mul_nonneg ha hD')
    linarith
  · have e : ρ⁻¹ * (123 * (ρ * (R + 1 + s * L) * (a + 1))) = 123 * ((R + 1 + s * L) * (a + 1)) := by
      field_simp
    rw [e]; linarith
  · have h1 : ρ⁻¹ * (aux_sym_1409 / 10 ^ 10 + 4 * aux_sym_1409 / 10 ^ 12 + (a + 2) * P) ≤
        aux_sym_1409 / 10 ^ 10 + 4 * aux_sym_1409 / 10 ^ 12 + (a + 2) * P :=
      mul_le_of_le_one_left (by positivity) h_step_20786
    linarith
  · have h1 : ρ⁻¹ * (ρ * (t * o + δ) + δ + (2 * ρ + a + 3) * δ) ≤ t * o + 8 * δ := by
      rw [inv_mul_le_iff₀ h_step_22640]
      have := mul_le_mul_of_nonneg_right (by linarith : a + 4 ≤ 5 * ρ) aux_sym_6035
      linarith
    have := mul_nonneg ht ho
    linarith

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

theorem log_sqrt_lem_2 {w : aux_sym_9833.AuxNs1686} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ]
    {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {q q' : ℕ} [NeZero q] [NeZero q']
    (y : AuxStruct302 w (aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => q)) {R D o aux_sym_1409 S₁ h_step_27043 z : ℝ}
    (hN : aux_sym_25 h η β r k₀) (hr : AuxNs207.AuxStruct74 aux_sym_1409 S₁ h_step_27043) (hy : AuxNs243 y R D o) (hq : Real.log q ≤ z)
    (hz : 1 ≤ z)
    (hS : 10 ^ 12 * aux_sym_3513 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) *
      (aux_sym_637 β r + 1) ≤ S₁)
    (hD : aux_sym_3513 β r * (aux_sym_637 β r + 1) ^ 2 * D ≤ aux_sym_1409 / 10 ^ 10) (i : Fin 3) :
    AuxNs243 (aux_sym_9018 (β := β) (some (auxDef_8627 i)) q' (aux_decl_291 (β := β) y))
      (10 ^ 12 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (aux_sym_637 β r + 1))
      (aux_sym_1409 / 10 ^ 8) (10 ^ 12 * (Real.sqrt (aux_sym_637 β r + 1) * o + h_step_27043)) := by
  obtain ⟨X₀, -, -, h_step_36059, -⟩ := aux_lem_31689 (aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => q) ∅
  obtain ⟨y₀, hy₀, hd₀⟩ := hy X₀ h_step_36059
  have h_step_12408 : 0 ≤ R := AuxNs57.IsRat.aux_le_lem_620 hy₀
  have h_step_6475 : 0 ≤ o := dist_nonneg.trans hd₀
  have h_step_43297 : (aux_sym_3513 β r : ℝ) = aux_sym_637 β r + 2 * r := by unfold aux_sym_3513; push_cast; ring
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.fld_2639
  have ha0 : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
  have hS₁ := hr.fld_2679
  have h_step_45509 : 0 < S₁ := by linarith
  have hSR : (100 : ℝ) ≤ aux_sym_1409 := hr.fld_1307
  have hL : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le h_step_45509]; have := Real.exp_one_lt_d9; linarith
  have h_step_22724 : 0 ≤ Real.log aux_sym_1409 := Real.log_nonneg (by linarith)
  have hP0 : 0 ≤ S₁ ^ 6 * Real.log aux_sym_1409 := by positivity
  have hK : S₁ * (S₁ ^ 6 * Real.log aux_sym_1409) ≤ 2 * aux_sym_1409 := by
    have := log_le_lem_322 hS₁ hr.fld_780
    linarith [show S₁ * (S₁ ^ 6 * Real.log aux_sym_1409) = S₁ ^ 7 * Real.log aux_sym_1409 by ring]
  have hδ1 := hr.fld_2776
  have aux_sym_6035 : 0 < h_step_27043 := lt_of_lt_of_le (by positivity) hr.fld_1423
  have hM1 : (1 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := by exact_mod_cast Fintype.card_pos
  have h_step_12873 : 1 ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z := by nlinarith
  have hs : 1 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) := Real.one_le_sqrt.2 h_step_12873
  have hcard : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) * z =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z * ((aux_sym_637 β r : ℝ) + 1) := by
    simp only [aux_sym_4585, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hσ1 : 1 ≤ Real.sqrt ((Fintype.card (aux_sym_4585 Φ β r) : ℝ) * z) := by
    rw [Real.one_le_sqrt, hcard]; nlinarith
  have hσ : Real.sqrt ((Fintype.card (aux_sym_4585 Φ β r) : ℝ) * z) ≤
      Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * ((aux_sym_637 β r : ℝ) + 1) := by
    have e : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * ((aux_sym_637 β r : ℝ) + 1) =
        Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z * ((aux_sym_637 β r : ℝ) + 1) ^ 2) := by
      rw [Real.sqrt_mul' _ (sq_nonneg ((aux_sym_637 β r : ℝ) + 1)), Real.sqrt_sq (by linarith)]
    rw [e, hcard]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith))
  have hW : ∑ l, (nnrealDef_89 β r l : ℝ) ≤ (aux_sym_637 β r : ℝ) + 1 := by
    have h1 : ∀ l ∈ (Finset.univ : Finset (Fin (aux_sym_637 β r + 1))), (nnrealDef_89 β r l : ℝ) ≤ 1 := by
      intro l _
      unfold nnrealDef_89
      rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
      refine div_le_one_of_le₀ (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
      unfold aux_sym_3513; omega
    have := Finset.sum_le_card_nsmul _ _ _ h1
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have hy' : AuxNs243 y R (max D 0) o := aux_lem_32701 hy le_rfl (le_max_left _ _) le_rfl
  have h_step_485 : 0 ≤ max D 0 := le_max_right _ _
  have h_step_3639 : (aux_sym_3513 β r : ℝ) * ((aux_sym_637 β r : ℝ) + 1) ^ 2 * max D 0 ≤ aux_sym_1409 / 10 ^ 10 := by
    rcases le_total D 0 with hD0 | hD0
    · rw [max_eq_right hD0]; simp; positivity
    · rw [max_eq_left hD0]; exact hD
  obtain ⟨c1, c2, aux_sym_10146, aux_sym_4544, aux_sym_6327, aux_sym_6317, aux_sym_4986, aux_sym_9575, aux_sym_6475, aux_sym_7589, h_step_50904, f1, f2, aux_sym_2616⟩ :=
    aux_le_lem_5712 (W := ∑ l, (nnrealDef_89 β r l : ℝ)) (t := Real.sqrt ((aux_sym_637 β r : ℝ) + 1)) ha0 h_step_43297 hr1 h_step_12408 h_step_485
      h_step_6475 (by linarith) aux_sym_6035.le hδ1 hL hP0 hK hs (Real.sqrt_nonneg _) hσ (Real.sqrt_nonneg _) hS h_step_3639 hW
  have h_step_15305 := mul_le_mul_of_nonneg_left (by linarith : R + h_step_27043 ≤ R + 1)
    (by linarith : (0 : ℝ) ≤ (aux_sym_637 β r : ℝ) + 1)
  have h1 := MeasureDistNs20.log_sqrt_lem_4 (β := β) hr (by linarith [c1]) (by linarith [c2]) hy'
  have h2 := aux_lem_31831 hr (aux_sym_3513 β r : ℝ≥0) (by rw [NNReal.coe_natCast]; exact aux_sym_10146) (by linarith [c1])
    (by linarith [aux_sym_4544]) h1
  rw [NNReal.coe_natCast] at h2
  have h_step_53852 := aux_lem_32701 (R' := 2 * ((aux_sym_3513 β r : ℝ) * (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * Real.log S₁) * ((aux_sym_637 β r : ℝ) + 1)))
    (D' := aux_sym_1409 / 10 ^ 10 + 4 * aux_sym_1409 / 10 ^ 12) h2 (by linarith [aux_sym_6327])
    (by linarith [aux_sym_6317]) le_rfl
  have e2 : (((2 * r : ℝ≥0)) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
  have hH : Real.log (∏ _α : aux_sym_4585 Φ β r, (q : ℝ)) ≤ (Real.sqrt ((Fintype.card (aux_sym_4585 Φ β r) : ℝ) * z)) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
  have h_step_41279 : 0 < Real.sqrt ((Fintype.card (aux_sym_4585 Φ β r) : ℝ) * z) := by linarith
  have hlg : 1 + Real.log (Real.sqrt ((Fintype.card (aux_sym_4585 Φ β r) : ℝ) * z) / h_step_27043) ≤ 3 * Real.log S₁ := by
    rw [Real.log_div h_step_41279.ne' aux_sym_6035.ne']
    have h1 : Real.log (Real.sqrt ((Fintype.card (aux_sym_4585 Φ β r) : ℝ) * z)) ≤ Real.log S₁ := Real.log_le_log h_step_41279 aux_sym_4986
    have h2 : Real.log (1 / S₁) ≤ Real.log h_step_27043 := Real.log_le_log (by positivity) hr.fld_1423
    rw [one_div, Real.log_inv] at h2
    linarith
  have hm := mul_le_mul_of_nonneg_left hlg
    (by positivity : (0 : ℝ) ≤ 20 * ((aux_sym_3513 β r : ℝ) + 1) * Real.sqrt ((Fintype.card (aux_sym_4585 Φ β r) : ℝ) * z))
  have h3 := aux_sym_86.log_lem_4 (q := fun _ : aux_sym_4585 Φ β r => q) (q' := fun _ : aux_sym_4585 Φ β r => q') hr
    (some (auxDef_8627 i)) (2 * r : ℝ≥0) (by rw [e2, ← h_step_43297]; exact aux_sym_10146) hσ1 aux_sym_4986 hH
    (by rw [e2, ← h_step_43297]; linarith [aux_sym_9575, aux_sym_6475]) (by linarith [aux_sym_7589]) h_step_53852
  rw [e2, ← h_step_43297] at h3
  have h_step_16821 := aux_lem_32701 (R' := 123 * ((aux_sym_3513 β r : ℝ) * (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * Real.log S₁) *
      ((aux_sym_637 β r : ℝ) + 1)))
    (D' := aux_sym_1409 / 10 ^ 10 + 4 * aux_sym_1409 / 10 ^ 12 + ((aux_sym_637 β r : ℝ) + 2) * (S₁ ^ 6 * Real.log aux_sym_1409)) h3
    (by linarith [aux_sym_9575]) (by linarith) le_rfl
  have h4 := aux_lem_31831 hr ((aux_sym_3513 β r : ℝ≥0)⁻¹) (by rw [NNReal.coe_inv, NNReal.coe_natCast]; exact h_step_50904)
    (by linarith [aux_sym_6475]) (by linarith [aux_sym_7589]) h_step_16821
  rw [NNReal.coe_inv, NNReal.coe_natCast] at h4
  exact aux_lem_32701 h4 (by linarith [f1]) (by linarith [f2]) (by linarith [aux_sym_2616])

theorem aux_eq_zero_lem_896 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] [Subsingleton Γ] (F : AuxStruct302 w Γ)
    (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) : F.Y X = 0 := by
  have hm := F.mean X hX
  have hf : aux_sym_34 (fun _ : aux_sym_1797 => ()) (F.Y X) := fun g _ => F.fix X hX g (Subsingleton.elim _ _)
  have h1 : aux_decl_921 (fun _ : aux_sym_1797 => ()) (F.Y X) = F.Y X :=
    AuxNs6234.aux_eq_lem_5884 (aux_lem_5172 _).1 (aux_lem_5172 _).2 hf (fun v _ => le_rfl) (aux_sym_2604 _).ge
  rw [aux_eq_lem_8332] at h1
  rw [← h1]
  exact (aux_iff_lem_2107 _).1 (aux_lem_25551 w.A.prod hm)

theorem log_sqrt_lem_8 {w : aux_sym_9833.AuxNs1686} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [IsEmpty Φ]
    {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {q q' : ℕ} [NeZero q] [NeZero q']
    (y : AuxStruct302 w (aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => q)) {R D o aux_sym_1409 S₁ h_step_27043 z : ℝ}
    (hN : aux_sym_25 h η β r k₀) (hr : AuxNs207.AuxStruct74 aux_sym_1409 S₁ h_step_27043) (hy : AuxNs243 y R D o)
    (hD : aux_sym_3513 β r * (aux_sym_637 β r + 1) ^ 2 * D ≤ aux_sym_1409 / 10 ^ 10) (i : Fin 3) :
    AuxNs243 (aux_sym_9018 (β := β) (some (auxDef_8627 i)) q' (aux_decl_291 (β := β) y))
      (10 ^ 12 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (aux_sym_637 β r + 1))
      (aux_sym_1409 / 10 ^ 8) (10 ^ 12 * (Real.sqrt (aux_sym_637 β r + 1) * o + h_step_27043)) := by
  obtain ⟨X₀, -, -, h_step_36059, -⟩ := aux_lem_31689 (aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => q) ∅
  obtain ⟨y₀, hy₀, hd₀⟩ := hy X₀ h_step_36059
  have h_step_12408 : 0 ≤ R := AuxNs57.IsRat.aux_le_lem_620 hy₀
  have h_step_6475 : 0 ≤ o := dist_nonneg.trans hd₀
  have e0 : y.Y X₀ = 0 := aux_eq_zero_lem_896 y X₀ h_step_36059
  intro X hX
  rw [aux_eq_zero_lem_896 _ X hX]
  have hA : w.aux_sym_49 0 R D o := ⟨y₀, hy₀, by rw [← e0]; exact hd₀⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.fld_2639
  have ha0 : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
  have hρ : (2 : ℝ) ≤ aux_sym_3513 β r := by
    have : (aux_sym_3513 β r : ℝ) = aux_sym_637 β r + 2 * r := by unfold aux_sym_3513; push_cast; ring
    linarith
  have hL : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith [hr.fld_2679])
  have hsL : 0 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * Real.log S₁ :=
    mul_nonneg (Real.sqrt_nonneg _) hL
  have hSR : (0 : ℝ) ≤ aux_sym_1409 := by linarith [hr.fld_1307]
  refine AuxNs1686.aux_sym_49.mono _ hA ?_ ?_ ?_
  · have p := mul_nonneg (by linarith : (0 : ℝ) ≤ R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) *
      Real.log S₁) ha0
    nlinarith
  · rcases le_total D 0 with hD0 | hD0
    · have : (0 : ℝ) ≤ aux_sym_1409 / 10 ^ 8 := by positivity
      linarith
    · have h1 : (1 : ℝ) ≤ (aux_sym_3513 β r : ℝ) * ((aux_sym_637 β r : ℝ) + 1) ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 hD0
      have h3 : aux_sym_1409 / 10 ^ 10 ≤ aux_sym_1409 / 10 ^ 8 := by
        apply div_le_div_of_nonneg_left hSR (by norm_num) (by norm_num)
      linarith
  · have ht : 1 ≤ Real.sqrt ((aux_sym_637 β r : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith)
    have h1 := mul_le_mul_of_nonneg_right ht h_step_6475
    linarith [hr.fld_1423, show (0 : ℝ) < 1 / S₁ by have := hr.fld_2679; positivity]

end aux_sym_10207.AuxNs200.AuxNs1530

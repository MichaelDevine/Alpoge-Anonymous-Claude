module
public import Proofs.Measure.MeasureZmodLog26
public import Proofs.Measure.MeasureZmodFilter40
import Proofs.Measure.MeasureZmodPrimeLe63
import Proofs.Measure.MeasureZmodNnrealEq9
import Proofs.Measure.MeasureMatrixZmodEq4
import Proofs.Measure.MeasureExpLogLe15
import Proofs.Measure.MeasurePrimeExpEqZero
import Proofs.Measure.MeasureNnreal8
import Proofs.Measure.MeasureExpLogLe10
import Proofs.Measure.MeasureDistNnrealLe3
import Proofs.Measure.MeasurableMeasureLogLe4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.MeasureZmodNs103

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

open Classical in
theorem aux_sym_124 : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_38513 US zc : ℝ} {h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427},
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    (∀ α j k, (h_step_51540 α j k : ℝ) ≤ r * ((h_step_51540 α j k : ℝ) - h_step_51540 α (j + 1) k)) →
    (∀ α j k, h_step_51540 α j k ≤ AuxNs259.auxDef_13334 r η k₀ α.2 j k) → (∀ α j k, ¬ AuxNs259.expDef_75 η k → h_step_51540 α j k = 0) →
    sc.ω.AuxNs6603 (1 / 8) fun P => ∀ E : aux_sym_1797 → aux_sym_4585 Φ β r → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 E →
      dist (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r))⁻¹ •
        aux_sym_312 (P : ℕ) (Finset.univ.image fun i : Fin 3 => AuxNs269.aux_sym_205 (P : ℕ) (some (auxDef_8627 i)))
          (aux_sym_86.zmodNnrealDef_27 P sc.n auxDef_8627 (fun i => some (auxDef_8627 i)) (Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r))
            (fun _ => (aux_sym_3513 β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => MeasureZmodNs58.aux_sym_3884 h η β r h_step_51540) E)
          (aux_sym_86.zmodDef_273 (P : ℕ) (0, 1)) : (w.core P).W'.M.F))
        ((1 : ℝ≥0) • aux_sym_86.aux_sym_8110 P sc.n (fun φ l => (auxDef_6766 (β := β) h η h_step_51540 (φ, l)).aux_sym_3831 h η) E (some 0)) ≤
      (C * aux_sym_7357.aux_decl_302 sc 5 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by
  obtain ⟨c₄, h₄⟩ := AuxNs1915.exp_log_le_lem_7
  obtain ⟨c₁, h₁⟩ := AuxNs1915.nnreal_eq_zero_lem_20
  obtain ⟨c₆, h₆⟩ := AuxNs1915.nnreal_eq_zero_lem_16
  refine ⟨max c₄ (max c₁ c₆), 10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc h_step_51540 hN h_step_51115 hst hle hoff
  have h_step_6847 := h_step_51115.mono (le_max_left c₄ (max c₁ c₆))
  have hR₁ := h_step_51115.mono ((le_max_left c₁ c₆).trans (le_max_right c₄ (max c₁ c₆)))
  have h_step_33364 := h_step_51115.mono ((le_max_right c₁ c₆).trans (le_max_right c₄ (max c₁ c₆)))
  obtain ⟨h_step_11129, h_step_22961, h_step_38958⟩ := h₆ hN h_step_33364 hst hle hoff
  refine AuxNs26.AuxNs6603.mono (ω := sc.ω) (AuxNs26.aux_lem_2689 (ω := sc.ω) fun P hP => ?_) (by norm_num)
    fun P _ h => h
  intro E hE
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  have h_step_7542 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
  obtain ⟨h_step_29253, -, -, -, -, h_step_56121, h_step_1806⟩ := h₄ hN h_step_6847 P hP
  obtain ⟨hcard, aux_sym_2202, ℓ, h_step_14815, hℓ⟩ := AuxNs1915.zmod_finset_eq_lem_8 P h_step_7542
  choose L h_step_20551 h_step_47151 hLc h_step_7324 using h₁ hN hR₁ hst hle hoff P hP
  have hr : 1 ≤ r := hN.fld_2639
  have hη : 0 < η := hN.fld_2681
  have hh : 0 < h := hN.h_pos
  have h_step_24638 : 0 ≤ aux_sym_9400 h := by unfold aux_sym_9400; positivity
  have h_step_54711 : ∀ α, (L α).a = Real.toNNReal (aux_sym_9400 h) := fun α => by rw [← h_step_20551 α, Real.toNNReal_coe]
  have hX : aux_sym_312 (P : ℕ) (Finset.univ.image fun i : Fin 3 => AuxNs269.aux_sym_205 (P : ℕ) (some (auxDef_8627 i)))
        (aux_sym_86.zmodNnrealDef_27 P sc.n auxDef_8627 (fun i => some (auxDef_8627 i)) (Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r))
          (fun _ => (aux_sym_3513 β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => MeasureZmodNs58.aux_sym_3884 h η β r h_step_51540) E)
        (aux_sym_86.zmodDef_273 (P : ℕ) (0, 1)) =
      aux_sym_312 (P : ℕ) (Finset.univ.image fun i : Fin 3 => AuxNs269.aux_sym_205 (P : ℕ) (some (auxDef_8627 i)))
        (fun v => aux_sym_4518 Finset.univ fun b => zmodDef_159 (w.sys P h_step_7542) sc.n ((L b).a • AuxNs214.nnrealDef_146 (aux_sym_637 β r) (L b).b (L b).c)
          (fun o l => E o (b, l)) (ℓ v)) (AuxNs269.aux_sym_205 (P : ℕ) (some 0)) := by
    rw [AuxNs1915.finset_of_zmod_nnreal_lem_4 P h_step_7542 _ _ _ _ h_step_11129 hE ℓ hℓ, aux_sym_2202]
    simp only [AuxNs1915.nnreal_lem_26 hr, h_step_54711, h_step_47151, hLc]
  have aux_sym_2568 := AuxNs1915.dist_sqrt_le_of_zmod_lem_4 (w.sys P h_step_7542) w.aux_sym_545 sc.aux_sym_1418 h_step_7542 h_step_29253 L hcard ℓ h_step_14815
    (fun b j μ hμ => h_step_7324 b j μ hμ) hE (some 0)
  rw [← hX] at aux_sym_2568
  simp only [h_step_54711, h_step_47151, hLc, Real.coe_toNNReal _ h_step_24638] at aux_sym_2568
  have hK : (aux_sym_4518 Finset.univ fun b => zmodDef_159 (w.sys P h_step_7542) sc.n
        (AuxNs4689.nnrealIndicatorDef_4 (aux_sym_637 β r) (aux_sym_9400 h) ((h_step_51540 b).aux_sym_3831 h η) (aux_sym_2427.aux_sym_3831 (fun j k => (r : ℝ≥0) * h_step_51540 b j k) h η))
        (fun o l => E o (b, l)) (some 0)) =
      aux_sym_86.aux_sym_8110 (w := w) P sc.n (fun b => AuxNs4689.nnrealIndicatorDef_4 (aux_sym_637 β r) (aux_sym_9400 h) ((h_step_51540 b).aux_sym_3831 h η)
        (aux_sym_2427.aux_sym_3831 (fun j k => (r : ℝ≥0) * h_step_51540 b j k) h η)) E (some 0) := by
    unfold aux_sym_86.aux_sym_8110
    rw [dif_pos h_step_7542]
  rw [hK] at aux_sym_2568
  have aux_sym_9959 := AuxNs1915.dist_log_le_of_zmod_lem_8 (w := w) P _ (fun φ l => (auxDef_6766 (β := β) h η h_step_51540 (φ, l)).aux_sym_3831 h η)
    h_step_22961 h_step_38958 ((((3 : ℕ) : ℝ≥0) * Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r))⁻¹) (by positivity : (0 : ℝ) ≤ 10 * η)
    (fun φ l j μ => AuxNs1915.nnreal_le_lem_65 hN hle hoff φ l j μ) hE
  rw [one_smul]
  refine (dist_triangle _ (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r))⁻¹) •
    aux_sym_86.aux_sym_8110 (w := w) P sc.n (fun b => AuxNs4689.nnrealIndicatorDef_4 (aux_sym_637 β r) (aux_sym_9400 h) ((h_step_51540 b).aux_sym_3831 h η)
      (aux_sym_2427.aux_sym_3831 (fun j k => (r : ℝ≥0) * h_step_51540 b j k) h η)) E (some 0)) _).trans ?_
  refine (add_le_add ((AuxNs1915.dist_le_lem_2 P _ _ _).trans
    (mul_le_mul_of_nonneg_left aux_sym_2568 (by positivity))) aux_sym_9959).trans ?_
  have h_step_36804 : (1 : ℝ) ≤ aux_sym_3513 β r := by
    have : 1 ≤ aux_sym_3513 β r := by unfold aux_sym_3513; omega
    exact_mod_cast this
  have hA : (0 : ℝ) < 3 * aux_sym_9400 h * (aux_sym_3513 β r : ℝ) := by unfold aux_sym_9400; positivity
  have aux_sym_393 : (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r))⁻¹ : ℝ≥0) : ℝ) =
      (3 * aux_sym_9400 h * (aux_sym_3513 β r : ℝ))⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    push_cast
    ring
  rw [aux_sym_393]
  have h_step_6503 : Fintype.card (aux_sym_4585 Φ β r) = Fintype.card (Φ × Fin (r + 1)) * (aux_sym_637 β r + 1) := by
    simp [aux_sym_4585, Fintype.card_prod]
  have h_step_18645 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ (Fintype.card (aux_sym_4585 Φ β r) : ℝ) := by
    rw [h_step_6503]
    exact_mod_cast Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have aux_sym_7333 : (0 : ℝ) ≤ (Fintype.card (aux_sym_4585 Φ β r) : ℝ) := Nat.cast_nonneg _
  have h_step_24407 : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ ((Fintype.card (aux_sym_4585 Φ β r) : ℝ) + 1) *
      Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by
    rcases Nat.eq_zero_or_pos (Fintype.card (aux_sym_4585 Φ β r)) with h0 | hpos
    · rw [h0]; simp
    · have h1 : (1 : ℝ) ≤ (Fintype.card (aux_sym_4585 Φ β r) : ℝ) := by exact_mod_cast hpos
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_one] at h2
      nlinarith
  have hs0 : 0 ≤ Real.sqrt (AuxNs4689.aux_decl_862 (P : ℕ) (aux_sym_637 β r) sc.n) := Real.sqrt_nonneg _
  have h_step_35520 : 0 ≤ Real.sqrt (Fintype.card (aux_sym_4585 Φ β r) : ℝ) := Real.sqrt_nonneg _
  have aux_sym_5336 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) * Real.sqrt (AuxNs4689.aux_decl_862 (P : ℕ) (aux_sym_637 β r) sc.n) ≤
      ((Fintype.card (aux_sym_4585 Φ β r) : ℝ) + 1) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) *
        Real.sqrt (AuxNs4689.aux_decl_862 (P : ℕ) (aux_sym_637 β r) sc.n) :=
    mul_le_mul_of_nonneg_right (h_step_18645.trans h_step_24407) hs0
  have aux_sym_5555 : ((Fintype.card (aux_sym_4585 Φ β r) : ℝ) + 1) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) *
        Real.sqrt (AuxNs4689.aux_decl_862 (P : ℕ) (aux_sym_637 β r) sc.n) ≤
      Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) * (aux_sym_7357.aux_decl_302 sc 1 * (3 * aux_sym_9400 h * (aux_sym_3513 β r : ℝ))) / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h_step_1806 h_step_35520]
  have aux_sym_3657 : (3 * aux_sym_9400 h * (aux_sym_3513 β r : ℝ))⁻¹ *
      ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * Real.sqrt (AuxNs4689.aux_decl_862 (P : ℕ) (aux_sym_637 β r) sc.n)) ≤
      aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) / 2 := by
    rw [inv_mul_le_iff₀ hA]
    nlinarith [aux_sym_5336, aux_sym_5555]
  have h_step_6506 : aux_sym_7357.aux_decl_302 sc 1 ≤ aux_sym_7357.aux_decl_302 sc 5 := by
    unfold aux_sym_7357.aux_decl_302
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sc.aux_sym_5686]) (by norm_num)
  have aux_sym_10327 : 0 ≤ aux_sym_7357.aux_decl_302 sc 1 := by unfold aux_sym_7357.aux_decl_302; exact Real.rpow_nonneg (by linarith [sc.aux_sym_5686]) _
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (le_trans (by norm_num) h_step_7542)
  have hx0 : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hP1)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have aux_sym_8098 : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ r * Θ := by nlinarith
  have hsq : Real.sqrt ((Fintype.card (aux_sym_4585 Φ β r) : ℝ) * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ))) ≤
      Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r) : ℝ) := by
    rw [Real.sqrt_mul aux_sym_7333, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt aux_sym_8098) h_step_35520
  have aux_sym_9236 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 10 * η)
  have aux_sym_4183 := mul_le_mul_of_nonneg_right h_step_6506 h_step_35520
  nlinarith [aux_sym_3657, aux_sym_9236, aux_sym_4183, h_step_35520, aux_sym_10327]

end aux_sym_10207.AuxNs200.MeasureZmodNs103

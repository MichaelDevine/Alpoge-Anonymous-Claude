module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureDistNnreal2
public import Proofs.Measure.MeasureDistNnrealEq5
public import Proofs.Measure.MeasureFilterNnrealEq6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

private theorem aux_eq_lem_5476 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] {y y' : AuxStruct302 w Γ} (h : y.Y = y'.Y) : y = y' := by
  obtain ⟨Y, e, m, f⟩ := y
  obtain ⟨Y', e', m', f'⟩ := y'
  dsimp only at h
  subst h
  rfl

private theorem of_nnreal_lem_46 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] {y y' : AuxStruct302 w Γ} {e : ℝ}
    (h : AuxNs207.aux_sym_7087 y y' e) (c : ℝ≥0) : AuxNs207.aux_sym_7087 (AuxStruct302.smul c y) (AuxStruct302.smul c y') (c * e) := by
  intro X hX
  show dist (c • y.Y X) (c • y'.Y X) ≤ c * e
  rw [aux_sym_10020.dist_eq_of_nnreal_lem]
  exact mul_le_mul_of_nonneg_left (h X hX) c.2

private theorem of_nnreal_lem_68 {w : aux_sym_9833.AuxNs1686} {Γ Θ : Type} [Fintype Γ] [Fintype Θ] {y y' : AuxStruct302 w Γ} {e : ℝ}
    (h : AuxNs207.aux_sym_7087 y y' e) (c : ℝ≥0) (φ : Γ → Θ) : AuxNs207.aux_sym_7087 (AuxNs207.nnreal_aux c φ y) (AuxNs207.nnreal_aux c φ y') e := by
  intro X hX
  show dist (y.Y X ⊞₂ c • aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X o))
    (y'.Y X ⊞₂ c • aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X o)) ≤ e
  refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h X hX

private theorem eq_of_nnreal_lem_171 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) {ρ : ℝ≥0} (hρ : ρ ≠ 0)
    (y : Fin k → AuxStruct302 w Γ) :
    AuxNs207.aux_sym_5632 hν pt t R (fun v => AuxStruct302.smul ρ (y v)) = AuxStruct302.smul ρ (AuxNs207.aux_sym_5632 hν pt (t * ρ) R y) := by
  apply aux_eq_lem_5476
  funext X
  have hd : AuxNs207.nnrealDef_29 hν t R (fun v => AuxStruct302.smul ρ (y v)) X = AuxNs207.nnrealDef_29 hν (t * ρ) R y X := by
    simp only [AuxNs207.nnrealDef_29, AuxStruct302.smul, smul_smul]
  show ((k : ℝ≥0) * t)⁻¹ • ((AuxNs207.nnrealDef_29 hν t R (fun v => AuxStruct302.smul ρ (y v)) X).aux_sym_228.aux_sym_347
      ((pt.1 : ℚ), (pt.2 : ℚ))).aux_sym_2728
    = ρ • (((k : ℝ≥0) * (t * ρ))⁻¹ • ((AuxNs207.nnrealDef_29 hν (t * ρ) R y X).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))).aux_sym_2728)
  rw [hd, smul_smul]
  congr 1
  rw [show (k : ℝ≥0) * (t * ρ) = ρ * ((k : ℝ≥0) * t) by ring, mul_inv ρ, ← mul_assoc, mul_inv_cancel₀ hρ, one_mul]

theorem nnreal_le_lem_63 : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (R : ℕ), 1 ≤ ϖ → (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (act : Γ → Δ → Γ) (z : AuxNs269 → AuxStruct302 w Γ) (ρ : ℝ≥0) (δ : ℝ),
      (∀ v, Le act (z v) (AuxStruct302.aux_sym_8746 ρ) δ) → 0 ≤ δ → sc.T ≤ ϖ →
      ∀ o : ℝ, 0 ≤ o → o * sc.T ≤ 1 →
      (∀ v, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (z v)) (R / ϖ) o) →
      (∃ R₀ : ℕ, ∀ v, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (AuxStruct302.aux_sym_8746 (w := w) (Γ := Δ) ρ)) (R₀ / ϖ) o) →
      Le act (AuxNs207.aux_sym_1960 (5 * ρ) (nnrealDef_221 ϖ R z)) (AuxStruct302.aux_sym_8746 (5 * ρ)) (C * δ + aux_sym_7357.aux_decl_302 sc 5) := by
  refine ⟨12, 1, ?_⟩
  intro w sc g h_step_31412 Θ hΘ aux_sym_7601 ϖ R h_step_44170 h_step_13195 h_step_42408 Γ Δ _ _ act z ρ δ hz hδ h_step_3930 o ho h_step_52891 h_step_27280 h_step_41516
  obtain ⟨R₀, hF⟩ := h_step_41516
  have h_step_47700 : (0 : ℝ≥0) < ϖ := lt_of_lt_of_le one_pos h_step_44170
  have aux_sym_2202 : AuxNs207.auxDef_4804 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩
  have h1 : ∀ i : Fin 3, Le act (AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (z (aux_sym_1160 i)))
      (AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (AuxStruct302.aux_sym_8746 (w := w) (Γ := Δ) ρ)) (4 * δ) := by
    intro i
    refine AuxNs207.aux_lem_29511 (AuxNs207.aux_lem_6993 (hz (aux_sym_1160 i)) (aux_sym_4323 (aux_sym_1160 i))) ?_
    have : (aux_sym_4323 (aux_sym_1160 i) : ℝ) ≤ 4 := by
      cases h : aux_sym_1160 i <;> simp [aux_sym_4323]
      norm_num
    nlinarith
  have h2 := AuxNs207.of_nnreal_lem_162 aux_sym_11033 (pt := (1, 0)) ⟨by decide, fun v => by simp⟩ (by norm_num) h_step_47700 (R := R) (R' := R₀) h1
    (fun i => h_step_27280 (aux_sym_1160 i)) (fun i => hF (aux_sym_1160 i))
  have h3 : Le act (nnrealDef_221 ϖ R z) (AuxStruct302.smul 3 (AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) ϖ R₀
      fun i => AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (AuxStruct302.aux_sym_8746 (w := w) (Γ := Δ) ρ)))
      (3 * (4 * δ + 20 * o + 100 / ϖ)) := by
    rw [nnrealDef_221]
    convert AuxNs207.aux_lem_6993 h2 3 using 1
    push_cast
    ring
  have h4 : AuxNs207.aux_sym_7087 (AuxStruct302.smul 3 (AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) ϖ R₀
      fun i => AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (AuxStruct302.aux_sym_8746 (w := w) (Γ := Δ) ρ)))
      (AuxStruct302.aux_sym_8746 (w := w) (Γ := Δ) (10 * ρ)) (400 * o + 4000 / ϖ) := by
    rcases eq_zero_or_pos ρ with hρ | hρ
    · subst hρ
      have aux_sym_3994 : (fun i : Fin 3 => AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (AuxStruct302.aux_sym_8746 (w := w) (Γ := Δ) 0))
          = fun _ => (AuxNs207.aux_sym_256 : AuxStruct302 w Δ) := by
        funext i
        apply aux_eq_lem_5476
        funext X
        show aux_sym_4323 (aux_sym_1160 i) • (0 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X = (0 : w.A.M.F)
        rw [aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.eq_zero_of_nnreal_lem]
      have aux_sym_2 : AuxStruct302.aux_sym_8746 (w := w) (Γ := Δ) (10 * 0) = AuxStruct302.smul 3 (AuxNs207.aux_sym_256 : AuxStruct302 w Δ) := by
        apply aux_eq_lem_5476
        funext X
        show (10 * 0 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X = (3 : ℝ≥0) • (0 : w.A.M.F)
        rw [mul_zero, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.eq_zero_of_nnreal_lem]
      rw [aux_sym_3994, aux_sym_2]
      have h_step_18726 : AuxNs207.AuxNs5581 (AuxNs207.aux_sym_256 : AuxStruct302 w Δ) (R₀ / ϖ) o := by
        intro X hX
        obtain ⟨u, hu, -⟩ := hF (aux_sym_1160 0) X hX
        refine ⟨(0 : ℝ≥0) • u, (hu.smul 0).mono (by simp; positivity), ?_⟩
        show dist ((0 : ℝ≥0) • u) (0 : w.A.M.F) ≤ o
        rw [aux_sym_10020.nnreal_eq_zero_lem_2, dist_self]
        exact ho
      have hc := AuxNs207.of_nnreal_lem_450 aux_sym_11033 aux_sym_2202 (by norm_num) h_step_47700 (R := R₀) (AuxNs207.aux_sym_256 : AuxStruct302 w Δ) h_step_18726
      refine aux_sym_10207.AuxNs77.MeasureFilterNs11.aux_lem_22123 (of_nnreal_lem_46 hc 3) ?_
      have hp : (0 : ℝ) ≤ 1 / (ϖ : ℝ) := by positivity
      have e1 : (22 : ℝ) / ϖ = 22 * (1 / ϖ) := by ring
      have e2 : (4000 : ℝ) / ϖ = 4000 * (1 / ϖ) := by ring
      rw [e1, e2]
      push_cast
      nlinarith
    · have h_step_22640 : ρ ≠ 0 := hρ.ne'
      have hρr : (0 : ℝ) < ρ := hρ
      set n : Fin 3 → ℕ := ![4, 3, 3] with hn
      have el : (fun i : Fin 3 => AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (AuxStruct302.aux_sym_8746 (w := w) (Γ := Δ) ρ))
          = fun i => AuxStruct302.smul ρ (AuxNs207.nnreal_aux (n i : ℝ≥0) id (AuxNs207.aux_sym_256 : AuxStruct302 w Δ)) := by
        funext i
        apply aux_eq_lem_5476
        funext X
        show aux_sym_4323 (aux_sym_1160 i) • ρ • aux_sym_9505 w.A.toAuxStruct53 X
          = ρ • ((0 : w.A.M.F) ⊞₂ (n i : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => id (X o))
        rw [aux_sym_10020.aux_sym_3680, smul_smul, smul_smul]
        congr 1
        fin_cases i <;> simp [n, aux_sym_4323, aux_sym_1160, mul_comm]
      rw [el, eq_of_nnreal_lem_171 aux_sym_11033 (1, 0) ϖ R₀ h_step_22640]
      have ht : (0 : ℝ≥0) < ϖ * ρ := mul_pos h_step_47700 hρ
      have h_step_41469 : (0 : ℝ) < ϖ := h_step_47700
      have hz : AuxNs207.AuxNs5581 (AuxNs207.aux_sym_256 : AuxStruct302 w Δ) (R₀ / ((ϖ * ρ : ℝ≥0) : ℝ)) (o / ρ) := by
        intro X hX
        obtain ⟨u, hu, -⟩ := hF (aux_sym_1160 0) X hX
        refine ⟨(0 : ℝ≥0) • u, (hu.smul 0).mono (by simp; positivity), ?_⟩
        show dist ((0 : ℝ≥0) • u) (0 : w.A.M.F) ≤ o / ρ
        rw [aux_sym_10020.nnreal_eq_zero_lem_2, dist_self]
        positivity
      have h_step_10735 : ∀ v, AuxNs207.AuxNs5581 (AuxNs207.nnreal_aux (n v : ℝ≥0) id (AuxNs207.aux_sym_256 : AuxStruct302 w Δ))
          (R₀ / ((ϖ * ρ : ℝ≥0) : ℝ)) (o / ρ) := by
        intro v X hX
        obtain ⟨u, hu, hd⟩ := hF (aux_sym_1160 v) X hX
        have aux_sym_5223 : (AuxNs207.nnreal_aux (n v : ℝ≥0) id (AuxNs207.aux_sym_256 : AuxStruct302 w Δ)).Y X
            = ρ⁻¹ • (AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 v)) (AuxStruct302.aux_sym_8746 (w := w) (Γ := Δ) ρ)).Y X := by
          have := congrArg (fun y : AuxStruct302 w Δ => y.Y X) (congrFun el v)
          rw [this]
          show _ = ρ⁻¹ • ρ • _
          rw [smul_smul, inv_mul_cancel₀ h_step_22640, one_smul]
        refine ⟨ρ⁻¹ • u, ?_, ?_⟩
        · have := hu.smul ρ⁻¹
          convert this using 1
          push_cast
          field_simp
        · rw [aux_sym_5223, aux_sym_10020.dist_eq_of_nnreal_lem]
          push_cast
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left hd (by positivity)
      have aux_sym_2568 : AuxNs207.AuxNs5581 (AuxStruct302.aux_sym_8746 (w := w) (Γ := Δ) 1) (R₀ / ((ϖ * ρ : ℝ≥0) : ℝ)) (o / ρ) := by
        intro X hX
        obtain ⟨u, hu, hd⟩ := hF (aux_sym_1160 0) X hX
        have aux_sym_5223 : (AuxStruct302.aux_sym_8746 (w := w) (Γ := Δ) 1).Y X
            = (4 * ρ)⁻¹ • (AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 0)) (AuxStruct302.aux_sym_8746 (w := w) (Γ := Δ) ρ)).Y X := by
          show (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X = (4 * ρ)⁻¹ • aux_sym_4323 (aux_sym_1160 0) • ρ • aux_sym_9505 w.A.toAuxStruct53 X
          rw [smul_smul, smul_smul]
          congr 1
          simp only [aux_sym_1160, aux_sym_4323, Matrix.cons_val_zero]
          field_simp
        refine ⟨(4 * ρ)⁻¹ • u, ?_, ?_⟩
        · refine (hu.smul (4 * ρ)⁻¹).mono ?_
          have h1 : (0 : ℝ) ≤ R₀ / ϖ := by positivity
          rw [show (R₀ : ℝ) / ((ϖ * ρ : ℝ≥0) : ℝ) = (ρ : ℝ)⁻¹ * (R₀ / ϖ) by push_cast; field_simp]
          refine mul_le_mul_of_nonneg_right ?_ h1
          push_cast
          rw [inv_le_inv₀ (by positivity) hρr]
          linarith
        · rw [aux_sym_5223, aux_sym_10020.dist_eq_of_nnreal_lem]
          push_cast
          have : ((4 : ℝ) * ρ)⁻¹ * dist u _ ≤ ((4 : ℝ) * ρ)⁻¹ * o :=
            mul_le_mul_of_nonneg_left hd (by positivity)
          refine this.trans ?_
          rw [div_eq_inv_mul]
          refine mul_le_mul_of_nonneg_right ?_ ho
          rw [inv_le_inv₀ (by positivity) hρr]; linarith
      have hB := aux_sym_86.nnreal_sum_lem_6 aux_sym_11033 aux_sym_2202 (by norm_num) ht n (fun _ => (AuxNs207.aux_sym_256 : AuxStruct302 w Δ))
        (fun _ => hz) h_step_10735 aux_sym_2568
      have hC := AuxNs207.of_nnreal_lem_450 aux_sym_11033 aux_sym_2202 (by norm_num) ht (R := R₀) (AuxNs207.aux_sym_256 : AuxStruct302 w Δ) hz
      have hD := of_nnreal_lem_68 hC (((∑ v, n v : ℕ) : ℝ≥0) / 3) id
      have hE := aux_sym_10207.AuxNs77.MeasureFilterNs11.aux_lem_17280 hB hD
      have hG := of_nnreal_lem_46 (of_nnreal_lem_46 hE ρ) 3
      have aux_sym_4369 : AuxStruct302.smul 3 (AuxStruct302.smul ρ (AuxNs207.nnreal_aux (((∑ v, n v : ℕ) : ℝ≥0) / 3) id (AuxNs207.aux_sym_256 : AuxStruct302 w Δ)))
          = AuxStruct302.aux_sym_8746 (w := w) (Γ := Δ) (10 * ρ) := by
        apply aux_eq_lem_5476
        funext X
        show (3 : ℝ≥0) • ρ • ((0 : w.A.M.F) ⊞₂ (((∑ v, n v : ℕ) : ℝ≥0) / 3) • aux_sym_9505 w.A.toAuxStruct53 fun o => id (X o))
          = (10 * ρ) • aux_sym_9505 w.A.toAuxStruct53 X
        rw [aux_sym_10020.aux_sym_3680, smul_smul, smul_smul]
        congr 1
        simp [n, Fin.sum_univ_three]
        ring
      rw [aux_sym_4369] at hG
      refine aux_sym_10207.AuxNs77.MeasureFilterNs11.aux_lem_22123 hG ?_
      have hs : (∑ v, (n v : ℝ)) = 10 := by
        simp [n, Fin.sum_univ_three]; norm_num
      rw [hs]
      have aux_sym_2758 : (ρ : ℝ) * (10 * (1 + 10) * (o / ρ) + 100 * (1 + 10) / ((ϖ : ℝ) * ρ)
          + (2 * (o / ρ) + 22 / ((ϖ : ℝ) * ρ))) = 112 * o + 1122 * (1 / ϖ) := by
        field_simp
        ring
      have hp : (0 : ℝ) ≤ 1 / (ϖ : ℝ) := by positivity
      have e2 : (4000 : ℝ) / ϖ = 4000 * (1 / ϖ) := by ring
      push_cast
      rw [aux_sym_2758, e2]
      nlinarith
  have h5 := AuxNs207.aux_lem_32163 h3 h4
  have aux_sym_10106 := AuxNs207.of_nnreal_lem_453 h5 (5 * ρ)
  have h7 : AuxNs207.aux_sym_7087 (AuxNs207.aux_sym_1960 (5 * ρ) (AuxStruct302.aux_sym_8746 (w := w) (Γ := Δ) (10 * ρ)))
      (AuxStruct302.aux_sym_8746 (w := w) (Γ := Δ) (5 * ρ)) 0 := by
    rcases eq_zero_or_pos ρ with hρ | hρ
    · subst hρ
      have key := aux_sym_10207.Filter.AuxNs2086.of_nnreal_lem_159 (AuxStruct302.aux_sym_8746 (w := w) (Γ := Δ) 0) 0
      have aux_sym_10896 : AuxStruct302.aux_sym_8746 (w := w) (Γ := Δ) (10 * 0) =
          AuxNs207.add (AuxStruct302.smul 0 (AuxStruct302.aux_sym_8746 (w := w) (Γ := Δ) 0)) (AuxStruct302.aux_sym_8746 0) := by
        apply aux_eq_lem_5476
        funext X
        show (10 * 0 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X = (0 : ℝ≥0) • (0 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X ⊞₂ (0 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X
        simp
      have aux_sym_8738 : AuxStruct302.aux_sym_8746 (w := w) (Γ := Δ) (5 * 0) = AuxStruct302.smul 0 (AuxStruct302.aux_sym_8746 (w := w) (Γ := Δ) 0) := by
        apply aux_eq_lem_5476
        funext X
        show (5 * 0 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X = (0 : ℝ≥0) • (0 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X
        simp
      rw [aux_sym_10896, aux_sym_8738, mul_zero]
      exact key
    · have key := aux_sym_10207.AuxNs77.MeasureFilterNs11.of_nnreal_lem_58 (w := w) (5 * ρ) (10 * ρ) (by positivity)
        (by rw [show (10 : ℝ≥0) * ρ = 5 * ρ + 5 * ρ by ring]; exact le_add_of_nonneg_left (by positivity))
        (AuxNs207.aux_sym_256 : AuxStruct302 w Δ)
      have aux_sym_10896 : AuxStruct302.aux_sym_8746 (w := w) (Γ := Δ) (10 * ρ) = AuxNs207.nnreal_aux (10 * ρ) id (AuxNs207.aux_sym_256 : AuxStruct302 w Δ) := by
        apply aux_eq_lem_5476
        funext X
        show (10 * ρ) • aux_sym_9505 w.A.toAuxStruct53 X = (0 : w.A.M.F) ⊞₂ (10 * ρ) • aux_sym_9505 w.A.toAuxStruct53 (fun o => id (X o))
        simp
      have aux_sym_8738 : AuxStruct302.aux_sym_8746 (w := w) (Γ := Δ) (5 * ρ) = AuxNs207.nnreal_aux (10 * ρ - 5 * ρ) id (AuxNs207.aux_sym_256 : AuxStruct302 w Δ) := by
        apply aux_eq_lem_5476
        funext X
        show (5 * ρ) • aux_sym_9505 w.A.toAuxStruct53 X = (0 : w.A.M.F) ⊞₂ (10 * ρ - 5 * ρ) • aux_sym_9505 w.A.toAuxStruct53 (fun o => id (X o))
        rw [show (10 : ℝ≥0) * ρ - 5 * ρ = 5 * ρ by
          rw [show (10 : ℝ≥0) * ρ = 5 * ρ + 5 * ρ by ring]; exact add_tsub_cancel_right _ _]
        simp
      rw [aux_sym_10896, aux_sym_8738]
      exact key
  have h_step_21241 := AuxNs207.aux_lem_32163 aux_sym_10106 h7
  refine AuxNs207.aux_lem_29511 h_step_21241 ?_
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := h_step_31412.aux_sym_4140.1
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have aux_sym_9572 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hsq : (9160 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 2) := by
    have h_step_21241 : (9160 : ℝ) ^ 2 ≤ 10 ^ 8 := by norm_num
    have h_step_256 : (10 : ℝ) ^ 8 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) aux_sym_4786.le]
    exact h_step_21241.trans (h_step_256.trans hT)
  have aux_sym_5406 : sc.T ^ ((1 : ℝ) / 2) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5) + 1) :=
    Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have key : 9160 / sc.T ≤ aux_sym_7357.aux_decl_302 sc 5 := by
    unfold aux_sym_7357.aux_decl_302
    rw [div_le_iff₀ aux_sym_4786, ← Real.rpow_add_one aux_sym_4786.ne']
    linarith
  have h_step_1649 : o ≤ 1 / sc.T := by rw [le_div_iff₀ aux_sym_4786]; linarith
  have h_step_615 : 1 / (ϖ : ℝ) ≤ 1 / sc.T := one_div_le_one_div_of_le aux_sym_4786 h_step_3930
  have e1 : (9160 : ℝ) / sc.T = 9160 * (1 / sc.T) := by ring
  have e2 : (100 : ℝ) / ϖ = 100 * (1 / ϖ) := by ring
  have aux_sym_7858 : (4000 : ℝ) / ϖ = 4000 * (1 / ϖ) := by ring
  rw [e2, aux_sym_7858]
  rw [e1] at key
  push_cast
  linarith

variable {w : aux_sym_9833.AuxNs1686}

theorem of_nnreal_lem_333 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ}
    {ρ ρ' : ℝ≥0} {δ : ℝ} (h : Le act ξ (AuxStruct302.aux_sym_8746 (Γ := Δ) ρ) δ) (hρ : ρ ≤ ρ') :
    Le act ξ (AuxStruct302.aux_sym_8746 (Γ := Δ) ρ') δ := by
  have h2 := AuxNs207.aux_lem_278 h (AuxStruct302.aux_sym_8746 (w := w) (Γ := Δ) (ρ' - ρ))
  have he : AuxNs207.add (AuxStruct302.aux_sym_8746 (w := w) (Γ := Δ) ρ) (AuxStruct302.aux_sym_8746 (ρ' - ρ)) = AuxStruct302.aux_sym_8746 ρ' := by
    apply aux_eq_lem_5476
    funext X
    show ρ • aux_sym_9505 w.A.toAuxStruct53 X ⊞₂ (ρ' - ρ) • aux_sym_9505 w.A.toAuxStruct53 X = ρ' • aux_sym_9505 w.A.toAuxStruct53 X
    rw [aux_sym_10020.aux_sym_2792, add_tsub_cancel_of_le hρ]
  rwa [he] at h2

end aux_sym_10207.Filter

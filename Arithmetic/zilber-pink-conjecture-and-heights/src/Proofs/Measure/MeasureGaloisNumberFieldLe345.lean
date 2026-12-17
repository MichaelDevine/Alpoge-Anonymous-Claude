module
public import Proofs.Measure.MeasureIntegralGalois20
public import Proofs.Galois.GaloisNumberFieldMatrixLe24
public import Proofs.Measure.MeasureGaloisNumberField301
public import Proofs.Measure.MeasureGaloisNumberFieldEq121
public import Proofs.Measure.MeasureGaloisNumberFieldEq124
public import Proofs.Measure.MeasureGaloisNumberFieldLe307
public import Proofs.Measure.MeasureGaloisNumberField318

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256
namespace AuxNs4158
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {k : ℕ}

theorem log_finset_le_lem_56 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ}, 1 ≤ k → ∀ (E : h.AuxNs4061 k), E.aux_sym_10349 (0, 1) →
    ∀ {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}, h.AuxStruct61 E s W → ∀ n : ℤ,
      h.auxDef_6549 (iInfDef_7 E s n (2 * ∑ v, s v + 1)) +
          ∑ v, ∑ i ∈ Finset.range (s v), h.auxDef_6549 ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) -
          c * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (aux_sym_3844.aux_sym_6360 (W (n - 3)) - aux_sym_3844.aux_sym_6360 (W (n + 2))) -
          c * (∑ v, s v : ℕ) * Real.log (24 * (∑ v, s v : ℕ)) ≤
        h.auxDef_6549 (iInfDef_7 E s (n + 1) (3 * ∑ v, s v + 1)) := by
  obtain ⟨C, aux_sym_9197, h_step_1037⟩ := AuxNs4812.matrix_sum_le_lem (h := h)
  have h_step_11388 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set a : ℝ := Real.log C / Real.log 2 with ha
  set aux_sym_6630 : ℝ := Real.log (Fintype.card h.D) with h_step_45764
  have ha0 : 0 ≤ a := div_nonneg (Real.log_natCast_nonneg C) h_step_11388.le
  have hD0 : 0 ≤ aux_sym_6630 := Real.log_natCast_nonneg _
  refine ⟨4 * (a + 3) + 36 + 36 * aux_sym_6630, by linarith, ?_⟩
  intro k hk E h₀ s W hW n
  obtain ⟨aux_sym_1905, hinj, hN, h_step_40784⟩ := h_step_1037 hk E h₀ hW n (e := 2 * ∑ v, s v + 1) le_rfl
  have h_step_51692 : 1 ≤ ∑ v, s v :=
    (hW.pos ⟨0, hk⟩).trans (Finset.single_le_sum (fun v _ => Nat.zero_le (s v)) (Finset.mem_univ _))
  have h_step_6656 : 1 ≤ E.H := E.one_le
  set Z := aux_sym_10033.aux_sym_3244 fun p : (Σ v, Fin (s v)) => (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)
    with aux_sym_5944
  have h_step_10824 : h.W.AuxNs457 Z := AuxNs4812.aux_lem_5748 fun p => (E.fin p.1).2 _
  have h_step_47918 := aux_lem_23224 E s n (2 * ∑ v, s v + 1)
  have h_step_24194 : h.W.AuxNs457 ((iInfDef_7 E s n (2 * ∑ v, s v + 1)).aux_sym_6126 Z) := AuxNs4812.aux_lem_18298 h_step_47918 h_step_10824
  have h_step_5839 : h.W.AuxNs457 (AuxStruct26.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) :=
    AuxNs4812.aux_lem_13320 (hW.word _)
  have hle := AuxNs4812.sum_le_lem_89 E hW n
  rw [show 2 * ∑ v, s v + 1 + ∑ v, s v - 1 = 3 * ∑ v, s v by omega] at hN
  have hN1 : 1 ≤ C * (2 * E.H) ^ (3 * ∑ v, s v) :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
  have hcard : Fintype.card (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) = 2 * ∑ v, s v + 1 + ∑ v, s v := by
    simp [Fintype.card_sum, Fintype.card_sigma]
  have hrel := h.toExt.log_card_le_of_matrix_lem_15 h_step_24194 h_step_5839 hle aux_sym_1905 hinj hN1 hN
  rw [h_step_40784, AuxNs4812.eq_of_matrix_card_lem_3 (by rw [hcard, Fintype.card_fin]) aux_sym_1905 hinj (hW.word _), hcard,
    Fintype.card_fin] at hrel
  have h_step_26605 : h.auxDef_6549 ((iInfDef_7 E s n (2 * ∑ v, s v + 1)).aux_sym_6126 Z) =
      h.auxDef_6549 (iInfDef_7 E s n (2 * ∑ v, s v + 1)) +
        ∑ v, ∑ i ∈ Finset.range (s v), h.auxDef_6549 ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) := by
    rw [h.toExt.aux_eq_lem_4939 _ _ h_step_47918 h_step_10824, aux_sym_5944, h.toExt.sum_eq_lem_453 (fun p : (Σ v, Fin (s v)) =>
      (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)) fun p => (E.fin p.1).2 _, Fintype.sum_sigma]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    exact Fin.sum_univ_eq_sum_range (fun i => h.auxDef_6549 ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ))) (s v)
  have hT : h.auxDef_6549 (iInfDef_7 E s (n + 1) (2 * ∑ v, s v + 1 + ∑ v, s v)) =
      h.auxDef_6549 (iInfDef_7 E s (n + 1) (3 * ∑ v, s v + 1)) := by
    rw [show 2 * ∑ v, s v + 1 + ∑ v, s v = 3 * ∑ v, s v + 1 by omega]
  rw [h_step_26605, hT] at hrel
  have h_step_37247 := AuxNs4812.sum_le_lem_149 hk E hW n
  have h_step_36824 : aux_sym_3844.aux_sym_6360 (AuxStruct26.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) =
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * aux_sym_3844.aux_sym_6360 (W (n + 2)) := by
    rw [aux_sym_3844.aux_lem_27474, hcard]
  have hΔ : 0 ≤ aux_sym_3844.aux_sym_6360 (W (n - 3)) - aux_sym_3844.aux_sym_6360 (W (n + 2)) :=
    sub_nonneg.2 (aux_sym_3844.aux_le_lem_1915 (hW.anti (by omega)))
  have hc3 : ((3 * ∑ v, s v + 1 : ℕ) : ℝ) = 3 * ((∑ v, s v : ℕ) : ℝ) + 1 := by push_cast; ring
  have aux_sym_514 : ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) = 3 * ((∑ v, s v : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hc3] at h_step_37247
  rw [aux_sym_514] at h_step_36824 hrel
  have h_step_5067 : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast h_step_6656
  have hσ : (1 : ℝ) ≤ ((∑ v, s v : ℕ) : ℝ) := by exact_mod_cast h_step_51692
  have h_step_4666 : ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) = (C : ℝ) * (2 * (E.H : ℝ)) ^ (3 * ∑ v, s v) := by
    push_cast; ring
  have h_step_33088 : Real.log ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) =
      Real.log C + 3 * ((∑ v, s v : ℕ) : ℝ) * Real.log (2 * E.H) := by
    rw [h_step_4666, Real.log_mul (by exact_mod_cast (show C ≠ 0 by omega)) (pow_ne_zero _ (by linarith)),
      Real.log_pow]
    push_cast
    ring
  have h_step_2706 : 0 ≤ Real.log ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hM1 : 3 * aux_sym_9945 (2 * ∑ v, s v + 1 + ∑ v, s v + 2 * (2 * ∑ v, s v + 1 + ∑ v, s v)) ≤
      36 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
    have h1 : aux_sym_9945 (2 * ∑ v, s v + 1 + ∑ v, s v + 2 * (2 * ∑ v, s v + 1 + ∑ v, s v)) ≤ aux_sym_9945 (12 * ∑ v, s v) :=
      aux_lem_27594 (by omega)
    have h2 : aux_sym_9945 (12 * ∑ v, s v) = 12 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
      unfold aux_sym_9945
      push_cast
      ring_nf
    linarith
  have h_step_52977 : 1 ≤ Real.log (24 * ((∑ v, s v : ℕ) : ℝ)) := by
    have he : Real.exp 1 ≤ 24 * ((∑ v, s v : ℕ) : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos 1) he
  set σ : ℝ := ((∑ v, s v : ℕ) : ℝ) with h_step_55035
  set ℓ : ℝ := Real.log (2 * (E.H : ℝ)) with h_step_46911
  set Δ : ℝ := aux_sym_3844.aux_sym_6360 (W (n - 3)) - aux_sym_3844.aux_sym_6360 (W (n + 2)) with h_step_54219
  set h_step_27871 : ℝ := Real.log (24 * σ) with h_step_22570
  set aux_sym_9989 : ℝ := Real.log ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) with h_step_9460
  have h_step_44469 : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) (by linarith)
  have h_step_6812 : 0 ≤ ℓ := h_step_11388.le.trans h_step_44469
  have h_step_41110 : aux_sym_9989 ≤ (a + 3) * σ * ℓ := by
    rw [h_step_33088]
    have h0 : Real.log C = a * Real.log 2 := by rw [ha, div_mul_cancel₀ _ h_step_11388.ne']
    have h1 : a * Real.log 2 ≤ a * ℓ := mul_le_mul_of_nonneg_left h_step_44469 ha0
    have h2 : a * ℓ * 1 ≤ a * ℓ * σ := mul_le_mul_of_nonneg_left hσ (mul_nonneg ha0 h_step_6812)
    nlinarith
  have aux_sym_8200 : (aux_sym_3844.aux_sym_6360 ((iInfDef_7 E s n (2 * ∑ v, s v + 1)).aux_sym_6126 Z) -
      aux_sym_3844.aux_sym_6360 (AuxStruct26.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) * aux_sym_9989 ≤
      (4 * (a + 3) + 36 + 36 * aux_sym_6630) * σ ^ 2 * ℓ * Δ := by
    have hX : aux_sym_3844.aux_sym_6360 ((iInfDef_7 E s n (2 * ∑ v, s v + 1)).aux_sym_6126 Z) -
        aux_sym_3844.aux_sym_6360 (AuxStruct26.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) ≤ (3 * σ + 1) * Δ := by
      rw [h_step_36824, h_step_54219]
      nlinarith
    have hP : 0 ≤ Δ * (a + 3) * σ * ℓ :=
      mul_nonneg (mul_nonneg (mul_nonneg hΔ (by linarith)) (by linarith)) h_step_6812
    have hQ : 0 ≤ σ ^ 2 * ℓ * Δ := mul_nonneg (mul_nonneg (by positivity) h_step_6812) hΔ
    have h1 := mul_le_mul_of_nonneg_right hX h_step_2706
    have h2 : (3 * σ + 1) * Δ * aux_sym_9989 ≤ (3 * σ + 1) * Δ * ((a + 3) * σ * ℓ) :=
      mul_le_mul_of_nonneg_left h_step_41110 (mul_nonneg (by linarith) hΔ)
    have h3 : (3 * σ + 1) * (Δ * (a + 3) * σ * ℓ) ≤ (4 * σ) * (Δ * (a + 3) * σ * ℓ) :=
      mul_le_mul_of_nonneg_right (by linarith) hP
    have h4 : 0 ≤ (36 + 36 * aux_sym_6630) * (σ ^ 2 * ℓ * Δ) := mul_nonneg (by linarith) hQ
    linarith [h1, h2, h3, h4]
  have hM2 : 3 * ((3 * σ + 1) + 2 * (3 * σ + 1)) * aux_sym_6630 ≤ 36 * aux_sym_6630 * σ * h_step_27871 := by
    have h1 : 0 ≤ aux_sym_6630 * (σ - 1) := mul_nonneg hD0 (by linarith)
    have h2 : 0 ≤ aux_sym_6630 * σ * (h_step_27871 - 1) := mul_nonneg (mul_nonneg hD0 (by linarith)) (by linarith)
    linarith only [h1, h2]
  have hA : 0 ≤ 4 * (a + 3) * σ * h_step_27871 := by
    have : 0 ≤ h_step_27871 := by linarith
    positivity
  linarith only [hrel, aux_sym_8200, hM1, hM2, hA]

end AuxNs4158
end aux_sym_9833.Field

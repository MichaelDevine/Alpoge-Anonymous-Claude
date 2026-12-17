module
public import Proofs.MvPolynomial.MvpolyPolyAlgHomNeZero3
public import Proofs.NumberField.NumberFieldMatrixFinrankLt
public import Proofs.NumberField.NumberFieldPlaceFinrankLe62

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892 AuxNs3019.AuxNs6255

private theorem aux_le_lem_10700 {W H M K : ℝ} (hH : 0 ≤ H) (hM : 0 ≤ M) (hK : 1 ≤ K)
    (h : W - 1 ≤ (405 * H + 400 * W + 450) / (10 ^ 4 * K + 1) + M) : W ≤ H / K + 2 * M + 10 := by
  have hK0 : 0 < K := by linarith
  have hD : 0 < 10 ^ 4 * K + 1 := by positivity
  rw [div_add' _ _ _ hD.ne', le_div_iff₀ hD] at h
  set U := H / K with hU
  have h_step_5967 : H = U * K := by rw [hU, div_mul_cancel₀ _ hK0.ne']
  have h_step_23455 : 0 ≤ U := div_nonneg hH hK0.le
  rw [h_step_5967] at h
  have hpos : 0 < 10 ^ 4 * K - 399 := by linarith
  refine le_of_mul_le_mul_right ?_ hpos
  nlinarith [mul_nonneg h_step_23455 (sub_nonneg.2 hK), mul_nonneg hM (sub_nonneg.2 hK)]

theorem aux_lem_16948 : auxDef_10632 := by
  intro hloc _ h_step_21191 N Q err h_step_23817 k F _ _ a b c T hQ hc hΔ hT hcard
  classical
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = 10 ^ 4 * (k + 1) := ⟨_, rfl⟩
  rw [← hg] at hQ hcard
  set T' : Set ((Unit ⊕ Fin 4 → F) × (Unit → Unit ⊕ Fin 4 → F)) :=
    (fun p : F × F => (auxDef_11113 a p.1 p.2, auxDef_6359 a p.1 p.2)) ''
      {p ∈ T | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 3 * p.1 ^ 2 + a ≠ 0 ∧ p.1 + 1 ≠ 0 ∧ p.2 + 1 ≠ 0} with hT'
  have h_step_20501 : ∀ q ∈ T', auxDef_11051 mvpolyDef_254 (auxDef_6050 a b c) q.1 q.2 := by
    rintro _ ⟨p, ⟨hpT, -, hy, -⟩, rfl⟩
    exact aux_lem_28533 c (hT p hpT).1 hy
  have h_step_39047 : AuxNs235 (N g) T' := by
    intro H hH aux_sym_8921
    obtain ⟨P, hP0, hPdeg, h_step_46800⟩ := poly_eval_lem H hH
    have hle : ((2 * P.natDegree + 20 : ℕ) : ℕ∞) ≤ ((2 * N g + 20 : ℕ) : ℕ∞) := by
      exact_mod_cast (by omega : 2 * P.natDegree + 20 ≤ 2 * N g + 20)
    obtain ⟨p, hpT, hPp, hx, hy, hdy, hx1, hy1⟩ :=
      eval_ne_zero_of_poly_lem_3 hP0 (fun p hp => (hT p hp).1) (hle.trans_lt hcard)
    refine ⟨_, ⟨p, ⟨hpT, hx, hy, hdy, hx1, hy1⟩, rfl⟩, ?_⟩
    have hcomp : auxDef_11113 a p.1 p.2 ∘ Sum.inl = fun _ => p.1 := rfl
    rw [hcomp, ← h_step_46800]
    exact hPp
  have h_step_12753 : Fintype.card (Fin 5 ⊕ Unit ⊕ Fin 4) ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, hg]
    omega
  obtain ⟨q, h_step_18511, h_step_41736⟩ := h_step_23817 g (Fin 5) Unit (Fin 4) mvpolyDef_254 h_step_12753
    (aux_lem_4680 (by omega)) F hQ (auxDef_6050 a b c) T' h_step_20501 h_step_39047
  obtain ⟨p, ⟨hpT, hx, hy, hdy, hx1, hy1⟩, rfl⟩ := h_step_18511
  refine ⟨p, hpT, ?_⟩
  have h_step_25907 := (hT p hpT).1
  have h_step_16362 := finrank_le_of_number_field_place_lem_5 hloc hc hΔ h_step_25907 hx hy hdy hx1 hy1
    (fun w aux_sym_10106 h_step_19795 ha hb hD => (hT p hpT).2 w aux_sym_10106 h_step_19795 ha hb hD) h_step_41736
  have aux_sym_1538 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.mpr Module.finrank_pos
  have aux_sym_6653 : (0 : ℝ) < finrank ℚ F := by linarith
  have hl : ∀ z : F, logHeight₁ z = finrank ℚ F * ht z := fun z => by
    rw [ht, mul_div_cancel₀ _ aux_sym_6653.ne']
  have hnn : ∀ z : F, 0 ≤ ht z := fun z => div_nonneg (zero_le_logHeight₁ z) aux_sym_6653.le
  have hsum := sum_le_of_number_field_lem_5 a b c p.1 p.2
  have hxy := (h_step_21191 F a b p.1 p.2 h_step_25907 hΔ).1
  simp only [hl, ← Finset.mul_sum] at h_step_16362
  set S := ∑ j, ht (auxDef_6050 a b c j) + ∑ l, ht (auxDef_11113 a p.1 p.2 l) with hS
  set e := err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) with he
  set M := max 0 e with hM
  have aux_sym_7333 : 0 ≤ M := le_max_left _ _
  have hed : e / finrank ℚ F ≤ M := (div_le_div_of_nonneg_right (le_max_right 0 e) aux_sym_6653.le).trans
    (div_le_self aux_sym_7333 aux_sym_1538)
  have hE : (1 / ((g : ℝ) + 1) * (finrank ℚ F * ∑ j, ht (auxDef_6050 a b c j) +
      finrank ℚ F * ∑ l, ht (auxDef_11113 a p.1 p.2 l)) + e) / finrank ℚ F = S / ((g : ℝ) + 1) + e / finrank ℚ F := by
    rw [hS]
    field_simp
  rw [hE] at h_step_16362
  have h_step_18697 : (g : ℝ) + 1 = 10 ^ 4 * ((k : ℝ) + 1) + 1 := by
    rw [hg]
    push_cast
    ring
  have h_step_49971 : S ≤ 405 * (ht a + ht b + ht c) + 400 * auxDef_8140 a b p.1 + 450 := by
    nlinarith [hnn a, hnn b, hnn c, hnn p.1, hnn p.2]
  have h_step_25605 : 0 < (g : ℝ) + 1 := by positivity
  have h_step_7688 : auxDef_8140 a b p.1 - 1 ≤
      (405 * (ht a + ht b + ht c) + 400 * auxDef_8140 a b p.1 + 450) / (10 ^ 4 * ((k : ℝ) + 1) + 1) + M := by
    rw [← h_step_18697]
    calc auxDef_8140 a b p.1 - 1 ≤ S / ((g : ℝ) + 1) + e / finrank ℚ F := h_step_16362
      _ ≤ _ := add_le_add (div_le_div_of_nonneg_right h_step_49971 h_step_25605.le) hed
  have hfin := aux_le_lem_10700 (add_nonneg (add_nonneg (hnn a) (hnn b)) (hnn c)) aux_sym_7333
    (by have := k.cast_nonneg (α := ℝ); linarith) h_step_7688
  rwa [hM, he, hg] at hfin

end AuxNs3019.Integral

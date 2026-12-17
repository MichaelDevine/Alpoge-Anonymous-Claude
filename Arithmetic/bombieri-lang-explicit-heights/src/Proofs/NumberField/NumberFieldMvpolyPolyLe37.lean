import Proofs.NumberField.NumberFieldMvpolyPoly93

noncomputable section
namespace aux_sym_5167.AuxNs409.AuxNs3282
open NumberField Height MvPolynomial Module

namespace AuxNs4884

theorem aux_le_lem_10105 {F : Type} [Field F] (v : AbsoluteValue F ℝ) {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (p : Polynomial F)
    (hp : ∀ k, p.coeff k = 0 ∨
      ∃ (m : ℕ) (aux_sym_6674 : Fin m → Fin r → Fin (auxDef_811 r n + 1))
        (aux_sym_3327 : Fin m → (Fin r → Fin (auxDef_2815 r n + 1)) × Fin (auxDef_2815 r n + 1)), m ≤ auxDef_1875 r n ∧
        (p.coeff k = ((mvpolyMatrixCoeffDef f j (auxDef_2815 r n) (auxDef_811 r n)).submatrix aux_sym_6674 aux_sym_3327).det ∨
          p.coeff k = -((mvpolyMatrixCoeffDef f j (auxDef_2815 r n) (auxDef_811 r n)).submatrix aux_sym_6674 aux_sym_3327).det))
    (x : ℝ) (hx : 0 ≤ x)
    (h_step_19501 : ∀ (m : ℕ) (aux_sym_6674 : Fin m → Fin r → Fin (auxDef_811 r n + 1))
      (aux_sym_3327 : Fin m → (Fin r → Fin (auxDef_2815 r n + 1)) × Fin (auxDef_2815 r n + 1)), m ≤ auxDef_1875 r n →
      v ((mvpolyMatrixCoeffDef f j (auxDef_2815 r n) (auxDef_811 r n)).submatrix aux_sym_6674 aux_sym_3327).det ≤ x) (k : ℕ) :
    v (p.coeff k) ≤ x := by
  rcases hp k with h | ⟨m, aux_sym_6674, aux_sym_3327, hm, h | h⟩
  · rw [h, map_zero]
    exact hx
  · rw [h]
    exact h_step_19501 m aux_sym_6674 aux_sym_3327 hm
  · rw [h, AbsoluteValue.map_neg]
    exact h_step_19501 m aux_sym_6674 aux_sym_3327 hm

theorem aux_le_lem_1312 {r n : ℕ} (hn : 1 ≤ n) : 1 ≤ auxDef_1556 r n := by
  have aux_sym_10077 : 0 < auxDef_1875 r n := by unfold auxDef_1875; positivity
  have heq : 0 < auxDef_7239 n := by unfold auxDef_7239; positivity
  unfold auxDef_1556
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem eq_zero_of_number_field_lem_5 (F : Type) [Field F] [NumberField F] : logHeight ![(1 : F), 1] = 0 := by
  have h : ![(1 : F), 1] = 1 := by
    ext i
    fin_cases i <;> rfl
  rw [h, logHeight_one]

end AuxNs4884

open AuxNs4884 in
theorem aux_lem_19849 : AuxNs4884 := by
  intro h_step_49137 h_step_28045 hCoeff h_step_36959 h_step_49277 hRoot h_step_23787 h_step_17529 h_step_28508 hLog h_step_35514 κ τ F _ _ _ _ _ _ c z n S s hcard hzs hc hD
  set r := Fintype.card {t // t ≠ s} with hr
  let e : Fin r ≃ {t // t ≠ s} := (Fintype.equivFin _).symm
  have h_step_3618 : r + 1 = Fintype.card τ := by
    rw [hr, Fintype.card_subtype_compl (fun t => t = s), Fintype.card_subtype_eq]
    have : 0 < Fintype.card τ := Fintype.card_pos_iff.mpr ⟨s⟩
    omega
  have h_step_8245 : Fintype.card τ ≤ n := by
    rw [Fintype.card_sum] at hcard
    omega
  have hrn : r + 1 ≤ n := by omega
  have hn : 1 ≤ n := by omega
  set f := mvpolyAevalDef_72 c s e S.R
  set a : Fin r → F := fun i => z (e i).1
  obtain ⟨aux_sym_6647, h_step_4656⟩ := h_step_49137 κ τ F c z n S s r e hzs hD
  have aux_sym_8921 := h_step_28045 κ τ F c z n S s r e hD
  set d : ℝ := (finrank ℚ F : ℝ)
  set A : ℝ := (auxDef_1556 r n : ℝ) with hA
  set E : ℕ := auxDef_9623 r n
  have hA1 : 1 ≤ A := by
    rw [hA]
    exact_mod_cast aux_le_lem_1312 hn
  have h_step_50474 := h_step_17529 F κ c hc
  have h_step_40667 : ∀ i : Fin r, logHeight ![a i, 1] ≤ d * Real.log A + E * logHeight c + d * Real.log 2 := by
    intro i
    obtain ⟨p, hp0, hpa, hpc⟩ := h_step_36959 F r n f a i hn aux_sym_8921 aux_sym_6647 h_step_4656
    have aux_sym_5102 := hRoot F p (a i) hp0 hpa
    have hloc := h_step_23787 F (Fin (p.natDegree + 1)) κ (fun k => p.coeff k) c A E hA1
      (fun v _ k => by
        have hB : 1 ≤ max 1 (⨆ k, v (c k)) := le_max_left _ _
        refine aux_le_lem_10105 v f i p hpc _ (by positivity) (fun m aux_sym_6674 aux_sym_3327 hm => ?_) k
        exact (h_step_49277 F v r n f i _ hn hB aux_sym_8921
          (fun i γ => (hCoeff κ τ F c z n S s r e v hcard hD i γ).1) m aux_sym_6674 aux_sym_3327 hm).1)
      (fun v aux_sym_6589 k => by
        have hB : 1 ≤ max 1 (⨆ k, v (c k)) := le_max_left _ _
        have hna : IsNonarchimedean v := AdmissibleAbsValues.isNonarchimedean v aux_sym_6589
        refine aux_le_lem_10105 v f i p hpc _ (by positivity) (fun m aux_sym_6674 aux_sym_3327 hm => ?_) k
        exact (h_step_49277 F v r n f i _ hn hB aux_sym_8921
          (fun i γ => (hCoeff κ τ F c z n S s r e v hcard hD i γ).1) m aux_sym_6674 aux_sym_3327 hm).2 hna
          (fun i γ => (hCoeff κ τ F c z n S s r e v hcard hD i γ).2 hna))
    rw [h_step_50474] at hloc
    linarith
  have hsum : logHeight z ≤ ∑ i : Fin r, logHeight ![a i, 1] := by
    refine (h_step_28508 F τ z s hzs).trans (le_of_eq ?_)
    rw [Fintype.sum_eq_add_sum_subtype_ne _ s, hzs, eq_zero_of_number_field_lem_5, zero_add]
    exact (Equiv.sum_comp e (fun t : {t // t ≠ s} => logHeight ![z t.1, 1])).symm
  have hsum' : logHeight z ≤ r * (d * Real.log A + E * logHeight c + d * Real.log 2) := by
    refine hsum.trans ?_
    refine (Finset.sum_le_sum fun i _ => h_step_40667 i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_step_46586 := hLog r n hn hrn
  obtain ⟨aux_sym_9197, aux_sym_2752⟩ := h_step_35514 n r hn hrn
  set L : ℕ := auxDef_1875 r n * (r * (auxDef_811 r n + 1)) + r * auxDef_2815 r n * auxDef_1875 r n * (2 * n * (n + 1))
  have h_step_50827 : (r : ℝ) * E ≤ auxDef_10462 n := by exact_mod_cast aux_sym_9197
  have h_step_35657 : (r : ℝ) * (L + 1) ≤ auxDef_10462 n := by exact_mod_cast aux_sym_2752
  have h_step_11388 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith
  have aux_sym_6653 : 0 ≤ d := by positivity
  have aux_sym_8602 : 0 ≤ logHeight c := logHeight_nonneg c
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have h1 : d * Real.log A ≤ d * L := mul_le_mul_of_nonneg_left (by rw [hA]; exact h_step_46586) aux_sym_6653
  have h2 : d * Real.log 2 ≤ d * 1 := mul_le_mul_of_nonneg_left h_step_11388 aux_sym_6653
  have h3 : (r : ℝ) * (d * Real.log A) ≤ r * (d * L) := mul_le_mul_of_nonneg_left h1 hr0
  have h4 : (r : ℝ) * (d * Real.log 2) ≤ r * (d * 1) := mul_le_mul_of_nonneg_left h2 hr0
  have h5 : (r : ℝ) * (L + 1) * d ≤ auxDef_10462 n * d := mul_le_mul_of_nonneg_right h_step_35657 aux_sym_6653
  have aux_sym_10106 : (r : ℝ) * E * logHeight c ≤ auxDef_10462 n * logHeight c := mul_le_mul_of_nonneg_right h_step_50827 aux_sym_8602
  nlinarith

end aux_sym_5167.AuxNs409.AuxNs3282

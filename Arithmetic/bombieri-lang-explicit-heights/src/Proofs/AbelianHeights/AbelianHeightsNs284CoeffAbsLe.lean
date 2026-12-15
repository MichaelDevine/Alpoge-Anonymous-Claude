import Proofs.AbelianHeights.AbelianHeightsNs284AbelianHeights194

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs.AbelianHeightsNs284
open NumberField Height MvPolynomial Module

namespace AbelianHeightsNs424

theorem coeff_abs_le_of_finrank_lem {F : Type} [Field F] (v : AbsoluteValue F ℝ) {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (p : Polynomial F)
    (hp : ∀ k, p.coeff k = 0 ∨
      ∃ (m : ℕ) (polynomial_rings_eq_lem_4394 : Fin m → Fin r → Fin (IsSuppCoeffNatDegLePred r n + 1))
        (det_ne_zero_of_lin_indep_lem : Fin m → (Fin r → Fin (abelianHeightsDef_194 r n + 1)) × Fin (abelianHeightsDef_194 r n + 1)), m ≤ coreArithmeticDef_404 r n ∧
        (p.coeff k = ((matrixMvpolyPolyDef_2 f j (abelianHeightsDef_194 r n) (IsSuppCoeffNatDegLePred r n)).submatrix polynomial_rings_eq_lem_4394 det_ne_zero_of_lin_indep_lem).det ∨
          p.coeff k = -((matrixMvpolyPolyDef_2 f j (abelianHeightsDef_194 r n) (IsSuppCoeffNatDegLePred r n)).submatrix polynomial_rings_eq_lem_4394 det_ne_zero_of_lin_indep_lem).det))
    (x : ℝ) (hx : 0 ≤ x)
    (h_step_hyp_22058 : ∀ (m : ℕ) (polynomial_rings_eq_lem_4394 : Fin m → Fin r → Fin (IsSuppCoeffNatDegLePred r n + 1))
      (det_ne_zero_of_lin_indep_lem : Fin m → (Fin r → Fin (abelianHeightsDef_194 r n + 1)) × Fin (abelianHeightsDef_194 r n + 1)), m ≤ coreArithmeticDef_404 r n →
      v ((matrixMvpolyPolyDef_2 f j (abelianHeightsDef_194 r n) (IsSuppCoeffNatDegLePred r n)).submatrix polynomial_rings_eq_lem_4394 det_ne_zero_of_lin_indep_lem).det ≤ x) (k : ℕ) :
    v (p.coeff k) ≤ x := by
  rcases hp k with h | ⟨m, polynomial_rings_eq_lem_4394, det_ne_zero_of_lin_indep_lem, hm, h | h⟩
  · rw [h, map_zero]
    exact hx
  · rw [h]
    exact h_step_hyp_22058 m polynomial_rings_eq_lem_4394 det_ne_zero_of_lin_indep_lem hm
  · rw [h, AbsoluteValue.map_neg]
    exact h_step_hyp_22058 m polynomial_rings_eq_lem_4394 det_ne_zero_of_lin_indep_lem hm

theorem abelian_heights_le_lem_170 {r n : ℕ} (hn : 1 ≤ n) : 1 ≤ abelianHeightsDef_112 r n := by
  have artin_galois_le_lem_3434 : 0 < coreArithmeticDef_404 r n := by unfold coreArithmeticDef_404; positivity
  have heq : 0 < abelianHeightsDef_460 n := by unfold abelianHeightsDef_460; positivity
  unfold abelianHeightsDef_112
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem log_height_eq_zero_lem_10 (F : Type) [Field F] [NumberField F] : logHeight ![(1 : F), 1] = 0 := by
  have h : ![(1 : F), 1] = 1 := by
    ext i
    fin_cases i <;> rfl
  rw [h, logHeight_one]

end AbelianHeightsNs424

open AbelianHeightsNs424 in
theorem abelian_heights_eq_lem_1942 : AbelianHeightsNs424 := by
  intro h_step_hyp_55496 h_step_hyp_31798 hCoeff h_step_hyp_41886 h_step_hyp_55644 hRoot h_step_hyp_26900 h_step_hyp_19804 h_step_hyp_32340 hLog h_step_hyp_40228 κ τ F _ _ _ _ _ _ c z n S s hcard hzs hc hD
  set r := Fintype.card {t // t ≠ s} with hr
  let e : Fin r ≃ {t // t ≠ s} := (Fintype.equivFin _).symm
  have h_eq_hyp_590 : r + 1 = Fintype.card τ := by
    rw [hr, Fintype.card_subtype_compl (fun t => t = s), Fintype.card_subtype_eq]
    have : 0 < Fintype.card τ := Fintype.card_pos_iff.mpr ⟨s⟩
    omega
  have h_ne_zero_hyp_266 : Fintype.card τ ≤ n := by
    rw [Fintype.card_sum] at hcard
    omega
  have hrn : r + 1 ≤ n := by omega
  have hn : 1 ≤ n := by omega
  set f := mvpolyPolyMvpolyDef_296 c s e S.R
  set a : Fin r → F := fun i => z (e i).1
  obtain ⟨witt_subspace_eq_zero_lem_174, h_step_hyp_5298⟩ := h_step_hyp_55496 κ τ F c z n S s r e hzs hD
  have IsPolyCoeffNatDegLePred6 := h_step_hyp_31798 κ τ F c z n S s r e hD
  set d : ℝ := (finrank ℚ F : ℝ)
  set A : ℝ := (abelianHeightsDef_112 r n : ℝ) with hA
  set E : ℕ := mvpolyPolyMatrixDef_98 r n
  have hA1 : 1 ≤ A := by
    rw [hA]
    exact_mod_cast abelian_heights_le_lem_170 hn
  have h_eq_hyp_8834 := h_step_hyp_19804 F κ c hc
  have h_step_hyp_46074 : ∀ i : Fin r, logHeight ![a i, 1] ≤ d * Real.log A + E * logHeight c + d * Real.log 2 := by
    intro i
    obtain ⟨p, hp0, hpa, hpc⟩ := h_step_hyp_41886 F r n f a i hn IsPolyCoeffNatDegLePred6 witt_subspace_eq_zero_lem_174 h_step_hyp_5298
    have witt_subspace_prop_of_mvpoly_poly_lem_138 := hRoot F p (a i) hp0 hpa
    have hloc := h_step_hyp_26900 F (Fin (p.natDegree + 1)) κ (fun k => p.coeff k) c A E hA1
      (fun v _ k => by
        have hB : 1 ≤ max 1 (⨆ k, v (c k)) := le_max_left _ _
        refine coeff_abs_le_of_finrank_lem v f i p hpc _ (by positivity) (fun m polynomial_rings_eq_lem_4394 det_ne_zero_of_lin_indep_lem hm => ?_) k
        exact (h_step_hyp_55644 F v r n f i _ hn hB IsPolyCoeffNatDegLePred6
          (fun i γ => (hCoeff κ τ F c z n S s r e v hcard hD i γ).1) m polynomial_rings_eq_lem_4394 det_ne_zero_of_lin_indep_lem hm).1)
      (fun v core_arithmetic_eq_lem_15176 k => by
        have hB : 1 ≤ max 1 (⨆ k, v (c k)) := le_max_left _ _
        have hna : IsNonarchimedean v := AdmissibleAbsValues.isNonarchimedean v core_arithmetic_eq_lem_15176
        refine coeff_abs_le_of_finrank_lem v f i p hpc _ (by positivity) (fun m polynomial_rings_eq_lem_4394 det_ne_zero_of_lin_indep_lem hm => ?_) k
        exact (h_step_hyp_55644 F v r n f i _ hn hB IsPolyCoeffNatDegLePred6
          (fun i γ => (hCoeff κ τ F c z n S s r e v hcard hD i γ).1) m polynomial_rings_eq_lem_4394 det_ne_zero_of_lin_indep_lem hm).2 hna
          (fun i γ => (hCoeff κ τ F c z n S s r e v hcard hD i γ).2 hna))
    rw [h_eq_hyp_8834] at hloc
    linarith
  have hsum : logHeight z ≤ ∑ i : Fin r, logHeight ![a i, 1] := by
    refine (h_step_hyp_32340 F τ z s hzs).trans (le_of_eq ?_)
    rw [Fintype.sum_eq_add_sum_subtype_ne _ s, hzs, log_height_eq_zero_lem_10, zero_add]
    exact (Equiv.sum_comp e (fun t : {t // t ≠ s} => logHeight ![z t.1, 1])).symm
  have hsum' : logHeight z ≤ r * (d * Real.log A + E * logHeight c + d * Real.log 2) := by
    refine hsum.trans ?_
    refine (Finset.sum_le_sum fun i _ => h_step_hyp_46074 i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_log_le_hyp_1004 := hLog r n hn hrn
  obtain ⟨val_fld_5610, val_fld_1540⟩ := h_step_hyp_40228 n r hn hrn
  set L : ℕ := coreArithmeticDef_404 r n * (r * (IsSuppCoeffNatDegLePred r n + 1)) + r * abelianHeightsDef_194 r n * coreArithmeticDef_404 r n * (2 * n * (n + 1))
  have h_le_hyp_14062 : (r : ℝ) * E ≤ abelianHeightsDef_638 n := by exact_mod_cast val_fld_5610
  have h_le_hyp_9992 : (r : ℝ) * (L + 1) ≤ abelianHeightsDef_638 n := by exact_mod_cast val_fld_1540
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith
  have core_arithmetic_exists_lem_828 : 0 ≤ d := by positivity
  have infPlaceFinPlaceDiscrDef : 0 ≤ logHeight c := logHeight_nonneg c
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have h1 : d * Real.log A ≤ d * L := mul_le_mul_of_nonneg_left (by rw [hA]; exact h_log_le_hyp_1004) core_arithmetic_exists_lem_828
  have h2 : d * Real.log 2 ≤ d * 1 := mul_le_mul_of_nonneg_left h_log_eq_hyp_6 core_arithmetic_exists_lem_828
  have h3 : (r : ℝ) * (d * Real.log A) ≤ r * (d * L) := mul_le_mul_of_nonneg_left h1 hr0
  have h4 : (r : ℝ) * (d * Real.log 2) ≤ r * (d * 1) := mul_le_mul_of_nonneg_left h2 hr0
  have h5 : (r : ℝ) * (L + 1) * d ≤ abelianHeightsDef_638 n * d := mul_le_mul_of_nonneg_right h_le_hyp_9992 core_arithmetic_exists_lem_828
  have core_arithmetic_eq_lem_23628 : (r : ℝ) * E * logHeight c ≤ abelianHeightsDef_638 n * logHeight c := mul_le_mul_of_nonneg_right h_le_hyp_14062 infPlaceFinPlaceDiscrDef
  nlinarith

end Arithmetic2.AbelianHeightsStateNs.AbelianHeightsNs284

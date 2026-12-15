import Mathlib
import Proofs.AbelianHeights.XMvpolyPolyStruct20

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.X.PolynomialRingsNs1890

open MvPolynomial AbelianHeightsNs446.G AbelianHeightsNs446.E

lemma polynomial_rings_lt_lem_194 (z : ℕ) (w : Fin 10) (h : w.val + 1 = z) : IsPolynomialRingsLtPred94 z = IsPolynomialRingsLePred w := by
  apply Finset.ext; intro i
  simp only [IsPolynomialRingsLtPred94, IsPolynomialRingsLePred, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega

lemma polynomial_rings_lt_lem_206 {MvpolyPolyStruct378 : Type} [Field MvpolyPolyStruct378] (η : Fin 10 → MvpolyPolyStruct378) (w : Fin 10) (c : Fin 10 → ℕ)
    (j : Fin 10) :
    aeval η (IsMvpolyPolyLtPred6 w c j) = if j < w then η j - (c j : MvpolyPolyStruct378) * η w else η j := by
  unfold IsMvpolyPolyLtPred6
  split_ifs <;> simp

lemma sum_mem_lem_1870 {MvpolyPolyStruct378 : Type} [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (d0 : Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378) (s : Finset (Fin 10))
    (a : Fin 10 → MvpolyPolyStruct378) (d : Fin 10 → Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378) (x : MvpolyPolyStruct378) :
    (d0 + ∑ i ∈ s, a i • d i) x = d0 x + ∑ i ∈ s, a i * d i x := by
  classical
  rw [Derivation.add_apply]
  congr 1
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih, Derivation.smul_apply,
      smul_eq_mul]

end AbelianHeightsNs446.X.PolynomialRingsNs1890

namespace AbelianHeightsNs446.X

open MvPolynomial AbelianHeightsNs446.G AbelianHeightsNs446.E

theorem polynomial_rings_eq_lem_4790 (h_step_hyp_62540 : IsMvpolyPolyTotDegExistsPred6) (h1b : IsMvpolyPolyTotDegLePred10) (h_step_hyp_21606 : MvpolyPolyStruct382) : AbelianHeightsStruct152 := by
  intro F _ _ z δ ξ m MvpolyPolyStruct378 _ _ η hG w hw l d hd hex MatrixLinearNs996 h_ne_zero_hyp_400 IsPolyCoeffNatDegLePred6
  classical
  have finrank_le_lem_260 := PolynomialRingsNs1890.polynomial_rings_lt_lem_194 z w hw
  have val_fld_4070 : MatrixLinearNs996 ≠ 0 := by
    rintro rfl; simp at IsPolyCoeffNatDegLePred6
  have hpre : d w l ≠ 0 ∨ ∃ i, i < w ∧ d i l ≠ 0 := by
    obtain ⟨i, hi, artin_galois_eq_lem_4524⟩ := hex
    by_cases h_step_hyp_7348 : i = w
    · left; rw [← h_step_hyp_7348]; exact artin_galois_eq_lem_4524
    · right
      refine ⟨i, ?_, artin_galois_eq_lem_4524⟩
      rcases lt_or_gt_of_ne h_step_hyp_7348 with h | h
      · exact h
      · exfalso; rw [Fin.lt_def] at h; omega
  obtain ⟨c, hcb, hc0, coeff_ne_zero_of_val_lem, hlead⟩ :=
    h_step_hyp_62540 10 w MatrixLinearNs996 val_fld_4070 (finrank_le_lem_260 ▸ h_ne_zero_hyp_400) MvpolyPolyStruct378 (d w l) (fun i => d i l) hpre
  refine ⟨c, hcb, hc0, ⟨hlead, ?_⟩, ?_⟩
  · rw [(h1b 10 w c (MatrixLinearNs996.totalDegree + 1) hcb MatrixLinearNs996).1]; exact IsPolyCoeffNatDegLePred6
  intro d' hd'
  set s : Finset (Fin 10) := Finset.univ.filter (fun i => i < w) with hs
  set D : Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378 := d w + ∑ i ∈ s, (c i : MvpolyPolyStruct378) • d i with hD
  have hwz : w.val < z := by omega
  have h_step_hyp_42052 : d' (η w) = 1 := by
    have := hd' w hwz
    dsimp only at this
    rw [PolynomialRingsNs1890.polynomial_rings_lt_lem_206, if_neg (lt_irrefl w), if_pos rfl] at this
    exact this
  have h_step_hyp_48690 : ∀ j : Fin 10, j.val < z → d' (η j) = D (η j) := by
    intro j hj
    rw [hD, PolynomialRingsNs1890.sum_mem_lem_1870]
    by_cases h_step_hyp_29518 : j = w
    · subst h_step_hyp_29518
      rw [h_step_hyp_42052, hd j hj j hj, if_pos rfl]
      rw [Finset.sum_eq_zero]
      · simp
      intro i hi
      rw [hs, Finset.mem_filter] at hi
      rw [hd i (by rw [Fin.lt_def] at hi; omega) j hj, if_neg (ne_of_gt hi.2), mul_zero]
    · have h_lt_hyp_788 : j < w := by
        rcases lt_or_gt_of_ne h_step_hyp_29518 with h | h
        · exact h
        · exfalso; rw [Fin.lt_def] at h; omega
      have h1 := hd' j hj
      dsimp only at h1
      rw [PolynomialRingsNs1890.polynomial_rings_lt_lem_206, if_pos h_lt_hyp_788, if_neg h_step_hyp_29518, map_sub, Derivation.leibniz,
        h_step_hyp_42052, smul_eq_mul, mul_one] at h1
      have hcj : d' ((c j : MvpolyPolyStruct378)) = 0 := by
        have : ((c j : MvpolyPolyStruct378)) = algebraMap ℚ MvpolyPolyStruct378 (c j : ℚ) := by simp
        rw [this, Derivation.map_algebraMap]
      rw [hcj, smul_zero, add_zero, sub_eq_zero] at h1
      rw [h1, hd w hwz j hj, if_neg h_step_hyp_29518, zero_add]
      rw [Finset.sum_eq_single j]
      · rw [hd j hj j hj, if_pos rfl, mul_one]
      · intro i hi hij
        rw [hs, Finset.mem_filter] at hi
        rw [hd i (by rw [Fin.lt_def] at hi; omega) j hj, if_neg (Ne.symm hij), mul_zero]
      · intro hj'; exfalso; apply hj'; rw [hs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h_lt_hyp_788⟩
  have hE : TorusFourierNs6 z η (d w + (d' - D)) w := by
    intro j hj
    rw [Derivation.add_apply, Derivation.sub_apply, h_step_hyp_48690 j hj, sub_self, add_zero]
    exact hd w hwz j hj
  obtain ⟨d0, _, huniq⟩ := h_step_hyp_21606 F MvpolyPolyStruct378 z δ ξ m η hG w hwz
  have e1 := huniq _ hE
  have e2 := huniq _ (hd w hwz)
  have h_le_hyp_12744 : d' = D := by
    have : d w + (d' - D) = d w := e1.trans e2.symm
    have h0 : d' - D = 0 := by
      have := congrArg (fun e => e - d w) this
      simpa using this
    exact sub_eq_zero.mp h0
  rw [h_le_hyp_12744, hD, PolynomialRingsNs1890.sum_mem_lem_1870]
  convert coeff_ne_zero_of_val_lem using 2
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

end AbelianHeightsNs446.X

import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearIff

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical

namespace CoreArithmeticNs2306

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

theorem core_arithmetic_eventually_lem_10 (hR : ArtinGaloisStruct480) (X : Frame k F) (P : Place k F) : X.tensor_liouville_le_lem_2 P 0 = 0 := by
  have h := (hR k F X P 0 0 0).1
  simpa using h

theorem core_arithmetic_eq_lem_18434 (hP : ArtinGaloisStruct334) {a : Derivation ℤ F F} {D : Finset (Place k F)} {N : ℕ}
    (h : CoreArithmeticNs524 a D (fun P => P.polynomial_rings_exists_lem_18) N) (y : Place k F) :
    CoreArithmeticNs524 a (insert y D) (fun P => P.polynomial_rings_exists_lem_18) (N + 1) := by
  refine ⟨fun P h_step_hyp_36616 => ⟨P.matrix_linear_exists_lem_1188 hP, ?_⟩, fun P h_step_hyp_36616 => h.2 P fun hm => h_step_hyp_36616 (Finset.mem_insert_of_mem hm)⟩
  by_cases hD : P ∈ D
  · exact P.sum_mem_lem_1812 (by push_cast; omega) (h.1 P hD).2
  · exact P.sum_mem_lem_1812 (by push_cast; omega) (h.2 P hD)

end CoreArithmeticNs2306

theorem core_arithmetic_eq_lem_16934 : IsMatrixLinearEqPred382 := by
  intro hL h_step_hyp_30316 h_step_hyp_39332 h_eq_hyp_2228 h_step_hyp_6654 k F _ _ _ _ X d a y c hlift matrix_linear_exists_of_surj_lem
  obtain ⟨⟨D, N, h_step_hyp_60060⟩, -⟩ := h_eq_hyp_2228 k F X d a hlift
  have h_ne_zero_hyp_1314 := hL.val_fld_3306
  have hM := hL.val_eq_lem_308
  have hA := hL.artinGaloisDef_482
  have hDz : ∀ P : Place k F, X.D P.polynomial_rings_exists_lem_18 ≠ 0 ∧ X.K P = -(P.nat_deg_exists_lem (X.D P.polynomial_rings_exists_lem_18)) := fun P =>
    X.matrix_linear_ne_zero_lem_864 hL.val_fld_270 hL.val_fld_2444 hL.val_fld_2134 hL.val_fld_2682 P (P.matrix_linear_exists_lem_1188 h_ne_zero_hyp_1314)
  have h_step_hyp_36616 := CoreArithmeticNs2306.core_arithmetic_eq_lem_18434 h_ne_zero_hyp_1314 h_step_hyp_60060 y
  let u : Place k F → F := fun P => if P = y then algebraMap k F c * P.polynomial_rings_exists_lem_18⁻¹ else 0
  let h : Place k F → F := fun P => (u P - a P.polynomial_rings_exists_lem_18) / X.D P.polynomial_rings_exists_lem_18
  have h_sum_hyp_218 := (hL.core_arithmetic_eq_lem_1738 k F X (-X.K) (insert y D) h).2 ?_
  swap
  · intro q hq
    have norm_le_lem_540 : q ∈ X.R 2 0 := by
      have he : (1 : ℤ) • X.K + -(-X.K) = (2 : ℤ) • X.K + 0 := by
        rw [neg_neg, one_smul, two_smul, add_zero]
      unfold Frame.R at hq ⊢
      rwa [he] at hq
    have hsplit : ∀ P, X.tensor_liouville_le_lem_2 P (h P * q) =
        X.tensor_liouville_le_lem_2 P (u P * q / X.D P.polynomial_rings_exists_lem_18) - X.tensor_liouville_le_lem_2 P (q * a P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) := by
      intro P
      have e : h P * q = u P * q / X.D P.polynomial_rings_exists_lem_18 + algebraMap k F (-1) * (q * a P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) := by
        simp only [h, map_neg, map_one]
        ring
      rw [e, (hL.val_fld_5768 k F X P _ _ 0).1, (hL.val_fld_5768 k F X P _ 0 (-1)).2]
      ring
    rw [Finset.sum_congr rfl (fun P _ => hsplit P), Finset.sum_sub_distrib]
    have h1 : ∑ P ∈ insert y D, X.tensor_liouville_le_lem_2 P (u P * q / X.D P.polynomial_rings_exists_lem_18) = c * coeff_eq_lem_6 X 2 y.polynomial_rings_exists_lem_18 y 0 q := by
      rw [Finset.sum_eq_single_of_mem y (Finset.mem_insert_self y D)]
      · simp only [u, ↓reduceIte]
        rw [show algebraMap k F c * y.polynomial_rings_exists_lem_18⁻¹ * q / X.D y.polynomial_rings_exists_lem_18 =
            algebraMap k F c * (y.polynomial_rings_exists_lem_18⁻¹ * q / X.D y.polynomial_rings_exists_lem_18) by ring,
          (hL.val_fld_5768 k F X y _ 0 c).2]
        congr 1
        unfold Frame.tensor_liouville_le_lem_2 coeff_eq_lem_6
        rw [show y.polynomial_rings_exists_lem_18⁻¹ * q / X.D y.polynomial_rings_exists_lem_18 / X.D y.polynomial_rings_exists_lem_18 =
            y.polynomial_rings_exists_lem_18 ^ (-1 : ℤ) * (q / X.D y.polynomial_rings_exists_lem_18 ^ (2 : ℤ)) by rw [zpow_neg_one, zpow_two]; ring,
          (h_step_hyp_30316 k F X y y.polynomial_rings_exists_lem_18 (y.matrix_linear_exists_lem_1188 h_ne_zero_hyp_1314)).2.2.1]
        norm_num
      · intro P _ h_step_hyp_38010
        simp only [u, h_step_hyp_38010, ↓reduceIte, zero_mul, zero_div]
        exact CoreArithmeticNs2306.core_arithmetic_eventually_lem_10 hL.val_fld_5768 X P
    have h2 : ∑ P ∈ insert y D, X.tensor_liouville_le_lem_2 P (q * a P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) = sumDef_80 X a q := by
      rw [h_step_hyp_6654 k F X d a (insert y D) (fun P => P.polynomial_rings_exists_lem_18) (N + 1) hlift h_step_hyp_36616 q norm_le_lem_540]
      refine Finset.sum_congr rfl fun P _ => ?_
      unfold Frame.tensor_liouville_le_lem_2
      congr 1
      ring
    rw [h1, h2, matrix_linear_exists_of_surj_lem q norm_le_lem_540, sub_self]
  obtain ⟨f, artin_galois_exists_lem_314, hfN⟩ := h_sum_hyp_218
  have core_arithmetic_eq_lem_7230 : ∀ P : Place k F, P.suppSumProdDef 0 (a P.polynomial_rings_exists_lem_18 + f * X.D P.polynomial_rings_exists_lem_18 - u P) := by
    intro P
    obtain ⟨hD0, hK⟩ := hDz P
    have hfh : P.suppSumProdDef (X.K P) (f - h P) := by
      by_cases hP : P ∈ insert y D
      · simpa [Finsupp.neg_apply] using artin_galois_exists_lem_314 P hP
      · have hf := hfN P hP
        simp only [Finsupp.neg_apply, neg_neg] at hf
        have h_step_hyp_38010 : P ≠ y := fun e => hP (e ▸ Finset.mem_insert_self y D)
        have ha : P.suppSumProdDef 0 (a P.polynomial_rings_exists_lem_18) := h_step_hyp_60060.2 P fun e => hP (Finset.mem_insert_of_mem e)
        have hi : P.suppSumProdDef (X.K P) (X.D P.polynomial_rings_exists_lem_18)⁻¹ := Or.inr (by rw [P.artin_galois_eq_lem_9850 hM hD0, hK])
        have hh : P.suppSumProdDef (X.K P) (h P) := by
          have e : h P = -a P.polynomial_rings_exists_lem_18 * (X.D P.polynomial_rings_exists_lem_18)⁻¹ := by
            simp only [h, u, h_step_hyp_38010, ↓reduceIte]
            ring
          rw [e]
          simpa using P.matrix_linear_le_lem_176 hM (P.matrix_linear_eq_lem_9004 hM ha) hi
        exact P.matrix_linear_eq_lem_4472 hM hA hf hh
    have e : a P.polynomial_rings_exists_lem_18 + f * X.D P.polynomial_rings_exists_lem_18 - u P = (f - h P) * X.D P.polynomial_rings_exists_lem_18 := by
      simp only [h]
      rw [sub_mul, div_mul_cancel₀ _ hD0]
      ring
    rw [e]
    have hm := P.matrix_linear_le_lem_176 hM hfh (show P.suppSumProdDef (P.nat_deg_exists_lem (X.D P.polynomial_rings_exists_lem_18)) (X.D P.polynomial_rings_exists_lem_18) from Or.inr le_rfl)
    rw [hK] at hm
    simpa using hm
  have core_arithmetic_eq_lem_15176 := ((h_step_hyp_39332 k F X).2.1 f)
  refine ⟨a + mvpoly_poly_val_exists_lem X f, fun c' => ?_, ?_, fun P h_step_hyp_38010 => ?_⟩
  · rw [Derivation.add_apply, hlift c', core_arithmetic_eq_lem_15176.1 c']
    simp
  · have e : (a + mvpoly_poly_val_exists_lem X f) y.polynomial_rings_exists_lem_18 - c • y.polynomial_rings_exists_lem_18⁻¹ = a y.polynomial_rings_exists_lem_18 + f * X.D y.polynomial_rings_exists_lem_18 - u y := by
      rw [Derivation.add_apply, core_arithmetic_eq_lem_15176.2, Algebra.smul_def]
      simp [u]
    rw [e]
    exact core_arithmetic_eq_lem_7230 y
  · have e : (a + mvpoly_poly_val_exists_lem X f) P.polynomial_rings_exists_lem_18 = a P.polynomial_rings_exists_lem_18 + f * X.D P.polynomial_rings_exists_lem_18 - u P := by
      rw [Derivation.add_apply, core_arithmetic_eq_lem_15176.2]
      simp [u, h_step_hyp_38010]
    rw [e]
    exact core_arithmetic_eq_lem_7230 P

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset IntermediateField
open scoped NNReal Classical

namespace ArtinGaloisNs348

theorem log_le_lem_870 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) (h : matrixLinearDef_900 y ≤ matrixLinearDef_900 x) : x ≤ y := by
  simp only [matrixLinearDef_900, neg_le_neg_iff] at h
  exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast hx) (by exact_mod_cast hy)).1 h

end ArtinGaloisNs348

theorem artin_galois_mem_lem_912 : IsMatrixLinearEqPred1888 := by
  intro hC hA hK L Ω _ _ _ t hb N b d core_arithmetic_eq_lem_3242 h_finrank_le_hyp_120 w hw h_log_height_eq_hyp_10
  have hN : ∀ c ∈ N.1, d c ∈ N.1 :=
    ((hK L Ω t hb N).2 d (Or.inr core_arithmetic_eq_lem_3242) fun c => ⟨0, by rw [h_finrank_le_hyp_120 c, map_zero]⟩).1
  obtain ⟨h_mem_hyp_2010, π, -, -, h_mem_hyp_2274, -, h_step_hyp_30932⟩ := (hA.mean L Ω t hb).card_le_lem_860 N
  have hu : 0 < b.tensor_liouville_prop_lem_2 N := ((hA.mean L Ω t hb).deriv_norm_eventually_lem N b).1
  have h_eq_hyp_1834 : t ∈ N.1 := N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  have hs : ∀ (c : L) (x : N.1), ((c • x : N.1) : Ω) = algebraMap L Ω c * x := fun c x => by
    rw [← Algebra.smul_def]; rfl
  let D : Derivation L N.1 N.1 := Derivation.mk' ⟨⟨fun a => ⟨d a, hN a a.2⟩, fun a a' =>
    Subtype.ext (map_add d (a : Ω) a')⟩, fun c a => Subtype.ext (by
      change d ((c • a : N.1) : Ω) = ((c • (⟨d a, hN a a.2⟩ : N.1) : N.1) : Ω)
      rw [hs, hs, d.leibniz, h_finrank_le_hyp_120, smul_zero, add_zero, smul_eq_mul])⟩ fun a a' => Subtype.ext (by
      change d ((a : Ω) * a') = (a : Ω) * d a' + (a' : Ω) * d a
      rw [d.leibniz, smul_eq_mul, smul_eq_mul])
  let X : Frame L N.1 := ⟨⟨t, h_eq_hyp_1834⟩, D, Subtype.ext core_arithmetic_eq_lem_3242⟩
  have h_step_hyp_43102 : ∀ a : N.1, ((X.D a : N.1) : Ω) = d a := fun a => rfl
  obtain ⟨P, hP⟩ : ∃ P, π b = P := ⟨_, rfl⟩
  let w' : N.1 := ⟨w, hw⟩
  have h_step_hyp_30152 : P.nat_deg_exists_lem w' = 1 := by
    have h1 := h_mem_hyp_2274 b w'
    rw [hP] at h1
    rw [show ((w' : N.1) : Ω) = w from rfl, h_log_height_eq_hyp_10] at h1
    have h2 : ((P.nat_deg_exists_lem w' : ℝ) - 1) * b.tensor_liouville_prop_lem_2 N = 0 := by linarith
    have h3 := (mul_eq_zero.1 h2).resolve_right hu.ne'
    exact_mod_cast (sub_eq_zero.1 h3)
  obtain ⟨h_le_hyp_5042, hKP⟩ := X.matrix_linear_ne_zero_lem_864 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 hC.val_fld_2682 P h_step_hyp_30152
  have h_ne_zero_hyp_1000 : d w ≠ 0 := fun h => h_le_hyp_5042 (Subtype.ext (by rw [h_step_hyp_43102]; exact h))
  have hpos : ∀ x : Ω, x ≠ 0 → 0 < b.1 x := fun x hx => pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hx)
  refine ⟨h_ne_zero_hyp_1000, ?_, ?_⟩
  · have h1 := h_mem_hyp_2274 b (X.D w')
    have h2 := h_step_hyp_30932 X rfl b
    rw [hP] at h1 h2
    rw [h_step_hyp_43102] at h1
    rw [h1, abelianHeightsDef_12, ← h2, hKP]
    push_cast; ring
  · intro c hc hc1
    by_cases hc0 : c = 0
    · rw [hc0, map_zero, map_zero]; exact zero_le
    let c' : N.1 := ⟨c, hc⟩
    have hnc : ∀ c0 : L, w' ≠ algebraMap L N.1 c0 := by
      intro c0 h
      by_cases h0 : c0 = 0
      · rw [h, h0, map_zero, P.artin_galois_eq_zero_lem_4] at h_step_hyp_30152
        exact absurd h_step_hyp_30152 (by norm_num)
      · rw [h, hC.val_fld_270 L N.1 P c0 h0] at h_step_hyp_30152
        exact absurd h_step_hyp_30152 (by norm_num)
    obtain ⟨PolynomialRingsNs1498, h_le_hyp_2874⟩ := hC.val_fld_2444 L N.1 w' hnc
    have hX := DFunLike.congr_fun (hC.val_fld_2134 L N.1 PolynomialRingsNs1498 X.D w' h_le_hyp_2874) c'
    rw [Derivation.smul_apply, smul_eq_mul] at hX
    have h_poly_hyp_90 : c' ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
    have IsSumExistsPred28 : P.suppSumProdDef 0 c' := by
      have h1 := h_mem_hyp_2274 b c'
      rw [hP] at h1
      have h2 : matrixLinearDef_900 1 ≤ matrixLinearDef_900 (b.1 c) := log_sum_prod_ne_zero_lem (hpos c hc0) hc1
      rw [matrix_linear_eq_zero_lem_146] at h2
      change matrixLinearDef_900 (b.1 c) = _ at h1
      rw [h1] at h2
      refine Or.inr ?_
      have : (0 : ℝ) ≤ P.nat_deg_exists_lem c' := by
        by_contra h; nlinarith [not_le.1 h]
      exact_mod_cast this
    have hmem : PolynomialRingsNs1498 c' ∈ P.R := by
      have := (hC.val_fld_568 L N.1 P w' (PolynomialRingsNs1498.restrictScalars ℤ) 0 h_step_hyp_30152 fun c0 => by
        change PolynomialRingsNs1498 (algebraMap L N.1 c0) = _
        rw [PolynomialRingsNs1498.map_algebraMap, Derivation.zero_apply, map_zero]).1
      refine this.2 ?_ c' ((hC.val_fld_892 L N.1 P c').2 IsSumExistsPred28)
      change PolynomialRingsNs1498 w' ∈ P.R
      rw [h_le_hyp_2874]; exact P.R.one_mem
    by_cases hz : PolynomialRingsNs1498 c' = 0
    · rw [hz, mul_zero] at hX
      have : d c = 0 := by rw [← h_step_hyp_43102 c']; exact congrArg Subtype.val hX
      rw [this, map_zero]; exact zero_le
    have h_finrank_le_hyp_112 := (hC.val_fld_892 L N.1 P (PolynomialRingsNs1498 c')).1 hmem
    rw [P.matrix_linear_iff_lem_570 hz] at h_finrank_le_hyp_112
    have h_eq_hyp_8946 : X.D c' ≠ 0 := by rw [hX]; exact mul_ne_zero h_le_hyp_5042 hz
    have hdc : d c ≠ 0 := fun h => h_eq_hyp_8946 (Subtype.ext (by rw [h_step_hyp_43102]; exact h))
    apply ArtinGaloisNs348.log_le_lem_870 (hpos _ hdc) (hpos _ h_ne_zero_hyp_1000)
    have h1 := h_mem_hyp_2274 b (X.D c')
    have h2 := h_mem_hyp_2274 b (X.D w')
    rw [hP] at h1 h2
    rw [h_step_hyp_43102] at h1 h2
    rw [h1, h2, hX, hC.val_eq_lem_308 L N.1 P _ _ h_le_hyp_5042 hz]
    push_cast
    have h3 : (0 : ℝ) ≤ (P.nat_deg_exists_lem (PolynomialRingsNs1498 c') : ℝ) := by exact_mod_cast h_finrank_le_hyp_112
    nlinarith

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

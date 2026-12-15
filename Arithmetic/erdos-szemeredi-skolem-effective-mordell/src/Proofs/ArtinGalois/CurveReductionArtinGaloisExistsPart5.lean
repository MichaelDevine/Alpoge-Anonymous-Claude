module
public import Proofs.ArtinGalois.CurveReductionMatrixLinearExpansion

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial

namespace MatrixLinearNs112

variable {k L coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]
  {R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380}
variable [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380]

open Classical in
theorem ArtinGaloisNs1984.artin_galois_exists_lem_602 {t : L} (ht : R.ArtinGaloisNs1984 t) (hg : genus k L = genus coreArithmeticDef_352 MatrixLinearNs380)
    {P : CoreArithmeticNs226 k L} {Q : CoreArithmeticNs226 coreArithmeticDef_352 MatrixLinearNs380} (hP : P.1 t ≤ 1) (hQ : Q.1 (R.combinatoricsGraphDef_30 t) ≤ 1) :
    ∃ a ∈ artinGaloisDef_962 k t, a ∈ R.W ∧ P.1 a < 1 ∧ R.combinatoricsGraphDef_30 a ≠ 0 ∧
      Q.nat_deg_exists_lem (R.combinatoricsGraphDef_30 a) = if R.MatrixLinearExpansionNs t P Q then 1 else 0 := by
  have h_step_hyp_30354 : t ∈ R.W := ht.mem
  have h_step_hyp_33672 : t ∈ artinGaloisDef_962 k t := artin_galois_le_lem_1960.2 fun _ h => h
  by_cases core_arithmetic_eq_lem_15176 : P.ev t ∈ R.matrixLinearDef_1540
  · obtain ⟨Q', hQ'⟩ := ht.polynomial_rings_prop_of_mvpoly_poly_lem_470 hg hP core_arithmetic_eq_lem_15176
    have polynomial_rings_eq_lem_496 : R.combinatoricsGraphDef_30 t ≠ 0 := fun e => ht.transcendental (by rw [e]; exact isAlgebraic_zero)
    obtain ⟨m₀, hm⟩ := artin_galois_exists_lem_156 ht.transcendental hQ'.prop_fld_878
    obtain ⟨b, h_mem_hyp_1196, h_step_hyp_9938, h_mem_hyp_728, h_le_hyp_6578⟩ := hm m₀ le_rfl {Q}
    have h_mem_hyp_1880 : b ∈ artinGaloisDef_962 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 t) := ((artin_galois_iff_lem_774 polynomial_rings_eq_lem_496 m₀).1 h_mem_hyp_1196).1
    obtain ⟨f, h_mem_hyp_2492, h_mem_hyp_3396, hfb⟩ := ht.artin_galois_exists_lem_258 hg h_mem_hyp_1880
    have hPf : P.1 f ≤ 1 := artin_galois_le_lem_1960.1 h_mem_hyp_2492 P hP
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : P.ev f ∈ R.matrixLinearDef_1540 := ht.matrix_linear_mem_of_coeff_lem h_mem_hyp_2492 h_mem_hyp_3396 hP core_arithmetic_eq_lem_15176
    have h_step_hyp_42952 : algebraMap k L (P.ev f) ∈ R.W := ValuationSubring.mem_comap.1 matrix_linear_eq_of_mvpoly_poly_lem_12
    have h_val_lt_hyp_30 : Q'.1 b < 1 := (Q'.val_lt_lem_2 h_step_hyp_9938).1 (by rw [h_mem_hyp_728]; exact one_pos)
    have hres : R.combinatoricsGraphDef_30 (f - algebraMap k L (P.ev f)) = b := by
      rw [artin_galois_eq_lem_4492 h_mem_hyp_3396 h_step_hyp_42952, artin_galois_eq_lem_10354, ← hQ'.prop_fld_912 f h_mem_hyp_2492 h_mem_hyp_3396, hfb,
        (Q'.artin_galois_iff_lem_356 h_val_lt_hyp_30.le).2 h_val_lt_hyp_30, map_zero, sub_zero]
    refine ⟨f - algebraMap k L (P.ev f), sub_mem h_mem_hyp_2492 (Subalgebra.algebraMap_mem _ _), sub_mem h_mem_hyp_3396 h_step_hyp_42952,
      P.schemes_curves_le_lem_178 hPf, by rw [hres]; exact h_step_hyp_9938, ?_⟩
    rw [hres]
    by_cases h_step_hyp_2524 : Q = Q'
    · subst h_step_hyp_2524
      rw [ite_eq_left hQ', h_mem_hyp_728]
    · have hn : ¬R.MatrixLinearExpansionNs t P Q := fun h => h_step_hyp_2524 (ht.artin_galois_eq_lem_6562 hg h hQ')
      rw [ite_eq_right hn, h_le_hyp_6578 Q (Finset.mem_singleton_self _) h_step_hyp_2524, Finsupp.smul_apply,
        artin_galois_iff_lem_302.2 hQ, smul_zero, neg_zero]
  · have hc0 : P.ev t ≠ 0 := fun e => core_arithmetic_eq_lem_15176 (e ▸ zero_mem _)
    have h_step_hyp_42952 : algebraMap k L (P.ev t) ∉ R.W := fun h => core_arithmetic_eq_lem_15176 (ValuationSubring.mem_comap.2 h)
    have h_val_hyp_50 : R.artinGaloisDef_2 (algebraMap k L (P.ev t)⁻¹) < 1 := by
      rw [map_inv₀]
      exact (R.artinGaloisDef_2.one_lt_val_iff ((_root_.map_ne_zero _).2 hc0)).1
        (not_le.1 fun h => h_step_hyp_42952 (val_iff_lem_396.2 h))
    have h_step_hyp_24754 : algebraMap k L (P.ev t)⁻¹ ∈ R.W := val_iff_lem_396.2 h_val_hyp_50.le
    have h_step_hyp_38020 : algebraMap k L (P.ev t)⁻¹ * t ∈ R.W := mul_mem h_step_hyp_24754 h_step_hyp_30354
    have mvpoly_poly_tot_deg_le_lem_206 : R.combinatoricsGraphDef_30 (algebraMap k L (P.ev t)⁻¹ * t) = 0 := by
      rw [val_iff_lem_16 h_step_hyp_38020, map_mul]
      exact mul_lt_one_of_lt_of_le h_val_hyp_50 (val_iff_lem_396.1 h_step_hyp_30354)
    have hres : R.combinatoricsGraphDef_30 (1 - algebraMap k L (P.ev t)⁻¹ * t) = 1 := by
      rw [artin_galois_eq_lem_4492 (one_mem _) h_step_hyp_38020, mvpoly_poly_tot_deg_le_lem_206, val_le_lem_132, sub_zero]
    have ha : 1 - algebraMap k L (P.ev t)⁻¹ * t =
        -(algebraMap k L (P.ev t)⁻¹ * (t - algebraMap k L (P.ev t))) := by
      rw [mul_sub, ← map_mul, inv_mul_cancel₀ hc0, map_one]
      ring
    refine ⟨1 - algebraMap k L (P.ev t)⁻¹ * t,
      sub_mem (one_mem _) (mul_mem (Subalgebra.algebraMap_mem _ _) h_step_hyp_33672),
      sub_mem (one_mem _) h_step_hyp_38020, ?_, by rw [hres]; exact one_ne_zero, ?_⟩
    · rw [ha, Valuation.map_neg, map_mul, P.2.2 _ (inv_ne_zero hc0), one_mul]
      exact P.schemes_curves_le_lem_178 hP
    · rw [ite_eq_right fun h => core_arithmetic_eq_lem_15176 h.matrix_linear_mem_of_coeff_lem, hres]
      simp [CoreArithmeticNs226.nat_deg_exists_lem]

theorem ArtinGaloisNs20.artin_galois_le_lem_824 (h : R.ArtinGaloisNs20) : ∃ sp : CoreArithmeticNs226 k L → CoreArithmeticNs226 coreArithmeticDef_352 MatrixLinearNs380, ∀ Q : CoreArithmeticNs226 coreArithmeticDef_352 MatrixLinearNs380, ∃ t : L,
    R.ArtinGaloisNs1984 t ∧ Q.1 (R.combinatoricsGraphDef_30 t) ≤ 1 ∧ ∀ P, R.MatrixLinearExpansionNs t P Q → sp P = Q := by
  obtain ⟨x, hx⟩ := h.prop_fld_1206
  have hg := h.finrank_mem_lem_8
  have hx0 : x ≠ 0 := fun e => hx.transcendental (by rw [e, polynomial_rings_eq_zero_lem_280]; exact isAlgebraic_zero)
  have h_step_hyp_56080 : R.combinatoricsGraphDef_30 x ≠ 0 := fun e => hx.transcendental (by rw [e]; exact isAlgebraic_zero)
  have h_step_hyp_7214 : ∀ P : CoreArithmeticNs226 k L, P.1 x ≤ 1 → P.1 x⁻¹ ≤ 1 → P.ev x * P.ev x⁻¹ = 1 := fun P h1 h2 => by
    rw [← P.matrix_linear_prop_lem_644 h1 h2, mul_inv_cancel₀ hx0]
    exact P.mvpoly_poly_eq_lem_994 (by simp)
  have key : ∀ P : CoreArithmeticNs226 k L, ¬(P.1 x ≤ 1 ∧ P.ev x ∈ R.matrixLinearDef_1540) →
      P.1 x⁻¹ ≤ 1 ∧ P.ev x⁻¹ ∈ R.matrixLinearDef_1540 := by
    intro P hP
    by_cases h1 : P.1 x ≤ 1
    · have matrix_linear_eq_of_mvpoly_poly_lem_12 : P.ev x ∉ R.matrixLinearDef_1540 := fun h2 => hP ⟨h1, h2⟩
      have coeff_ne_zero_of_val_lem : P.ev x ≠ 0 := fun e => matrix_linear_eq_of_mvpoly_poly_lem_12 (e ▸ zero_mem _)
      have hx1 : P.1 x = 1 := le_antisymm h1 (not_lt.1 fun hl => coeff_ne_zero_of_val_lem ((P.artin_galois_iff_lem_356 h1).2 hl))
      have hxi : P.1 x⁻¹ ≤ 1 := by rw [map_inv₀, hx1, inv_one]
      refine ⟨hxi, ?_⟩
      rw [eq_inv_of_mul_eq_one_right (h_step_hyp_7214 P h1 hxi)]
      exact (R.matrixLinearDef_1540.mem_or_inv_mem _).resolve_left matrix_linear_eq_of_mvpoly_poly_lem_12
    · have hlt : P.1 x⁻¹ < 1 := by
        exact (P.1.one_lt_val_iff hx0).1 (not_le.1 h1)
      refine ⟨hlt.le, ?_⟩
      rw [(P.artin_galois_iff_lem_356 hlt.le).2 hlt]
      exact zero_mem _
  have ex : ∀ P : CoreArithmeticNs226 k L, ∃ Q : CoreArithmeticNs226 coreArithmeticDef_352 MatrixLinearNs380, (P.1 x ≤ 1 ∧ P.ev x ∈ R.matrixLinearDef_1540 → R.MatrixLinearExpansionNs x P Q) ∧
      (¬(P.1 x ≤ 1 ∧ P.ev x ∈ R.matrixLinearDef_1540) → R.MatrixLinearExpansionNs x⁻¹ P Q) := by
    intro P
    by_cases hP : P.1 x ≤ 1 ∧ P.ev x ∈ R.matrixLinearDef_1540
    · obtain ⟨Q, hQ⟩ := hx.polynomial_rings_prop_of_mvpoly_poly_lem_470 hg hP.1 hP.2
      exact ⟨Q, fun _ => hQ, fun h => absurd hP h⟩
    · obtain ⟨Q, hQ⟩ := hx.core_arithmetic_eq_lem_90.polynomial_rings_prop_of_mvpoly_poly_lem_470 hg (key P hP).1 (key P hP).2
      exact ⟨Q, fun h => absurd h hP, fun _ => hQ⟩
  choose sp mvpoly_poly_submodule_exists_lem_6 using ex
  refine ⟨sp, fun Q => ?_⟩
  by_cases hQ : Q.1 (R.combinatoricsGraphDef_30 x) ≤ 1
  · exact ⟨x, hx, hQ, fun P hPQ => hx.artin_galois_eq_lem_6562 hg ((mvpoly_poly_submodule_exists_lem_6 P).1 ⟨hPQ.le_one, hPQ.matrix_linear_mem_of_coeff_lem⟩) hPQ⟩
  · have hQi : Q.1 (R.combinatoricsGraphDef_30 x⁻¹) < 1 := by
      rw [artin_galois_eq_zero_lem_860]
      exact (Q.1.one_lt_val_iff h_step_hyp_56080).1 (not_le.1 hQ)
    refine ⟨x⁻¹, hx.core_arithmetic_eq_lem_90, hQi.le, fun P hPQ => ?_⟩
    have hn : ¬(P.1 x ≤ 1 ∧ P.ev x ∈ R.matrixLinearDef_1540) := by
      rintro ⟨h1, h2⟩
      have hmul := h_step_hyp_7214 P h1 hPQ.le_one
      have h0 : R.submoduleDef_212 (P.ev x⁻¹) = 0 := by
        rw [← hPQ.prop_fld_912 x⁻¹ (artin_galois_le_lem_1960.2 fun _ h => h) hx.core_arithmetic_eq_lem_90.mem]
        exact (Q.artin_galois_iff_lem_356 hQi.le).2 hQi
      have e := congrArg R.polynomialRingsDef_1218
        (show (⟨P.ev x, h2⟩ * ⟨P.ev x⁻¹, hPQ.matrix_linear_mem_of_coeff_lem⟩ : R.matrixLinearDef_1540) = 1 from Subtype.ext hmul)
      rw [map_mul, map_one, ← artin_galois_eq_zero_lem_194, ← artin_galois_eq_zero_lem_194] at e
      rw [show ((⟨P.ev x⁻¹, hPQ.matrix_linear_mem_of_coeff_lem⟩ : R.matrixLinearDef_1540) : k) = P.ev x⁻¹ from rfl, h0, mul_zero] at e
      exact zero_ne_one e
    exact hx.core_arithmetic_eq_lem_90.artin_galois_eq_lem_6562 hg ((mvpoly_poly_submodule_exists_lem_6 P).2 hn) hPQ

end MatrixLinearNs112

end Arithmetic2.CurveReduction

import Proofs.WittSubspace.Bounded2ConvexMeasureNs1442
import Proofs.CoreArithmetic.CoreArithmeticNs2226CoreArithmeticEqPart3

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026 Arithmetic2.AllDegreesForm.CoreArithmeticNs134

namespace WittSubspaceNs460
variable {A : ConvexMeasureReductionNs}

private theorem padic_val_le_lem_10 {k : ℕ} (E : A.B.WittSubspaceNs624 k) {π : A.CoreArithmeticInjNs2} {E' : ConvexMeasureNs2026.Data2 (A.tensor_liouville_le_lem_2 π).M k} (h : E.ArtinGaloisNs1788 π E')
    (s q : A.CoreArithmeticNs16) (e : ℕ) :
    ConvexMeasureNs2062.rel ((E'.polynomialRingsDef_1168 e).map (matrixDef_770 (π.tensor_liouville_le_lem_2 s, π.tensor_liouville_le_lem_2 q) e) : (A.tensor_liouville_le_lem_2 π).M.Sub Unit)
      (A.zmodZmodDef π ((E.polynomialRingsDef_1168 e).map (matrixDef_770 ((s : A.F), (q : A.F)) e))) ≤ ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e) := by
  have low := A.B.matrix_fld_2 π (matrixDef_770 (s, q) e) (E.polynomialRingsDef_1168 e)
  rw [ConvexMeasureNs2026.matrix_linear_eq_lem_11462, matrixLinearDef_18, ConvexMeasureNs2026.matrix_linear_eq_lem_11462] at low
  refine (ConvexMeasureNs2062.convex_measure_le_lem_3936 _ low).trans ?_
  rw [← ConvexMeasureNs826.core_arithmetic_eq_lem_10086, ← A.B.convex_measure_eq_lem_6836 π (E.polynomialRingsDef_1168 e),
    ← ConvexMeasureNs826.core_arithmetic_le_lem_3296 (CoreArithmeticNs2226.ConvexMeasureNs710.core_arithmetic_le_of_prime_lem_86 E h e)]
  exact ENNReal.toReal_mono (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _) (CoreArithmeticNs3730.convex_measure_le_of_mono_lem _ _ _ _)


private theorem convex_measure_eq_zero_lem_900 {k : ℕ} (E : A.B.WittSubspaceNs624 k) {π : A.CoreArithmeticInjNs2} {E' : ConvexMeasureNs2026.Data2 (A.tensor_liouville_le_lem_2 π).M k} (h : E.ArtinGaloisNs1788 π E')
    {s q : A.CoreArithmeticNs16} (hs : E'.MatrixLinearNs2764 (π.tensor_liouville_le_lem_2 s, π.tensor_liouville_le_lem_2 q)) : E.MatrixLinearNs2764 ((s : A.F), (q : A.F)) := by
  refine ⟨fun h₀ => hs.1 ?_, fun v h₀ => hs.2 v ?_⟩
  · have h₁ : s = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.fst h₀)
    have h₂ : q = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.snd h₀)
    simp [h₁, h₂]
  have int : (E.submoduleZmodDef_2 v 0 0 : A.CoreArithmeticNs16) * s + (E.submoduleZmodDef_2 v 0 1 : A.CoreArithmeticNs16) * q = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, E.cast v, matrixMatrixDef_262] using h₀
  simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, h.1 v, matrixMatrixDef_262] using congrArg π.tensor_liouville_le_lem_2 int

private theorem sum_le_lem_498 {k : ℕ} (E : A.B.WittSubspaceNs624 k) (π : A.CoreArithmeticInjNs2) (E' : ConvexMeasureNs2026.Data2 (A.tensor_liouville_le_lem_2 π).M k) (s q : A.CoreArithmeticNs16)
    (h : E.ArtinGaloisNs1788 π E') (hs' : E'.MatrixLinearNs2764 (π.tensor_liouville_le_lem_2 s, π.tensor_liouville_le_lem_2 q)) :
    dist (A.primeDef_126 π (E.convex_measure_eq_lem_120 ((s : A.F), (q : A.F)))) (E'.convex_measure_eq_lem_120 (π.tensor_liouville_le_lem_2 s, π.tensor_liouville_le_lem_2 q)) ^ 2 ≤
      4 * E.PolynomialRingsNs1248 * ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 (j + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 (j + 1))) := by
  have hp := convex_measure_eq_zero_lem_900 E h hs'
  have h_eq_hyp_1778 : E'.PolynomialRingsNs1248 = E.PolynomialRingsNs1248 := by rw [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, h.2.2, ConvexMeasureNs2026.Data2.PolynomialRingsNs1248]
  have hx : ConvexMeasureNs1194 (E'.convex_measure_eq_lem_120 (π.tensor_liouville_le_lem_2 s, π.tensor_liouville_le_lem_2 q)) 1 E.PolynomialRingsNs1248 :=
    convex_measure_iff_lem_166.2 (h_eq_hyp_1778 ▸ E'.convex_measure_ne_zero_lem_170 hs' ▸ E'.convex_measure_eq_lem_882 hs'.1)
  have hy : ConvexMeasureNs1194 (A.primeDef_126 π (E.convex_measure_eq_lem_120 ((s : A.F), (q : A.F)))) 1 E.PolynomialRingsNs1248 :=
    convex_measure_iff_lem_166.2 (ConvexMeasureReductionNs.convex_measure_eq_lem_2164 π (E.convex_measure_ne_zero_lem_170 hp ▸ E.convex_measure_eq_lem_882 hp.1))
  have mean : (E'.convex_measure_eq_lem_120 (π.tensor_liouville_le_lem_2 s, π.tensor_liouville_le_lem_2 q)).integrable_integral_eq_of_tendsto_lem = (A.primeDef_126 π (E.convex_measure_eq_lem_120 ((s : A.F), (q : A.F)))).integrable_integral_eq_of_tendsto_lem := by
    rw [ConvexMeasureReductionNs.convex_measure_eq_lem_1674, ← E.convex_measure_ne_zero_lem_170 hp, ← E'.convex_measure_ne_zero_lem_170 hs', E.sum_eq_lem_2154 hp.1, E'.sum_eq_lem_2154 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact ConvexMeasureReductionNs.convex_measure_eq_lem_1674 π (E.z v)
  have l1 : ∫ a, ConvexMeasureNs2062.rel ((E'.convex_measure_eq_lem_120 (π.tensor_liouville_le_lem_2 s, π.tensor_liouville_le_lem_2 q)).step a)
      ((A.primeDef_126 π (E.convex_measure_eq_lem_120 ((s : A.F), (q : A.F)))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 (j + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 (j + 1))) := by
    rw [sum_integral_mem_lem_2 one_pos (r := E.PolynomialRingsNs1248) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 (by rw [hy.computable_exists_lem_38.low a (mul_one (E.PolynomialRingsNs1248 : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 (by rw [hx.2.2 a (mul_one (E.PolynomialRingsNs1248 : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [CoreArithmeticFieldNs48.sum_mem_lem_2178 _ fun a => ConvexMeasureNs2062.rel ((E'.convex_measure_eq_lem_120 (π.tensor_liouville_le_lem_2 s, π.tensor_liouville_le_lem_2 q)).step a)
      ((A.primeDef_126 π (E.convex_measure_eq_lem_120 ((s : A.F), (q : A.F)))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [ConvexMeasureReductionNs.convex_measure_eq_lem_2754, CoreArithmeticFieldNs48.convex_measure_eq_lem_3294 E.toData2 hp, ← h_eq_hyp_1778, CoreArithmeticFieldNs48.convex_measure_eq_lem_3294 E' hs']
    exact padic_val_le_lem_10 E h s q _
  have law := (FilteredRingGrading.abs_integral_le_lem_4 hx.computable_exists_lem_38 hy.computable_exists_lem_38).1
  rw [FilteredRingGrading.abs_integral_eq_lem_4 mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.PolynomialRingsNs1248.cast_nonneg (α := ℝ))]

private theorem convex_measure_le_lem_1786 {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k) (p : K × K) {c : K}
    (hc : c ≠ 0) (hp : D.MatrixLinearNs2764 p) : D.MatrixLinearNs2764 (c • p) ∧ D.convex_measure_eq_lem_120 (c • p) = D.convex_measure_eq_lem_120 p := by
  have off : D.MatrixLinearNs2764 (c • p) := by
    refine ⟨smul_ne_zero hc hp.1, fun v h' => hp.2 v ?_⟩
    simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h' ⊢
    have : c * (D.g v 0 0 * p.1 + D.g v 0 1 * p.2) = 0 := by rw [← h']; ring
    exact (mul_eq_zero.1 this).resolve_left hc
  refine ⟨off, ?_⟩
  rw [← D.convex_measure_ne_zero_lem_170 off, ← D.convex_measure_ne_zero_lem_170 hp]
  exact FilteredRingGrading.ext (funext fun a => (D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a)).convex_measure_le_lem_1786 p hc)

end WittSubspaceNs460
open WittSubspaceNs460

theorem witt_subspace_eq_lem_2462 : WittSubspaceNs460 := by
  intro A k R H N z C
  have rr : (C.E.PolynomialRingsNs1248 : ℝ) = k * R := by exact_mod_cast WittSubspaceNs1020.witt_subspace_eq_lem_3044 C
  refine ⟨WittSubspaceNs1020.matrixLinearDef_792 C.E, WittSubspaceNs1020.combinatorics_graph_eq_lem_2332 C.E,
    ⟨WittSubspaceNs1020.tensor_liouville_le_lem_180 CoreArithmeticNs2226.core_arithmetic_eq_lem_6010 C.E, WittSubspaceNs1020.sum_le_of_prime_lem_28 CoreArithmeticNs2226.core_arithmetic_eq_lem_6010 C.E⟩,
    ⟨WittSubspaceNs1020.prime_sum_le_lem_18 C.E, fun t => ?_⟩, fun P s Q σ hP hQ hσ unit => ?_⟩
  · refine (WittSubspaceNs1020.log_sum_le_of_prime_lem_2 CoreArithmeticNs2226.core_arithmetic_eq_lem_20040 C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.convexMeasureDef_462
    simp only [hz, C.convex_measure_eq_lem_4866, rr, logDef_84]
    have tensorKronecker : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤ 2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  obtain ⟨hex, inj⟩ := CoreArithmeticNs2226.core_arithmetic_dvd_lem_170 A C P hP
  have hE := hex.choose_spec
  have h_step_hyp_55198 : P.tensor_liouville_le_lem_2 (Q : A.CoreArithmeticNs16) = (Q : PrimeZmodPrimeStruct P.1) := by simp [Pair.tensor_liouville_le_lem_2]
  have hc : (Q : PrimeZmodPrimeStruct P.1) ≠ 0 := by
    have := (hQ.map (WittVector.constantCoeff (p := P.1))).ne_zero
    simpa using this
  have h_step_hyp_53060 : P.tensor_liouville_le_lem_2 s = (Q : PrimeZmodPrimeStruct P.1) * σ.coeff 0 := by
    show WittVector.constantCoeff (P.2 s) = _
    rw [← hσ, map_mul, map_natCast]
    rfl
  have h_eq_hyp_6582 : (Q : PrimeZmodPrimeStruct P.1) ^ ((P.1 : ℕ) - 2) * (Q : PrimeZmodPrimeStruct P.1) = 1 := by
    have := Fact.mk P.1.2
    have hz : (Q : ZMod P.1) ≠ 0 := by
      intro h
      apply hc
      rw [← map_natCast (algebraMap (ZMod P.1) (PrimeZmodPrimeStruct P.1)), h, map_zero]
    have two := P.1.2.two_le
    rw [← pow_succ, show (P.1 : ℕ) - 2 + 1 = (P.1 : ℕ) - 1 by omega,
      ← map_natCast (algebraMap (ZMod P.1) (PrimeZmodPrimeStruct P.1)), ← map_pow, ZMod.pow_card_sub_one_eq_one hz, map_one]
  set s' : A.CoreArithmeticNs16 := ((Q ^ ((P.1 : ℕ) - 2) : ℕ) : A.CoreArithmeticNs16) * s with h_step_hyp_54130
  have h_step_hyp_12854 : P.tensor_liouville_le_lem_2 s' = σ.coeff 0 := by
    rw [h_step_hyp_54130, map_mul, map_natCast, h_step_hyp_53060, Nat.cast_pow, ← mul_assoc, h_eq_hyp_6582, one_mul]
  have h_step_hyp_58382 : hex.choose.MatrixLinearNs2764 (P.tensor_liouville_le_lem_2 s', 1) := by
    refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
    have hu := ((unit v).map (WittVector.constantCoeff (p := P.1))).ne_zero
    rw [map_sub, map_intCast] at hu
    change σ.coeff 0 - _ ≠ 0 at hu
    simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, hE.1 v, C.submoduleZmodDef_2 v, CoreArithmeticNs1622.coreArithmeticDef_22, h_step_hyp_12854, sub_eq_add_neg] using hu
  have matrix_linear_exists_lem_288 : (P.tensor_liouville_le_lem_2 s, P.tensor_liouville_le_lem_2 (Q : A.CoreArithmeticNs16)) = (Q : PrimeZmodPrimeStruct P.1) • (P.tensor_liouville_le_lem_2 s', (1 : PrimeZmodPrimeStruct P.1)) := by
    rw [h_step_hyp_12854, h_step_hyp_53060, h_step_hyp_55198]
    simp [Prod.smul_mk]
  obtain ⟨h_step_hyp_18842, core_arithmetic_eq_lem_5096⟩ := convex_measure_le_lem_1786 hex.choose (P.tensor_liouville_le_lem_2 s', 1) hc h_step_hyp_58382
  rw [← matrix_linear_exists_lem_288] at h_step_hyp_18842 core_arithmetic_eq_lem_5096
  have d := sum_le_lem_498 C.E P hex.choose s (Q : A.CoreArithmeticNs16) hE h_step_hyp_18842
  have hres : coeffDef_52 σ = coeffDef_52 (P.2 s') := by
    simp only [coeffDef_52]
    rw [← h_step_hyp_12854]
    rfl
  have coreArithmeticDef_2430 := CoreArithmeticNs2226.inj_zmod_eq_lem_8 A C P hex.choose s' hE inj h_step_hyp_58382
  rw [hres, coreArithmeticDef_2430, ← core_arithmetic_eq_lem_5096, WittSubspaceNs1020.sum_mem_lem_246 C.E hex, ← rr]
  simpa [coreArithmeticDef_210] using d

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

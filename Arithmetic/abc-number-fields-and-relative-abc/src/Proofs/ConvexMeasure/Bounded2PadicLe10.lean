import Proofs.WittSubspace.Bounded2ConvexMeasureNs1442Part2
import Proofs.CoreArithmetic.CoreArithmeticNs2226CoreArithmeticEqPart4
import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEq
import Proofs.PolynomialRings.MatrixLinearOneNsCoeffEq6
import Proofs.CoreArithmetic.ConvexMeasureNs2026CoreArithmeticEq

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026
  Arithmetic2.AllDegreesForm.CoreArithmeticNs134

namespace WittSubspaceNs460
variable {A : ConvexMeasureReductionNs}

private theorem padic_val_le_lem_10 {k : ℕ} (E : A.B.WittSubspaceNs624 k) {π : A.CoreArithmeticInjNs2} {E' : ConvexMeasureNs2026.Data2 (A.tensor_liouville_le_lem_2 π).M k}
    (h : E.ArtinGaloisNs1788 π E')
    (s q : A.CoreArithmeticNs16) (e : ℕ) :
    ConvexMeasureNs2062.rel ((E'.polynomialRingsDef_1168 e).map (matrixDef_770 (π.tensor_liouville_le_lem_2 s, π.tensor_liouville_le_lem_2 q) e) : (A.tensor_liouville_le_lem_2 π).M.Sub Unit)
      (A.zmodZmodDef π ((E.polynomialRingsDef_1168 e).map (matrixDef_770 ((s : A.F), (q : A.F)) e))) ≤
          ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e) := by
  have low := A.B.matrix_fld_2 π (matrixDef_770 (s, q) e) (E.polynomialRingsDef_1168 e)
  rw [ConvexMeasureNs2026.matrix_linear_eq_lem_11462, matrixLinearDef_18, ConvexMeasureNs2026.matrix_linear_eq_lem_11462] at low
  refine (ConvexMeasureNs2062.convex_measure_le_lem_3936 _ low).trans ?_
  rw [← ConvexMeasureNs826.core_arithmetic_eq_lem_10086, ← A.B.convex_measure_eq_lem_6836 π (E.polynomialRingsDef_1168 e),
    ← ConvexMeasureNs826.core_arithmetic_le_lem_3296 (CoreArithmeticNs2226.ConvexMeasureNs710.core_arithmetic_le_of_prime_lem_86 E h e)]
  exact ENNReal.toReal_mono (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _) (CoreArithmeticNs3730.convex_measure_le_of_mono_lem _ _ _ _)

private theorem convex_measure_eq_zero_lem_900 {k : ℕ} (E : A.B.WittSubspaceNs624 k) {π : A.CoreArithmeticInjNs2} {E' : ConvexMeasureNs2026.Data2 (A.tensor_liouville_le_lem_2 π).M k}
    (h : E.ArtinGaloisNs1788 π E')
    {s q : A.CoreArithmeticNs16} (hs : E'.MatrixLinearNs2764 (π.tensor_liouville_le_lem_2 s, π.tensor_liouville_le_lem_2 q)) : E.MatrixLinearNs2764 ((s : A.F), (q : A.F)) := by
  refine ⟨fun h₀ => hs.1 ?_, fun v h₀ => hs.2 v ?_⟩
  · have h₁ : s = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.fst h₀)
    have h₂ : q = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.snd h₀)
    simp [h₁, h₂]
  have int : (E.submoduleZmodDef_2 v 0 0 : A.CoreArithmeticNs16) * s + (E.submoduleZmodDef_2 v 0 1 : A.CoreArithmeticNs16) * q = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, E.cast v, matrixMatrixDef_262] using h₀
  simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, h.1 v, matrixMatrixDef_262] using congrArg π.tensor_liouville_le_lem_2 int

private theorem sum_le_lem_498 {k : ℕ} (E : A.B.WittSubspaceNs624 k) (π : A.CoreArithmeticInjNs2) (E' : ConvexMeasureNs2026.Data2 (A.tensor_liouville_le_lem_2 π).M k)
    (s q : A.CoreArithmeticNs16)
    (h : E.ArtinGaloisNs1788 π E') (hs' : E'.MatrixLinearNs2764 (π.tensor_liouville_le_lem_2 s, π.tensor_liouville_le_lem_2 q)) :
    dist (A.primeDef_126 π (E.convex_measure_eq_lem_120 ((s : A.F), (q : A.F)))) (E'.convex_measure_eq_lem_120 (π.tensor_liouville_le_lem_2 s, π.tensor_liouville_le_lem_2 q)) ^ 2 ≤
      4 * E.PolynomialRingsNs1248 * ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248),
          (ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 (j + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 (j + 1))) := by
  have hp := convex_measure_eq_zero_lem_900 E h hs'
  have h_eq_hyp_1778 : E'.PolynomialRingsNs1248 = E.PolynomialRingsNs1248 := by rw [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, h.2.2, ConvexMeasureNs2026.Data2.PolynomialRingsNs1248]
  have hx : ConvexMeasureNs1194 (E'.convex_measure_eq_lem_120 (π.tensor_liouville_le_lem_2 s, π.tensor_liouville_le_lem_2 q)) 1 E.PolynomialRingsNs1248 :=
    convex_measure_iff_lem_166.2 (h_eq_hyp_1778 ▸ E'.convex_measure_ne_zero_lem_170 hs' ▸ E'.convex_measure_eq_lem_882 hs'.1)
  have hy : ConvexMeasureNs1194 (A.primeDef_126 π (E.convex_measure_eq_lem_120 ((s : A.F), (q : A.F)))) 1 E.PolynomialRingsNs1248 :=
    convex_measure_iff_lem_166.2 (ConvexMeasureReductionNs.convex_measure_eq_lem_2164 π (E.convex_measure_ne_zero_lem_170 hp ▸ E.convex_measure_eq_lem_882 hp.1))
  have mean : (E'.convex_measure_eq_lem_120 (π.tensor_liouville_le_lem_2 s, π.tensor_liouville_le_lem_2 q)).integrable_integral_eq_of_tendsto_lem =
      (A.primeDef_126 π (E.convex_measure_eq_lem_120 ((s : A.F), (q : A.F)))).integrable_integral_eq_of_tendsto_lem := by
    rw [ConvexMeasureReductionNs.convex_measure_eq_lem_1674, ← E.convex_measure_ne_zero_lem_170 hp, ← E'.convex_measure_ne_zero_lem_170 hs', E.sum_eq_lem_2154 hp.1, E'.sum_eq_lem_2154 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact ConvexMeasureReductionNs.convex_measure_eq_lem_1674 π (E.z v)
  have l1 : ∫ a, ConvexMeasureNs2062.rel ((E'.convex_measure_eq_lem_120 (π.tensor_liouville_le_lem_2 s, π.tensor_liouville_le_lem_2 q)).step a)
      ((A.primeDef_126 π (E.convex_measure_eq_lem_120 ((s : A.F), (q : A.F)))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 (j + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 (j + 1))) := by
    rw [sum_integral_mem_lem_2 one_pos (r := E.PolynomialRingsNs1248) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 (by rw [hy.computable_exists_lem_38.low a (mul_one (E.PolynomialRingsNs1248 : ℝ) ▸ ha)]; exact
                                                                             le_top))
      (fun a ha => ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 (by rw [hx.2.2 a (mul_one (E.PolynomialRingsNs1248 : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [CoreArithmeticFieldNs48.sum_mem_lem_2178 _ fun a => ConvexMeasureNs2062.rel ((E'.convex_measure_eq_lem_120 (π.tensor_liouville_le_lem_2 s, π.tensor_liouville_le_lem_2 q)).step a)
      ((A.primeDef_126 π (E.convex_measure_eq_lem_120 ((s : A.F), (q : A.F)))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [ConvexMeasureReductionNs.convex_measure_eq_lem_2754, CoreArithmeticFieldNs48.convex_measure_eq_lem_3294 E.toData2 hp, ← h_eq_hyp_1778,
        CoreArithmeticFieldNs48.convex_measure_eq_lem_3294 E' hs']
    exact padic_val_le_lem_10 E h s q _
  have law := (FilteredRingGrading.abs_integral_le_lem_4 hx.computable_exists_lem_38 hy.computable_exists_lem_38).1
  rw [FilteredRingGrading.abs_integral_eq_lem_4 mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.PolynomialRingsNs1248.cast_nonneg (α := ℝ))]

private theorem convex_measure_le_lem_1786 {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {k : ℕ}
    (D : ConvexMeasureNs2026.Data2 M k) (p : K × K) {c : K}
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
    ⟨WittSubspaceNs1020.tensor_liouville_le_lem_180 CoreArithmeticNs2226.core_arithmetic_eq_lem_6010 C.E,
        WittSubspaceNs1020.sum_le_of_prime_lem_28 CoreArithmeticNs2226.core_arithmetic_eq_lem_6010 C.E⟩,
    ⟨WittSubspaceNs1020.prime_sum_le_lem_18 C.E, fun t => ?_⟩, fun P s Q σ hP hQ hσ unit => ?_⟩
  · refine (WittSubspaceNs1020.log_sum_le_of_prime_lem_2 CoreArithmeticNs2226.core_arithmetic_eq_lem_20040 C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.convexMeasureDef_462
    simp only [hz, C.convex_measure_eq_lem_4866, rr, logDef_84]
    have tensorKronecker : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by
      exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤
        2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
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
      ← map_natCast (algebraMap (ZMod P.1) (PrimeZmodPrimeStruct P.1)), ← map_pow, ZMod.pow_card_sub_one_eq_one hz,
          map_one]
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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70

namespace CoreArithmeticNs2498
variable {A : ConvexMeasureReductionNs} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem card_norm_abs_eq_zero_lem (C : A.CoreArithmeticNs2430 k R H N z) (v : Fin k) (a b : A.F) : C.E.matrix_linear_prop_of_mvpoly_poly_lem_16 v (a, b) =
    a - (N v : A.F) * b := by
  simp [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, C.E.cast v, C.submoduleZmodDef_2 v, matrixMatrixDef_262, CoreArithmeticNs1622.coreArithmeticDef_22]
  ring

theorem IsTensorLiouvilleLtPred (C : A.CoreArithmeticNs2430 k R H N z) {s : A.CoreArithmeticNs16} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) :
    C.E.MatrixLinearNs2764 ((s : A.F), (Q : A.F)) := by
  refine ⟨fun h => (Nat.cast_ne_zero.2 hQ.ne') (congrArg Prod.snd h), fun v => ?_⟩
  rw [card_norm_abs_eq_zero_lem, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem core_arithmetic_eq_lem_22978 (C : A.CoreArithmeticNs2430 k R H N z) {a b : A.F} (hp : C.E.MatrixLinearNs2764 (a, b)) : C.E.MatrixLinearNs2764 (-a, -b) := by
  refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
  · simpa [Prod.ext_iff] using h
  · rw [card_norm_abs_eq_zero_lem] at h ⊢
    linear_combination -h

theorem combinatorics_graph_eq_lem_4562 (C : A.CoreArithmeticNs2430 k R H N z) : C.E.PolynomialRingsNs1248 = k * R := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, C.range]

theorem core_arithmetic_eq_lem_22276 (s : A.CoreArithmeticNs16) (Q e : ℕ) :
    matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) e) = ConvexMeasureNs2026.matrixDef_770 ((s : A.F), (Q : A.F)) e := by
  rw [matrixLinearDef_18, ConvexMeasureNs2026.matrix_linear_eq_lem_11462]
  simp

theorem core_arithmetic_eq_lem_8450 (s : A.CoreArithmeticNs16) (Q e : ℕ) :
    matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_328 (Q : A.CoreArithmeticNs16) (-s) e) = ConvexMeasureNs2026.matrixDef_328 (Q : A.F) (-(s : A.F)) e := by
  rw [matrixLinearDef_18, ConvexMeasureNs2026.matrix_linear_eq_lem_4606]
  simp

theorem fin (C : A.CoreArithmeticNs2430 k R H N z) {p : A.F × A.F} (hp : C.E.MatrixLinearNs2764 p) : A.ConvexMeasureReductionNs2 (C.E.convex_measure_eq_lem_120 p) := by
  rw [← C.E.convex_measure_ne_zero_lem_170 hp]
  refine ⟨(C.E.matrix_linear_eq_lem_9752.image (·.convex_measure_eq_lem_120 p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
      fun a => ?_⟩
  rw [ConvexMeasureNs2026.Data2.convex_measure_eq_lem_4358, C.E.matrix_linear_eq_lem_7538 _ hp.1]
  exact CoreArithmeticNs170.ConvexMeasureNs104.map _ (C.E.matrix_linear_prop_lem_1748 (fun v => (C.E.fin v).2) _ _).1

theorem abs_lt_lem_104 (C : A.CoreArithmeticNs2430 k R H N z) {p : A.F × A.F} (hp : C.E.MatrixLinearNs2764 p) :
    ConvexMeasureNs2026.ConvexMeasureNs836 (C.E.convex_measure_eq_lem_120 p) (k * R) := by
  rw [← C.E.convex_measure_ne_zero_lem_170 hp, ← combinatorics_graph_eq_lem_4562 C]
  exact C.E.convex_measure_eq_lem_882 hp.1

theorem integrable_integral_eq_of_tendsto_lem (C : A.CoreArithmeticNs2430 k R H N z) {p : A.F × A.F} (hp : C.E.MatrixLinearNs2764 p) : (C.E.convex_measure_eq_lem_120 p).integrable_integral_eq_of_tendsto_lem = ∑ v,
    (z v).integrable_integral_eq_of_tendsto_lem := by
  rw [← C.E.convex_measure_ne_zero_lem_170 hp, C.E.sum_eq_lem_2154 hp.1]
  simp [C.convexMeasureDef_462]

theorem mvpoly_poly_le_lem (C : A.CoreArithmeticNs2430 k R H N z) {s : A.CoreArithmeticNs16} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q)
    (j : ℕ) :
    C.E.polynomialRingsDef_1168 (j + 1) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1))) (⊥ : A.M.Sub Unit) =
      (C.E.polynomialRingsDef_1168 j).map (matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_328 (Q : A.CoreArithmeticNs16) (-s) j)) := by
  have hp := IsTensorLiouvilleLtPred C hs hQ
  rw [core_arithmetic_eq_lem_22276, core_arithmetic_eq_lem_8450, ConvexMeasureNs2026.matrix_linear_prop_lem_1500 hp.1, ← C.E.det_eq_lem_368 (core_arithmetic_eq_lem_22978 C hp) j,
      CoreArithmeticNs170.Sub.matrix_linear_eq_lem_28,
    inf_comm]

theorem tensor_liouville_eq_lem_710 (C : A.CoreArithmeticNs2430 k R H N z) {s : A.CoreArithmeticNs16} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q)
    (j : ℕ) :
    (C.E.polynomialRingsDef_1168 (j + 1)).map (matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1))) =
      (coreArithmeticDef_210 C s Q).step ((k * R : ℕ) - (j : ℝ)) := by
  have hp := IsTensorLiouvilleLtPred C hs hQ
  have idx : C.E.IsArtinGaloisLtPred2 ((k * R : ℕ) - (j : ℝ)) = j + 1 := by
    rw [ConvexMeasureNs2026.Data2.IsArtinGaloisLtPred2, combinatorics_graph_eq_lem_4562, show ((k * R : ℕ) - j : ℝ) = ((k * R - j : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  rw [coreArithmeticDef_210, C.E.matrix_linear_eq_lem_7882 hp, core_arithmetic_eq_lem_22276]
  exact congrArg (fun e => (C.E.polynomialRingsDef_1168 e).map (ConvexMeasureNs2026.matrixDef_770 ((s : A.F), (Q : A.F)) e)) idx.symm

private theorem sum_mem_lem_1626 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_mem_lem_1304 (C : A.CoreArithmeticNs2430 k R H N z) {p : A.F × A.F} (hp : C.E.MatrixLinearNs2764 p) :
    ∑ j ∈ Finset.range (2 * (k * R)), (ConvexMeasureNs826.matrixLinearDef_900 (C.E.polynomialRingsDef_1168 j) - j * ConvexMeasureNs826.matrixLinearDef_900
        ((C.E.convex_measure_eq_lem_120 p).step ((k * R : ℕ) - (j : ℝ)))) =
      norm_integral_eq_of_measurable_lem (C.E.convex_measure_eq_lem_120 p) ^ 2 - (k * R : ℝ) ^ 2 := by
  simp only [C.E.sum_mem_lem_2044 hp.1, C.E.convex_measure_ne_zero_lem_170 hp, combinatorics_graph_eq_lem_4562 C]
  rw [(abs_lt_lem_104 C hp).finrank_abs_zmod_eq_lem, A.mass_2, mul_one, Finset.sum_sub_distrib, sum_mem_lem_1626,
      ← Finset.sum_sub_distrib]
  push_cast
  rw [add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i _ => by ring

end CoreArithmeticNs2498

theorem core_arithmetic_eq_lem_3302 : CoreArithmeticNs2498 := fun _ _ _ _ _ _ C _ _ hs hQ =>
  have hp := CoreArithmeticNs2498.IsTensorLiouvilleLtPred C hs hQ
  ⟨CoreArithmeticNs2498.fin C hp, CoreArithmeticNs2498.abs_lt_lem_104 C hp, CoreArithmeticNs2498.integrable_integral_eq_of_tendsto_lem C hp,
    fun j => ⟨CoreArithmeticNs2498.mvpoly_poly_le_lem C hs hQ j, CoreArithmeticNs2498.tensor_liouville_eq_lem_710 C hs hQ j⟩, CoreArithmeticNs2498.sum_mem_lem_1304 C hp⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open Polynomial Matrix

namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

open PlacedTensorLiouville.ConvexMeasureNs2026

private theorem core_arithmetic_eq_of_matrix_lem_468 {R : Type} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R)
    (α β : R) (e : ℕ) :
    matrixDef_736 g (e + 1) * matrixDef_328 α β e =
      matrixDef_328 (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * matrixDef_736 g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) =
      C α * matrixMatrixDef_274 g 0 + C β * matrixMatrixDef_274 g 1 := by
    simp only [matrixMatrixDef_274, map_add, map_mul]
    ring
  ext i j
  have hc : (matrixCoeffDef_6 (C α * matrixMatrixDef_274 g 0 + C β * matrixMatrixDef_274 g 1) e (e + 1) * matrixDef_736 g e) i j =
      (matrixCoeffDef_6 (C α * matrixMatrixDef_274 g 0 + C β * matrixMatrixDef_274 g 1) e (e + 1) *ᵥ
        MatrixLinearOneNs.coeff_eq_lem_6 e (matrixMatrixDef_274 g 0 ^ (j : ℕ) * matrixMatrixDef_274 g 1 ^ (e - 1 - j))) i := rfl
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  rw [matrix_coeff_eq_lem_4 (α * g 0 0 + β * g 1 0), hl, hc,
    MatrixLinearOneNs.polynomial_rings_eq_of_deg_lem_8 _ (MatrixLinearOneNs.deg_lt_of_matrix_lem g j), core_arithmetic_eq_of_matrix_lem_266]
  simp only [matrixDef_736, MatrixLinearOneNs.coeff_eq_lem_6, Fin.val_succ, Fin.val_castSucc, h₁, h₂,
      ← coeff_mul_C, ← coeff_add]
  exact congrArg (coeff · i) (by ring)

theorem core_arithmetic_eq_lem_21962 : MatrixCoprimeStruct := by
  intro R _ s Q h_le_hyp_532
  obtain ⟨u, v, huv⟩ := h_le_hyp_532
  refine ⟨fun e => matrixDef_736 !![v, s; -u, Q] e, fun e => matrixDef_736 !![Q, -s; u, v] e, fun e =>
      ⟨?_, ?_, ?_⟩⟩
  · have hg : !![v, s; -u, Q] * !![Q, -s; u, v] = (1 : Matrix (Fin 2) (Fin 2) R) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination huv
    rw [← polynomial_rings_eq_of_matrix_lem_104, hg, matrix_det_coeff_ne_zero_lem]
  · rw [polynomial_rings_eq_of_matrix_lem_176]
    simp
  · rw [core_arithmetic_eq_of_matrix_lem_468]
    have h₀ : Q * !![v, s; -u, Q] 0 0 + -s * !![v, s; -u, Q] 1 0 = 1 := by
      simp
      linear_combination huv
    have h₁ : Q * !![v, s; -u, Q] 0 1 + -s * !![v, s; -u, Q] 1 1 = 0 := by
      simp
      ring
    rw [h₀, h₁]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville CoreArithmeticNs3666 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace ConvexMeasureNs1316

theorem prime_eq_zero_lem_42 (A : ConvexMeasureReductionNs) (q : Nat.Primes) (n : A.X q) : A.B.primePrimeDef_26 q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [CoreArithmeticNs2482.primePrimeDef_26, A.B.prop_fld_2220, (A.mvpoly_poly_coeff_ne_zero_lem q).matrix_eq_lem_1346, Closed2.card_abs_eq_zero_lem_12 n.pt.2]

theorem witt_subspace_eq_zero_of_prime_lem (A : ConvexMeasureReductionNs) (q : Nat.Primes) {n : A.X q} (hn : (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n = 0) :
    A.B.primePrimeDef_26 q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := Closed2.card_mem_lem_6 (ι := Unit) n.pt.2
  rw [Closed2.matrix_mem_lem_262] at top
  rw [CoreArithmeticNs2482.primePrimeDef_26, A.B.prop_fld_2220, (A.mvpoly_poly_coeff_ne_zero_lem q).core_arithmetic_eq_lem_14748, top]
  exact mul_eq_zero_of_right _ hn

theorem prime_eq_zero_lem_40 (A : ConvexMeasureReductionNs) (q : Nat.Primes) (n : A.X q) :
    logPrimeDef_4 A q n (⊥ : A.M.Sub Unit) = 0 := by
  rw [logPrimeDef_4, prime_eq_zero_lem_42 A q n, mul_zero, add_zero]
  exact A.matrix_linear_eq_zero_lem_1686

theorem convex_measure_eq_zero_of_prime_lem_8 (A : ConvexMeasureReductionNs) (q : Nat.Primes) {n : A.X q} (hn : (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n = 0) :
    logPrimeDef_4 A q n (⊤ : A.M.Sub Unit) = 0 := by
  rw [logPrimeDef_4, witt_subspace_eq_zero_of_prime_lem A q hn, mul_zero, add_zero]
  exact A.matrix_log_prime_eq_zero_lem

theorem integral_eq_of_prime_lem_4 (A : ConvexMeasureReductionNs) (q : Nat.Primes) {n : A.X q} {y : A.M.F}
    (hn : (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n = 0)
    (hy : A.ConvexMeasureReductionNs2 y) : A.logPrimeDef_12 q n y = -∫ a, logPrimeDef_4 A q n (y.step a) := by
  have hb : Integrable fun a => Real.log q * A.B.primePrimeDef_26 q (y.step a) n :=
    (FilteredRingGrading.integrable_eq_lem_136 hy.1 (fun S => A.B.primePrimeDef_26 q S n) (prime_eq_zero_lem_42 A q n)
        (witt_subspace_eq_zero_of_prime_lem A q hn)).const_mul _
  have h_integral_eq_hyp : (A.mvpoly_poly_coeff_ne_zero_lem q).b y n = ∫ a, A.B.primePrimeDef_26 q (y.step a) n := by
    simp only [(A.mvpoly_poly_coeff_ne_zero_lem q).integral_eq_lem_404 y hy.1 n hn, CoreArithmeticNs2482.primePrimeDef_26, A.B.prop_fld_2220]
  have hd : Integrable fun a => A.dg.deg (y.step a) := A.integrable_le_lem_16 hy
  simp only [ConvexMeasureReductionNs.logPrimeDef_12, ConvexMeasureReductionNs.D, logPrimeDef_4, h_integral_eq_hyp]
  rw [integral_add hd hb, integral_const_mul]
  simp only [ConvexMeasureReductionNs.deg_ne_lem]
  ring

theorem sum_mem_lem_2088 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f ((R : ℝ) - j) := by
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => (R : ℤ) - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro j hj
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    have h : (((R : ℤ) - i).toNat : ℝ) = (R : ℝ) - i := by
      have e : ((((R : ℤ) - i).toNat : ℤ) : ℝ) = (((R : ℤ) - i : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      push_cast at e
      exact e
    rw [h, sub_sub_cancel]

end ConvexMeasureNs1316

open ConvexMeasureNs1316 in
theorem convex_measure_eq_lem_6032 : ConvexMeasureNs1316 := by
  intro A q n y R hn hy hR
  rw [integral_eq_of_prime_lem_4 A q hn hy,
    hR.sum_integral_mem_lem_10 (logPrimeDef_4 A q n) (prime_eq_zero_lem_40 A q n) (convex_measure_eq_zero_of_prime_lem_8 A q hn),
    sum_mem_lem_2088 R fun a => logPrimeDef_4 A q n (y.step a)]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

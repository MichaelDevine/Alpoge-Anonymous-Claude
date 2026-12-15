import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticEqPart19
import Proofs.CoreArithmetic.CoreArithmeticNs60CoreArithmeticEq

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

private theorem core_arithmetic_le_of_prime_lem_18 (A : MatrixLinearNs110) (q : Nat.Primes) (T : A.M.Sub Unit) :
    norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 ≤ 1 := by
  have hm := (A.pl q).convex_measure_eq_lem_1214
  refine (FilteredRingGrading.matrix_linear_le_lem_668 hm (FilteredRingGrading.propIndicator T)).trans ((sq_le_one_iff₀ (convex_measure_eq_zero_lem_728 _)).1 ?_)
  exact (FilteredRingGrading.integral_eq_lem_300 T).trans_le ((FilteredRingGrading.convex_measure_le_lem_156 T).trans_eq hm)

private theorem log_le_of_prime_lem_24 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {q : Nat.Primes} {p : A.X q}
    (hp : (A.pl q).convex_measure_eq_lem_7024 p = 0) {T T' : A.M.Sub Unit} (IsPolyCoeffNatDegLePred6 : d.deg T' = d.deg T) :
    CoreArithmeticNs2618.logPrimeDef_4 d q p T - Real.log (q : ℕ) * (√(ConvexMeasureNs2062.convexMeasureDef_34 T T') * dist p Chain2.o) ≤
        CoreArithmeticNs2618.logPrimeDef_4 d q p T' := by
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 ((CoreArithmeticNs2618.core_arithmetic_eq_lem_21036.lipschitz A d q p p hp
      hp).2.2.1 T T')).2
    (Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le))
  rw [mul_sub] at hb
  simp only [CoreArithmeticNs2618.logPrimeDef_4, IsPolyCoeffNatDegLePred6]
  linarith

private theorem log_le_of_prime_lem_20 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {K : CombinatoricsGraphNs514 d n}
    (h : K.CombinatoricsGraphNs1010) {q : Nat.Primes} {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.coreArithmeticDef_152 * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.mvpolyPolyFinrankDef 7 * K.J := by
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rwa [div_pow, one_pow, ← pow_mul]
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hQ := (h.core_arithmetic_le_lem_914 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.coreArithmeticDef_152 * K.J) :=
        mul_le_mul hs hr (mul_nonneg diff_on_diff_exists_lem_8 hr0) (by positivity)
    _ = K.mvpolyPolyFinrankDef 7 * K.J := by
        rw [K.core_arithmetic_eq_lem_1796, show (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q :     ℝ) ^ 7 by ring]
        field_simp

private theorem core_arithmetic_le_lem_6408 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι] {K : CombinatoricsGraphNs514 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    {a : CoreArithmeticLawsNs2 K dep τ} (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) {T T' : A.M.Sub Unit}
    {U : primeZmodDef_32 A n (MatrixLinearNs1586 dep)} (hT : a.CombinatoricsGraphNs180 T U (1 / (K.Q : ℝ) ^ 32) 3)
    (hT' : a.CombinatoricsGraphNs180 T' U (1 / (K.Q : ℝ) ^ 32) 3) : ConvexMeasureNs2062.convexMeasureDef_34 T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := h.core_arithmetic_le_lem_5590 (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have h_le_hyp_4054 : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    one_div_le_one_div_of_le (h.core_arithmetic_le_lem_914 32) (h.core_arithmetic_le_lem_2596 (by norm_num))
  have h_le_hyp_10858 := h.core_arithmetic_le_lem_2876 zero_le_one (i := 30) (j := 32) (by norm_num)
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := by positivity
  linarith [hT.combinatorics_graph_le_lem_2000 h hs hT' hc]

namespace CoreArithmeticLawsNs2.CoreArithmeticNs64
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : CombinatoricsGraphNs514 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : CoreArithmeticLawsNs2 K dep τ}
  (V : a.CoreArithmeticNs64)

theorem core_arithmetic_le_lem_246 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) (z : ι → ℤ)
    (x : ArtinGaloisJoinNs (G.CoreArithmeticModNs dep (ι → ℤ))) (hz : a.MatrixLinearNs106 z) (hx : x.CoreArithmeticNs186 a.IsCoreArithmeticEqPred2242)
    (hw : absDef_456 x ≤ K.Q) : a.logPrimeDef_4 z (x.eval V.matrixDef_172) ≤ K.mvpolyPolyFinrankDef 2 * K.J := by
  obtain ⟨h_step_hyp_38392, IsPolyCoeffNatDegLePred6, h_eq_hyp_2968⟩ := V.core_arithmetic_prop_lem_664 h hs x hx hw
  set T := x.eval V.matrixDef_172
  set g := a.move z
  set y : A.M.F := ((1 : ℕ) : ℝ≥0) • FilteredRingGrading.propIndicator T
  have hy : K.PolynomialRingsNs1056 y := (CombinatoricsGraphNs514.core_arithmetic_prop_lem_1408 h 1 h_step_hyp_38392 IsPolyCoeffNatDegLePred6 h.convex_measure_le_lem_3906
    ((CombinatoricsGraphNs514.core_arithmetic_eq_lem_11552 h).mono h zero_le_one)).1
  have h_coeff_eq_hyp_48 : CoreArithmeticNs60.IsMvpolyPolyPropPred200 K.level a.frame (g⁻¹ • y) (1 / (K.Q : ℝ) ^ 15) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    refine combinatorics_graph_prop_lem_216 K.level a.val_fld_160.1 (a.combinatorics_graph_eq_lem_1886 z hz) ?_
    refine CoreArithmeticNs60.core_arithmetic_eq_lem_9356 core_arithmetic_eq_lem_12288 K.level a.frame y _ _ _ _ _ _ (h_eq_hyp_2968 1)
      (by norm_num) (by linarith [h.normDef_24.1]) ?_
    exact mul_le_mul_of_nonneg_right (h.core_arithmetic_le_lem_2596 (by norm_num)) h.core_arithmetic_le_lem_5734
  have htop := a.top _ _ (hy.smul h g⁻¹) (by positivity) h_coeff_eq_hyp_48
  have hΛ : (A.pl a.q).convex_measure_eq_lem_7024 (g • a.Λ) = 0 := (A.witt_subspace_eq_lem_2598 a.q g a.Λ).1.trans a.convex_measure_eq_lem_7024
  have h_sum_hyp_218 := (CoreArithmeticNs2618.core_arithmetic_eq_lem_21036.core_arithmetic_eq_lem_2864 A d a.q g a.Λ).2.2.1 _ (hy.smul h g⁻¹).1
  rw [show A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g (g⁻¹ • y) = y from smul_inv_smul g y,
    (CoreArithmeticNs2618.core_arithmetic_eq_lem_21036.abs_eq_zero_lem_246 A d a.q _ hΛ).1] at h_sum_hyp_218
  have hn : norm_integral_eq_of_measurable_lem (g⁻¹ • y).matrix_linear_eq_lem_3254 ≤ 1 := by
    rw [CombinatoricsGraphNs514.core_arithmetic_eq_lem_25076 g⁻¹ hy.1, FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_6884]
    simpa using core_arithmetic_le_of_prime_lem_18 A a.q T
  have matrix_eq_zero_lem_168 := h.core_arithmetic_le_lem_4924
  have e₁ : K.mvpolyPolyFinrankDef 10 * K.J * norm_integral_eq_of_measurable_lem (g⁻¹ • y).matrix_linear_eq_lem_3254 ≤ K.mvpolyPolyFinrankDef 10 * K.J :=
    mul_le_of_le_one_right (mul_pos (h.core_arithmetic_le_lem_6698 10) matrix_eq_zero_lem_168).le hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.coreArithmeticDef_152 * K.J * (1 / (K.Q : ℝ) ^ 15) = K.mvpolyPolyFinrankDef 4 * K.J := by
    have := (h.core_arithmetic_le_lem_914 4).ne'
    rw [K.core_arithmetic_eq_lem_1796, show (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 11 * (K.Q : ℝ) ^ 4 by ring]
    field_simp
  have e₃ : K.mvpolyPolyFinrankDef 10 + K.mvpolyPolyFinrankDef 4 + K.mvpolyPolyFinrankDef 40 ≤ K.mvpolyPolyFinrankDef 2 := by
    linarith [h.core_arithmetic_le_lem_1632 (i := 4) (j := 10) (by norm_num),
      h.core_arithmetic_le_lem_1632 (i := 4) (j := 40) (by norm_num),
      h.core_arithmetic_le_lem_548 (i := 2) (j := 4) (by norm_num), h.core_arithmetic_le_lem_6698 4]
  have e₄ := mul_le_mul_of_nonneg_right e₃ matrix_eq_zero_lem_168.le
  simp only [Nat.cast_one, NNReal.coe_one, one_mul] at h_sum_hyp_218
  change CoreArithmeticNs2618.logPrimeDef_4 d a.q (g • a.Λ) T ≤ _
  linarith

theorem core_arithmetic_le_lem_5146 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ)
    (z : ι → ℤ) (x : G.CoreArithmeticModNs dep (ι → ℤ)) (hz : a.MatrixLinearNs106 z) (hx : a.IsCoreArithmeticEqPred2242 x)
    (h_mem_hyp_3830 : x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ IsExpAbsExistsPred14 K a.q a.val_fld_5054 x.y)) :
    -(K.mvpolyPolyFinrankDef 2 * K.J) ≤ a.logPrimeDef_4 z (V.matrixDef_172 x) := by
  obtain ⟨hxa, hW⟩ := hx
  set T₀ := (V.rep x.s x.t).step (V.level x.s x.t x.β)
  have h_step_hyp_62602 : -(K.mvpolyPolyFinrankDef 4 * K.J) ≤ CoreArithmeticNs2618.logPrimeDef_4 d a.q a.Λ T₀ := V.prop_fld_106 _ _ _
      hW.1
  have h_step_hyp_52470 : a.MatrixLinearNs106 0 := fun l => by
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have matrix_linear_le_lem_796 : ∀ T, CoreArithmeticNs2618.primeDef_246 A (a.move 0) T = T := fun T => by
    rw [a.combinatorics_graph_eq_lem_5764]
    exact A.act.one Unit T
  have matrix_linear_mem_lem_1702 := V.combinatorics_graph_le_lem_1418 h hs
  have val_fld_2864 := matrix_linear_mem_lem_1702 (a.move 0) 0 x.s x.t (V.level x.s x.t x.β) hW (a.combinatorics_graph_eq_lem_1886 0 h_step_hyp_52470)
  simp only [matrix_linear_le_lem_796] at val_fld_2864
  have hinv : ∀ g : SchemesCurvesNs400, CoreArithmeticNs2618.logPrimeDef_4 d a.q (g • a.Λ) (CoreArithmeticNs2618.primeDef_246 A g T₀) =
      CoreArithmeticNs2618.logPrimeDef_4 d a.q a.Λ T₀ :=
    fun g => (CoreArithmeticNs2618.core_arithmetic_eq_lem_21036.core_arithmetic_eq_lem_2864 A d a.q g a.Λ).2.1 T₀ val_fld_2864.1.1
  have IsPolyCoeffNatDegLePred6 : ∀ g : SchemesCurvesNs400, d.deg (CoreArithmeticNs2618.primeDef_246 A g T₀) = d.deg T₀ :=
      fun g => d.act g T₀ val_fld_2864.1.1
  have matrix_eq_zero_lem_168 := h.core_arithmetic_le_lem_4924
  have hsum : K.mvpolyPolyFinrankDef 4 + K.mvpolyPolyFinrankDef 7 + K.mvpolyPolyFinrankDef 10 ≤ K.mvpolyPolyFinrankDef 2 := by
    linarith [h.core_arithmetic_le_lem_1632 (i := 4) (j := 7) (by norm_num),
      h.core_arithmetic_le_lem_1632 (i := 4) (j := 10) (by norm_num),
      h.core_arithmetic_le_lem_548 (i := 2) (j := 4) (by norm_num), h.core_arithmetic_le_lem_6698 4]
  have h_eq_hyp_7076 := mul_le_mul_of_nonneg_right hsum matrix_eq_zero_lem_168.le
  have h7 := mul_pos (h.core_arithmetic_le_lem_6698 7) matrix_eq_zero_lem_168
  have h_step_hyp_48100 := mul_pos (h.core_arithmetic_le_lem_6698 10) matrix_eq_zero_lem_168
  change -(K.mvpolyPolyFinrankDef 2 * K.J) ≤ CoreArithmeticNs2618.logPrimeDef_4 d a.q (a.move z • a.Λ)
      (CoreArithmeticNs2618.primeDef_246 A (a.move x.y) T₀)
  rcases h_mem_hyp_3830 with hy | ⟨hy, hst⟩ | ⟨h_step_hyp_21172, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩
  · rw [hy, hinv]
    linarith
  · rw [hy, matrix_linear_le_lem_796]
    have hd := core_arithmetic_le_lem_6408 h hs ((matrix_linear_mem_lem_1702 (a.move z) z x.s x.t (V.level x.s x.t x.β) hW
      (a.combinatorics_graph_eq_lem_1886 z hz)).2 hst) (val_fld_2864.2 hst)
    have hc := log_le_of_prime_lem_24 d ((A.witt_subspace_eq_lem_2598 a.q (a.move z) a.Λ).1.trans a.convex_measure_eq_lem_7024)
      (IsPolyCoeffNatDegLePred6 (a.move z)).symm
    rw [hinv] at hc
    have hdist : dist (a.move z • a.Λ) Chain2.o = dist a.Λ Chain2.o := by
      calc dist (a.move z • a.Λ) Chain2.o
          = dist (a.move z • a.Λ) (a.move z • (Chain2.o : A.X a.q)) := by
            rw [(A.witt_subspace_eq_lem_2598 a.q (a.move z) Chain2.o).2]
        _ = dist a.Λ Chain2.o := dist_smul _ _ _
    have hm := log_le_of_prime_lem_20 h hd (r := dist (a.move z • a.Λ) Chain2.o) dist_nonneg
      (by rw [hdist]; exact a.IsSumZmodLePred8)
    linarith
  · rw [h_step_hyp_21172, a.combinatorics_graph_eq_lem_5764, one_smul]
    obtain ⟨g, h_step_hyp_36600, hoff⟩ := a.small x.y polynomial_rings_eq_of_mvpoly_poly_lem_560
    have hd := core_arithmetic_le_lem_6408 h hs (matrix_linear_mem_lem_1702 g x.y x.s x.t (V.level x.s x.t x.β) hW hoff).1
      (matrix_linear_mem_lem_1702 (a.move x.y) x.y x.s x.t (V.level x.s x.t x.β) hW (a.combinatorics_graph_eq_lem_1886 x.y hxa)).1
    have hc := log_le_of_prime_lem_24 d a.convex_measure_eq_lem_7024 ((IsPolyCoeffNatDegLePred6 (a.move x.y)).trans (IsPolyCoeffNatDegLePred6 g).symm)
    have hm := log_le_of_prime_lem_20 h hd (r := dist a.Λ Chain2.o) dist_nonneg a.IsSumZmodLePred8
    have matrix_linear_mem_of_ideal_lem_42 := (abs_le.1 ((CoreArithmeticNs2618.core_arithmetic_eq_lem_21036.lipschitz A d a.q a.Λ (g • a.Λ) a.convex_measure_eq_lem_7024
      ((A.witt_subspace_eq_lem_2598 a.q g a.Λ).1.trans a.convex_measure_eq_lem_7024)).1 (CoreArithmeticNs2618.primeDef_246 A g T₀))).1
    rw [hinv, dist_comm] at matrix_linear_mem_of_ideal_lem_42
    linarith

end CoreArithmeticLawsNs2.CoreArithmeticNs64

end ExplicitBounds.CoreArithmeticNs3364

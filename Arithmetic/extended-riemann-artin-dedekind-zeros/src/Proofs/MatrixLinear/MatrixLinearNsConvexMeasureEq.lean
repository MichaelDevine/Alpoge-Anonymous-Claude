module

public import Proofs.MatrixLinear.AnalyticZeroFreeConvexMeasureNe
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeMatrixLinearEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2196CoreArithmetic2004
public import Proofs.MatrixLinear.ConvexMeasureNs1308MatrixLinearLePart2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.MatrixLinearNs

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.CombinatoricsGraphNs730

def convex_measure_eq_lem_7126 (w : AnalyticZeroFree.CombinatoricsGraphNs232) {m : ℕ} (D : ConvexMeasureNs2026.Data2 w.A.M m) (T : ℝ) : ℝ :=
  2 * D.PolynomialRingsNs1248 * (∑ v, w.d.D (D.z v) + 2000 * (D.PolynomialRingsNs1248 : ℝ) ^ 2 * (T ^ 2 + Real.log (2 * D.PolynomialRingsNs1248)))

def logPrimeSumDef_6 (w : AnalyticZeroFree.CombinatoricsGraphNs232) {m : ℕ} (D : ConvexMeasureNs2026.Data2 w.A.M m) (T : ℝ) : ℝ :=
  ∑ v, w.d.D (D.z v) + (D.PolynomialRingsNs1248 : ℝ) ^ 2 * T ^ 2 + 2000 * (D.PolynomialRingsNs1248 : ℝ) ^ 2 * (T ^ 2 + Real.log (2 * D.PolynomialRingsNs1248))

private theorem matrix_linear_ne_of_prime_zmod_lem_2 (P : Nat.Primes) {a b : ℤ} (h : (a : ZMod P) ≠ (b : ZMod P)) :
    (a : PrimeZmodPrimeStruct P) ≠ (b : PrimeZmodPrimeStruct P) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  intro hab
  apply h
  apply (algebraMap (ZMod P) (PrimeZmodPrimeStruct P)).injective
  simpa [map_intCast] using hab

private theorem inj_prop_of_prime_lem_4 (P : Nat.Primes) {m : ℕ} {cs : Fin m → ℤ}
    (hinj : Function.Injective (fun v => (cs v : ZMod P))) : Function.Injective (primePrimeDef_10 P cs) := by
  intro a b hab
  by_contra coeff_ne_zero_of_val_lem
  exact matrix_linear_ne_of_prime_zmod_lem_2 P (fun h => coeff_ne_zero_of_val_lem (hinj h)) (OnePoint.coe_injective hab)

private theorem log_le_lem_784 {H R : ℕ} {T : ℝ} (hH : 1 ≤ H) (h_log_le_hyp_44 : Real.log H ≤ T ^ 2) (hR : 1 ≤ R) :
    Real.log (2 * H * R) ≤ T ^ 2 + Real.log (2 * R) := by
  have h_norm_lt_hyp_74 : (0 : ℝ) < H := by exact_mod_cast hH
  have h_lt_hyp_346 : (0 : ℝ) < R := by exact_mod_cast hR
  rw [show (2 : ℝ) * H * R = H * (2 * R) by ring, Real.log_mul h_norm_lt_hyp_74.ne' (by positivity)]
  linarith

private theorem log_le_lem_410 {H R : ℕ} {T : ℝ} (hH : 1 ≤ H) (h_log_le_hyp_44 : Real.log H ≤ T ^ 2) :
    (R : ℝ) ^ 2 * Real.log (2 * H * R) ≤ (R : ℝ) ^ 2 * (T ^ 2 + Real.log (2 * R)) := by
  rcases Nat.eq_zero_or_pos R with h0 | hpos
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (log_le_lem_784 hH h_log_le_hyp_44 hpos) (by positivity)

private theorem core_arithmetic_eq_of_coprime_lem_28 (w : AnalyticZeroFree.CombinatoricsGraphNs232) {m : ℕ} (D : ConvexMeasureNs2026.Data2 w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = convexMeasureDef_306 (cs v)) (hfin : ∀ v, w.A.ConvexMeasureReductionNs2 (D.z v)) {T : ℝ}
    (diff_on_diff_exists_lem_8 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) :
    ∃ E : MatrixLinearNs110.WittSubspaceNs624 w.A m, E.toData2 = D ∧ (∀ v, E.submoduleZmodDef_2 v = !![1, -cs v; 0, 1]) ∧ 1 ≤ E.H ∧
      Real.log E.H ≤ T ^ 2 := by
  classical
  let submoduleZmodDef_2 : Fin m → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![1, -cs v; 0, 1]
  let CoreArithmeticNs2000 : ℕ := Finset.univ.sup (fun v => (cs v).natAbs) + 1
  refine ⟨MatrixLinearNs110.WittSubspaceNs624.mk D submoduleZmodDef_2 ?_ ?_ hfin CoreArithmeticNs2000 ?_, rfl, fun v => rfl, ?_, ?_⟩
  · intro v
    rw [hg v]
    ext i l
    fin_cases i <;> fin_cases l <;> simp [submoduleZmodDef_2, convexMeasureDef_306, matrixMatrixDef_262]
  · intro v
    simp [submoduleZmodDef_2, Matrix.det_fin_two]
  · intro v
    unfold matrixMatrixDef_2
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, l⟩ := q
    have core_arithmetic_eq_lem_15176 : (cs v).natAbs ≤ Finset.univ.sup (fun v => (cs v).natAbs) :=
      Finset.le_sup (f := fun v => (cs v).natAbs) (Finset.mem_univ v)
    fin_cases i <;> fin_cases l <;> simp [submoduleZmodDef_2] <;> omega
  · simp [CoreArithmeticNs2000]
  · show Real.log ((Finset.univ.sup (fun v => (cs v).natAbs) + 1 : ℕ) : ℝ) ≤ T ^ 2
    rcases (Finset.univ : Finset (Fin m)).eq_empty_or_nonempty with h0 | coeff_ne_zero_of_val_lem
    · rw [h0, Finset.sup_empty]
      simp only [bot_eq_zero', zero_add, Nat.cast_one, Real.log_one]
      positivity
    · obtain ⟨v, -, core_arithmetic_eq_lem_15176⟩ := Finset.exists_mem_eq_sup _ coeff_ne_zero_of_val_lem (fun v => (cs v).natAbs)
      rw [core_arithmetic_eq_lem_15176]
      have h1 : ((((cs v).natAbs + 1 : ℕ)) : ℝ) = 1 + |(cs v : ℝ)| := by
        push_cast
        rw [Nat.cast_natAbs, Int.cast_abs]
        ring
      rw [h1]
      exact diff_on_diff_exists_lem_8 v

private theorem convex_measure_prop_lem_1652 {A : MatrixLinearNs110} {m : ℕ} (D : ConvexMeasureNs2026.Data2 A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = convexMeasureDef_306 (cs v)) (s : ℤ) (hs : ∀ v, s ≠ cs v) : D.MatrixLinearNs2764 ((s : ℚ), 1) := by
  refine ⟨by simp [Prod.ext_iff], fun v => ?_⟩
  have h : (s : ℚ) - cs v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs v)
  intro h'
  apply h
  simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, hg v, convexMeasureDef_306] at h'
  simp at h'
  linear_combination h'

open Classical in
theorem matrix_linear_eq_of_log_inj_lem (w : AnalyticZeroFree.CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) {m : ℕ} (D : ConvexMeasureNs2026.Data2 w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = convexMeasureDef_306 (cs v)) (hfin : ∀ v, w.A.ConvexMeasureReductionNs2 (D.z v)) {T : ℝ}
    (diff_on_diff_exists_lem_8 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) {K : ℝ} (hK : 0 < K) :
    ω.ConvexMeasureNs2124 (convex_measure_eq_lem_7126 w D T / (K * ω.Λ)) fun P =>
      Function.Injective (fun v => (cs v : ZMod P)) → (∀ v, (cs v : ZMod P) ≠ (s : ZMod P)) →
      ∀ z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F, (∀ v, z (primePrimeDef_10 P cs v) = w.A.primeDef_126 P (D.z v)) →
        dist (w.A.primeDef_126 P (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)))
          (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (primePrimeDef_10 P cs)) z ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) ^ 2 ≤
            4 * D.PolynomialRingsNs1248 * K := by
  classical
  obtain ⟨E, hE, h_ne_zero_hyp_186, h_le_hyp_1782, h_log_le_hyp_44⟩ := core_arithmetic_eq_of_coprime_lem_28 w D cs hg hfin diff_on_diff_exists_lem_8
  subst hE
  obtain ⟨IsSumPrimeExistsPred2, h_step_hyp_11650, hsum, h_step_hyp_26672⟩ := w.witt_subspace_eq_of_mvpoly_poly_lem_350.goodReduction E
  have hbound : ∑ P ∈ ω.S, IsSumPrimeExistsPred2 P * Real.log P ≤ convex_measure_eq_lem_7126 w E.toData2 T := by
    refine (hsum ω.S).trans ?_
    unfold convex_measure_eq_lem_7126
    have h2 := log_le_lem_410 (R := E.PolynomialRingsNs1248) h_le_hyp_1782 h_log_le_hyp_44
    have h3 : 0 ≤ 2 * (E.PolynomialRingsNs1248 : ℝ) * 2000 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    nlinarith [h4]
  have hM := ConvexMeasureNs10.core_arithmetic_lt_of_log_prime_lem ω IsSumPrimeExistsPred2 h_step_hyp_11650 hK hbound
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω hM le_rfl ?_
  intro P _ hPK hinj hsne z hz
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hnd := inj_prop_of_prime_lem_4 P hinj
  have artin_galois_le_lem_3434 : ∀ v, mvpolyPolySumDef_34 (E.submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (primePrimeDef_10 P cs v)) = 0 := by
    intro v
    simp [mvpolyPolySumDef_34, h_ne_zero_hyp_186 v, ConvexMeasureNs2026.IsConvexMeasureExistsPred2, primePrimeDef_10]
  have h_le_hyp_532 : ∀ v, s ≠ cs v := fun v h => hsne v (by rw [h])
  obtain ⟨E', h_exp_le_hyp_114⟩ := E.convex_measure_exists_of_prime_lem_4 P (matrix_linear_dvd_of_prime_inj_lem E P (primePrimeDef_10 P cs) hnd artin_galois_le_lem_3434)
  have h1 : convexMeasureDef_844 (P : ℕ) (Finset.univ.image (primePrimeDef_10 P cs)) z ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) =
      E'.matrixLinearDef_38.convex_measure_eq_lem_120 (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) := by
    refine convex_measure_eq_lem_7620 (P : ℕ) (Finset.univ.image (primePrimeDef_10 P cs)) z _ E' (primePrimeDef_10 P cs) ?_ ?_ ?_
    · intro v; simp
    · intro v
      have := artin_galois_le_lem_3434 v
      simp only [mvpolyPolySumDef_34] at this
      simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, h_exp_le_hyp_114.1 v, matrixMatrixDef_262, Matrix.map_apply]
      exact this
    · intro v; rw [h_exp_le_hyp_114.2.1 v, hz v]
  have h_step_hyp_20590 : E'.MatrixLinearNs2764 (((s, (1 : ℤ)) : ℤ × ℤ).1, ((s, (1 : ℤ)) : ℤ × ℤ).2) := by
    refine ⟨by simp [Prod.ext_iff], fun v => ?_⟩
    intro h'
    apply matrix_linear_ne_of_prime_zmod_lem_2 P (fun h => hsne v h.symm)
    simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, h_exp_le_hyp_114.1 v, matrixMatrixDef_262, Matrix.map_apply, h_ne_zero_hyp_186 v] at h'
    simp at h'
    linear_combination h'
  have hd := (h_step_hyp_26672 P E' h_exp_le_hyp_114).2 (s, 1) h_step_hyp_20590
  have hq : primeDef (s, 1) = ((s : ℚ), 1) := by simp [primeDef]
  rw [hq, ← ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 E.toData2 (convex_measure_prop_lem_1652 E.toData2 cs hg s h_le_hyp_532)] at hd
  have matrix_linear_exists_lem_288 : ConvexMeasureNs2026.IsConvexMeasureExistsPred2 ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) = ((s : PrimeZmodPrimeStruct P), 1) := by simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2]
  have h_step_hyp_33012 : E'.MatrixLinearNs2764 ((s : PrimeZmodPrimeStruct P), 1) := by simpa using h_step_hyp_20590
  rw [h1, matrix_linear_exists_lem_288, ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 E' h_step_hyp_33012]
  have hd' : dist (w.A.primeDef_126 P (E.toData2.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1))) (E'.convex_measure_eq_lem_120 ((s : PrimeZmodPrimeStruct P), 1)) ^ 2 ≤
      4 * E.PolynomialRingsNs1248 * IsSumPrimeExistsPred2 P := by simpa using hd
  refine hd'.trans ?_
  have := h_step_hyp_11650 P
  have h_eq_hyp_1778 : (0 : ℝ) ≤ 4 * E.PolynomialRingsNs1248 := by positivity
  nlinarith [hPK.le]

theorem matrix_linear_prop_of_log_abs_lem_4 (w : AnalyticZeroFree.CombinatoricsGraphNs232) {m : ℕ} (D : ConvexMeasureNs2026.Data2 w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = convexMeasureDef_306 (cs v)) (hfin : ∀ v, w.A.ConvexMeasureReductionNs2 (D.z v)) {T : ℝ}
    (diff_on_diff_exists_lem_8 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (h_step_hyp_59286 : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2) (h_eq_hyp_8354 : ∑ v, (D.z v).integrable_integral_eq_of_tendsto_lem = 0) :
    IsRat w.d (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) D.PolynomialRingsNs1248 (logPrimeSumDef_6 w D T) := by
  obtain ⟨E, hE, h_ne_zero_hyp_186, h_le_hyp_1782, h_log_le_hyp_44⟩ := core_arithmetic_eq_of_coprime_lem_28 w D cs hg hfin diff_on_diff_exists_lem_8
  subst hE
  have hoff := convex_measure_prop_lem_1652 E.toData2 cs hg s hs
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := hoff.1
  refine ⟨MatrixLinearNs110.convex_measure_prop_lem_1248 E.toData2 E.fin hp0, ?_, ?_, ?_⟩
  · rw [ConvexMeasureNs2026.Data2.sum_eq_lem_2154 E.toData2 hp0]; exact h_eq_hyp_8354
  · exact PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308.matrix_linear_le_lem_470 (ConvexMeasureNs2026.Data2.convex_measure_eq_lem_882 E.toData2 hp0)
  · have hfh := w.witt_subspace_eq_of_mvpoly_poly_lem_350.val_fld_4722 E (s, 1) isCoprime_one_right (by simpa [primeDef] using hoff)
    have hq : primeDef (s, 1) = ((s : ℚ), 1) := by simp [primeDef]
    rw [hq] at hfh
    rw [ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 E.toData2 hoff]
    have h_eq_hyp_7622 : ht (s, 1) ≤ T ^ 2 := by
      unfold ht
      refine le_trans ?_ h_step_hyp_59286
      apply Real.log_le_log (by simp)
      simp only [Int.natAbs_one]
      rw [Nat.cast_max]
      refine max_le ?_ ?_
      · rw [Nat.cast_natAbs, Int.cast_abs]; linarith
      · simp
    have h2 := log_le_lem_410 (R := E.PolynomialRingsNs1248) h_le_hyp_1782 h_log_le_hyp_44
    have h5 : (E.PolynomialRingsNs1248 : ℝ) ^ 2 * ht (s, 1) ≤ (E.PolynomialRingsNs1248 : ℝ) ^ 2 * T ^ 2 :=
      mul_le_mul_of_nonneg_left h_eq_hyp_7622 (by positivity)
    unfold logPrimeSumDef_6
    nlinarith [h2, h5]

theorem matrix_linear_eq_of_prime_zmod_lem_2 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (P : Nat.Primes) [Fact (P : ℕ).Prime] (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) (Y : (w.core P).W'.M.F) :
    tensorLiouvilleDef_126 (zmodDef_6 (P : ℕ) C Z r) Y = tensorLiouvilleDef_126 (convexMeasureDef_844 (P : ℕ) (C.map (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)))
      (fun t => (w.core P).convexMeasureDef_4 (Z (Function.invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)) t)))
        (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ) r)) ((w.core P).convexMeasureDef_4 Y) := by
  rw [← ((w.core P).convex_measure_eq_lem_6734 (zmodDef_6 (P : ℕ) C Z r) Y).1]
  unfold zmodDef_6 Core.convexMeasureDef_4
  rw [convex_measure_prop_lem_1358]

open Classical in
theorem matrix_linear_prop_of_log_abs_lem_6 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) {m : ℕ} (D : ConvexMeasureNs2026.Data2 w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = convexMeasureDef_306 (cs v)) (hfin : ∀ v, w.A.ConvexMeasureReductionNs2 (D.z v)) {T : ℝ}
    (diff_on_diff_exists_lem_8 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (h_step_hyp_59286 : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2) (h_eq_hyp_8354 : ∑ v, (D.z v).integrable_integral_eq_of_tendsto_lem = 0)
    {y : w.A.M.F} {R B e : ℝ} (hy : w.ConvexMeasureNs14 y R B e) {δ S K ε b : ℝ} (hδ : 0 < δ)
    (hS : (D.PolynomialRingsNs1248 : ℝ) + 2 * δ ≤ S) (hS' : R + 2 * δ ≤ S) (hK : 0 < K)
    (h : ω.ConvexMeasureNs2124 ε fun P => Function.Injective (fun v => (cs v : ZMod P)) ∧ (∀ v, (cs v : ZMod P) ≠ (s : ZMod P)) ∧
      ∀ z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F, (∀ v, z (primePrimeDef_10 P cs v) = w.A.primeDef_126 P (D.z v)) →
        b ≤ tensorLiouvilleDef_126 (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (primePrimeDef_10 P cs)) z ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) (w.A.primeDef_126 P y))
    (hε : ε + convex_measure_eq_lem_7126 w D T / (K * ω.Λ) + (logPrimeSumDef_6 w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    b - √(4 * D.PolynomialRingsNs1248 * K) * norm_integral_eq_of_measurable_lem y - ((norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) + norm_integral_eq_of_measurable_lem y) * (2 * (e + 4 * δ) + √(8 * S * K)) +
      (2 * (e + 4 * δ) + √(8 * S * K)) ^ 2 / 2) ≤ tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) y := by
  classical
  have h_eq_hyp_8846 := matrix_linear_prop_of_log_abs_lem_4 w D cs hg hfin diff_on_diff_exists_lem_8 s hs h_step_hyp_59286 h_eq_hyp_8354
  have hx : w.ConvexMeasureNs14 (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) D.PolynomialRingsNs1248 (logPrimeSumDef_6 w D T) 0 := ⟨_, h_eq_hyp_8846, by simp⟩
  have h_step_hyp_47996 := matrix_linear_eq_of_log_inj_lem w ω D cs hg hfin diff_on_diff_exists_lem_8 s hK
  have hM := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω h h_step_hyp_47996
  have hb : ω.ConvexMeasureNs2124 (ε + convex_measure_eq_lem_7126 w D T / (K * ω.Λ)) fun P =>
      b - √(4 * D.PolynomialRingsNs1248 * K) * norm_integral_eq_of_measurable_lem y ≤ tensorLiouvilleDef_126 (w.A.primeDef_126 P (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1))) (w.A.primeDef_126 P y) := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω hM le_rfl ?_
    rintro P - ⟨⟨hinj, hsne, polynomial_rings_le_of_mvpoly_poly_lem_152⟩, hnr⟩
    have hnd := inj_prop_of_prime_lem_4 P hinj
    let z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F :=
      Function.extend (primePrimeDef_10 P cs) (fun v => w.A.primeDef_126 P (D.z v)) 0
    have hz : ∀ v, z (primePrimeDef_10 P cs v) = w.A.primeDef_126 P (D.z v) := fun v => hnd.extend_apply _ _ v
    have h1 := polynomial_rings_le_of_mvpoly_poly_lem_152 z hz
    have h2 := hnr hinj hsne z hz
    have hdist := Real.abs_le_sqrt h2
    rw [abs_of_nonneg dist_nonneg] at hdist
    have h3 := abs_le_lem_896 (w.A.primeDef_126 P y) (w.A.primeDef_126 P (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)))
      (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (primePrimeDef_10 P cs)) z ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)))
    rw [MatrixLinearNs110.convex_measure_eq_lem_3584, convex_measure_eq_lem_500 (w.A.primeDef_126 P y), convex_measure_eq_lem_500 (w.A.primeDef_126 P y)] at h3
    have h4 := mul_le_mul_of_nonneg_left hdist (convex_measure_eq_zero_lem_728 y)
    have h5 := (abs_le.mp h3).1
    nlinarith [h1, h4, h5]
  have hB0 : 0 ≤ B := by
    obtain ⟨y₀, hy₀, -⟩ := hy
    exact (ConvexMeasureNs62.convex_measure_eq_zero_lem_348 w.d hy₀.fin).trans hy₀.ht
  have hF0 : 0 ≤ logPrimeSumDef_6 w D T := (ConvexMeasureNs62.convex_measure_eq_zero_lem_348 w.d h_eq_hyp_8846.fin).trans h_eq_hyp_8846.ht
  have hS0 : 0 ≤ S := by have := Nat.cast_nonneg (α := ℝ) D.PolynomialRingsNs1248; linarith
  have h_le_hyp_94 : 0 < K * ω.Λ := mul_pos hK ω.val_fld_550
  have h_abs_hyp_36 : 0 ≤ (logPrimeSumDef_6 w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) := by
    apply div_nonneg _ h_le_hyp_94.le
    have : 0 ≤ 2000 * S * (2 * S / δ) := by positivity
    linarith
  have prop_fld_734 : ε + convex_measure_eq_lem_7126 w D T / (K * ω.Λ) < 1 := by linarith
  have hD := ArtinDedekindLSeries.PolynomialRingsNs34.CoreArithmeticNs2196.core_arithmetic_prop_lem_2004 w hx hy hδ hS hS' hK ω hb prop_fld_734 hε
  rw [zero_add] at hD
  linarith [hD]

end ArtinDedekindLSeries.PolynomialRingsNs34.MatrixLinearNs

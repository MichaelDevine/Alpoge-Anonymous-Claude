import Proofs.AbelianHeights.RelativeFormConvexMeasureNs1172
import Proofs.CoreArithmetic.CoreArithmeticNs500CoreArithmeticLt

namespace CoreArithmeticNs2522.RelativeForm

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix SchemesCurvesGaloisNs4 NumberField Height Module PolynomialRingsNs1366 AbelianHeightsNs4 Arithmetic2.AbelianHeights.RelativeForm
open scoped Polynomial AlgebraicGeometry

namespace ArtinGaloisNs1392

theorem artin_galois_eq_lem_9394 {c : AlgebraicNumbers} {n : ℕ} (h : IsMvpolyPolyExistsPred82 c n) (a : ℕ) : IsMvpolyPolyExistsPred82 c (a * n) := by
  obtain ⟨c', hc', e⟩ := h
  exact ⟨a * c', (isIntegral_natCast a).mul hc', by rw [Nat.cast_mul, ← e]; ring⟩

theorem artin_galois_prop_lem_1092 [Algebra AlgebraicNumbers ℂ] {W ι : Type} [Add W] [Fintype ι] {p : W → ι → ℂ} {n : ℕ}
    (h : IsSumExistsPred120 p n) (k : ℕ) : IsSumExistsPred120 p (n * k) := by
  obtain ⟨S, T, hS, hT, h⟩ := h
  refine ⟨S, fun t a => k * T t a, hS, fun t a => (isIntegral_natCast k).mul (hT t a), fun b c => ?_⟩
  obtain ⟨y, h1, h2⟩ := h b c
  refine ⟨y, h1, fun t => ?_⟩
  rw [Nat.cast_mul, mul_comm (n : ℂ), mul_assoc, h2 t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, mul_assoc]

theorem artin_galois_prop_of_mvpoly_poly_lem_182 [Algebra AlgebraicNumbers ℂ] {W ι : Type} {G : ℕ} {p : W → ι → ℂ} {f : Option (Fin G) → ι}
    {L : AlgClosureLoc10} {δ n : ℕ} {u₀ : Fin G → ℤ} {l : ι → MvPolynomial (Fin G) AlgebraicNumbers}
    {Φ : ι → (MvPolynomial (Fin G) AlgebraicNumbers)[X]}
    (h : Arithmetic2.AbelianHeights.RelativeForm.PolynomialRingsNs504 p f L δ n u₀ l Φ) (a : ℕ) :
    Arithmetic2.AbelianHeights.RelativeForm.PolynomialRingsNs504 p f L δ (a * n) u₀ l Φ := by
  intro i
  obtain ⟨⟨mvpolyPolyDef_182, de, mvpoly_poly_weighted_homog_le_lem_2, le, r, s, q, hrs, e, val_iff_lem_160⟩, ev⟩ := h i
  exact ⟨⟨mvpolyPolyDef_182, de, mvpoly_poly_weighted_homog_le_lem_2, artin_galois_eq_lem_9394 le a, r, s, q, hrs, e, artin_galois_eq_lem_9394 val_iff_lem_160 a⟩, ev⟩

theorem artin_galois_eq_of_matrix_lem_2 {G M c : ℕ} (c₀ : 0 < c) (h : c * 4 = M) {Ω : Matrix (Fin G) (Fin G) ℂ} (h_step_hyp_61992 : Ω.IsSymm)
    (b : MatrixLinearNs1568 (Fin G) 4) : core_arithmetic_nonempty_lem 4 Ω 0 b = matrixMatrixDef_44 M Ω (CoreArithmeticNs500.IsCoreArithmeticLtPred70 c₀ h b) := by
  simp [matrixMatrixDef_44, core_arithmetic_nonempty_lem, matrixDef_10, CoreArithmeticNs500.core_arithmetic_ne_zero_lem_154, sym, matrix_linear_eq_lem_10374 h_step_hyp_61992, PolynomialRingsNs1402.torus_fourier_ne_zero_lem]

theorem log_height_exp_card_exists_lem (G : ℕ) : Fintype.card (MatrixLinearNs1568 (Fin G) 4) = 16 ^ G := by
  simp [Fintype.card_prod, ← mul_pow]

theorem witt_subspace_exists_lem_80 (hC : IsMvpolyPolyLogHeightExistsPred) {L : AlgClosureLoc10} [NumberField L] {κ : Type} [Finite κ] (y : κ → L) :
    ∃ d : L, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * y i) ∧ house (d * y i) ≤ Real.exp (2 * logHeight y) := by
  have := Fintype.ofFinite κ
  by_cases hy : y = 0
  · refine ⟨1, one_ne_zero, fun i => ?_⟩
    simp only [hy, Pi.zero_apply, mul_zero]
    exact ⟨isIntegral_zero, by simp [house]⟩
  · exact (hC L κ y).1 hy

theorem log_height_finrank_log_ne_zero_lem_4 [Algebra AlgebraicNumbers ℂ] (hA : IsMatrixNeZeroPred) (hC : IsMvpolyPolyLogHeightExistsPred) {G M : ℕ} {L : AlgClosureLoc10} [NumberField L]
    (z : WittSubspaceNs800 G M L) (hz : z.i = ArtinGaloisStruct12 L) (hM : 4 ∣ M) (M₀ : M ≠ 0) :
    ∃ m : ℕ, m ≠ 0 ∧ Real.log m ≤ 16 ^ G * (finrank ℚ L * (2 * logHeight z.y)) ∧
      IsSumExistsPred120 (matrixDef_636 z.Ω) (4 ^ G * m ^ 2) := by
  obtain ⟨c, rfl⟩ := hM
  have c₀ : 0 < c := Nat.pos_of_ne_zero fun h => M₀ (by rw [h])
  have e : c * 4 = 4 * c := mul_comm _ _
  obtain ⟨d, d₀, hd⟩ := witt_subspace_exists_lem_80 hC z.y
  let y : MatrixLinearNs1568 (Fin G) 4 → L := fun b => d * z.y (CoreArithmeticNs500.IsCoreArithmeticLtPred70 c₀ e b)
  have hy : ∀ b, IsIntegral ℤ (y b) ∧ house (y b) ≤ Real.exp (2 * logHeight z.y) := fun b => hd _
  obtain ⟨m, m₀, hm, log_height_le_lem_26⟩ := (hC L _ y).2 _ (by have := logHeight_nonneg z.y; positivity) hy
  refine ⟨m, m₀, by rw [log_height_exp_card_exists_lem] at hm; exact_mod_cast hm, hA G z.Ω (fun b => (y b : AlgebraicNumbers)) m z.absDef_314 ?_ fun b =>
    ⟨by simpa using (hy b).1.algebraMap (B := AlgebraicNumbers), fun h => log_height_le_lem_26 b fun h' => h (by simp [h'])⟩⟩
  obtain ⟨κ, inf_place_fld_8, hκ⟩ := z.core_arithmetic_prop_of_matrix_lem_110
  refine ⟨κ / z.i d, div_ne_zero inf_place_fld_8 ((map_ne_zero z.i).2 d₀), funext fun b => ?_⟩
  rw [artin_galois_eq_of_matrix_lem_2 c₀ e z.absDef_314.1, hκ]
  have : z.i d ≠ 0 := (map_ne_zero z.i).2 d₀
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, y]
  rw [hz] at this ⊢
  simp only [ArtinGaloisStruct12, RingHom.comp_apply, IntermediateField.algebraMap_apply, IntermediateField.coe_mul,
    map_mul] at this ⊢
  field_simp

theorem artin_galois_eq_lem_1916 {L : AlgClosureLoc10} {G δ : ℕ} (d : L) (v : (Fin δ → Option (Option (Fin G))) → L) :
    mvpolyPolyAbsDef_2 (fun m => d * v m) = .C (.C (d : AlgebraicNumbers)) * mvpolyPolyAbsDef_2 v := by
  simp only [mvpolyPolyAbsDef_2, Finset.mul_sum, IntermediateField.coe_mul, map_mul, mul_assoc]

theorem artin_galois_eq_lem_3994 {L : AlgClosureLoc10} {G δ : ℕ} {d : L} (d₀ : d ≠ 0)
    {v : (Fin δ → Option (Option (Fin G))) → L}
    (h : IsMvpolyPolyMatrixLtPred (mvpolyPolyAbsDef_2 v)) : IsMvpolyPolyMatrixLtPred (mvpolyPolyAbsDef_2 fun m => d * v m) := by
  have c₀ : (MvPolynomial.C (d : AlgebraicNumbers) : MvPolynomial (Fin G) AlgebraicNumbers) ≠ 0 := by simpa using d₀
  rw [artin_galois_eq_lem_1916]
  refine ⟨by rw [Polynomial.natDegree_C_mul c₀]; exact h.1, ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_C]
  refine Polynomial.Separable.unit_mul (Polynomial.isUnit_C.2 (Ne.isUnit ?_)) h.2
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 c₀

theorem log_ne_zero_of_finrank_lem [Algebra AlgebraicNumbers ℂ] (hC : IsMvpolyPolyLogHeightExistsPred) (hR : IsMvpolyPolyLogHeightExistsPred62) (hM : IsFinrankLogExpExistsPred) {G M : ℕ}
    {L : AlgClosureLoc10} [NumberField L] (z : WittSubspaceNs800 G M L) (hz : z.i = ArtinGaloisStruct12 L) (M₀ : M ≠ 0)
    (hdvd : 4 * (wittSubspaceDef_174 G 4).factorial ∣ M) {f : Option (Fin G) → MatrixLinearNs1568 (Fin G) 4} (hf : MatrixLinearNs220 z.Ω f)
    {D : ℕ}
    (hD : finrank ℚ L ≤ D) : ∃ k : ℕ, k ≠ 0 ∧
      Real.log k ≤ ((G + wittSubspaceDef_174 G 4 + 16 ^ G + D : ℕ) + 2 : ℝ) ^ 9 *
        (1 + 2 * ((G + 2 : ℝ) ^ wittSubspaceDef_174 G 4 *
          ((G + 2 : ℝ) ^ wittSubspaceDef_174 G 4 * D + wittSubspaceDef_174 G 4 * logHeight z.y))) ∧
      ∃ u₀ l Φ, Arithmetic2.AbelianHeights.RelativeForm.PolynomialRingsNs504 (matrixDef_636 z.Ω) f L (wittSubspaceDef_174 G 4) k u₀ l Φ := by
  set δ := wittSubspaceDef_174 G 4
  set A : ℝ := (G + 2 : ℝ) ^ δ
  set H : ℝ := 2 * (A * (A * D + δ * logHeight z.y))
  have h₀ := logHeight_nonneg z.y
  have A₀ : 0 ≤ A := by positivity
  have core_arithmetic_eq_lem_15176 : ∀ i, ∃ v : (Fin δ → Option (Option (Fin G))) → L, IsMvpolyPolyMatrixLtPred (mvpolyPolyAbsDef_2 v) ∧
      (∀ m, IsIntegral ℤ (v m) ∧ house (v m) ≤ Real.exp H) ∧ ∀ b, matrixDef_636 z.Ω b (f none) ≠ 0 →
        (mvpolyPolyAbsDef_2 v).eval₂ (MvPolynomial.aeval (ncard_supp_eq_zero_of_lin_indep_lem (matrixDef_636 z.Ω) f b)).toRingHom
          (artin_galois_eq_lem_56 (matrixDef_636 z.Ω) f b i) = 0 := by
    intro i
    obtain ⟨v, sep, ht, ev⟩ := hR G M L z hz M₀ hdvd f i hf
    have v₀ : v ≠ 0 := by
      rintro rfl
      simp [mvpolyPolyAbsDef_2, IsMvpolyPolyMatrixLtPred] at sep
    obtain ⟨d, d₀, hd⟩ := (hC L _ v).1 v₀
    refine ⟨fun m => d * v m, artin_galois_eq_lem_3994 d₀ sep, fun m => ⟨(hd m).1, (hd m).2.trans ?_⟩, fun b hb => ?_⟩
    · have hF : (finrank ℚ L : ℝ) ≤ D := by exact_mod_cast hD
      simp only [H]
      gcongr
      calc logHeight v ≤ A * (A * finrank ℚ L + δ * logHeight z.y) := ht
        _ ≤ A * (A * D + δ * logHeight z.y) := by gcongr
    · rw [artin_galois_eq_lem_1916, Polynomial.eval₂_mul, ev b hb, mul_zero]
  choose v core_arithmetic_eq_lem_15176 using core_arithmetic_eq_lem_15176
  obtain ⟨u₀, k, k₀, hk, heq⟩ := hM L (MatrixLinearNs1568 (Fin G) 4) G δ (G + δ + 16 ^ G + D) H v
    (by rw [log_height_exp_card_exists_lem]; linarith) (by positivity) fun i => ⟨(core_arithmetic_eq_lem_15176 i).1, (core_arithmetic_eq_lem_15176 i).2.1⟩
  refine ⟨k, k₀, by exact_mod_cast hk, u₀, fun i => (mvpolyPolyAbsDef_2 (v i)).leadingCoeff,
    fun i => (mvpolyPolyAbsDef_2 (v i)).integralNormalization, fun i => ⟨heq i, fun b hb => ?_⟩⟩
  rw [show MvPolynomial.aeval (ncard_supp_eq_zero_of_lin_indep_lem (matrixDef_636 z.Ω) f b) (mvpolyPolyAbsDef_2 (v i)).leadingCoeff =
      (MvPolynomial.aeval (ncard_supp_eq_zero_of_lin_indep_lem (matrixDef_636 z.Ω) f b)).toRingHom (mvpolyPolyAbsDef_2 (v i)).leadingCoeff from rfl,
    Polynomial.integralNormalization_eval₂_leadingCoeff_mul (core_arithmetic_eq_lem_15176 i).1.1, (core_arithmetic_eq_lem_15176 i).2.2 b hb, mul_zero]

theorem log_le_lem_582 {G D δ : ℕ} {F h lm abs_exists_lem_148 : ℝ} (hF : F ≤ D) (hF0 : 0 ≤ F) (h₀ : 0 ≤ h)
    (hm : lm ≤ 16 ^ G * (F * (2 * h)))
    (hk : abs_exists_lem_148 ≤ ((G + δ + 16 ^ G + D : ℕ) + 2 : ℝ) ^ 9 *
      (1 + 2 * ((G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h)))) :
    G * Real.log 4 + 2 * lm + abs_exists_lem_148 ≤
      ((G + δ + 16 ^ G + D : ℕ) + 2 : ℝ) ^ (2 * (G + δ + 16 ^ G + D) + 14) * (1 + h) := by
  set t := G + δ + 16 ^ G + D with ht
  set T : ℝ := (t : ℝ) + 2 with hT
  have coreArithmeticDef_1746 : (t : ℝ) ≤ T := by linarith
  have MatrixLinearNs352 : 2 ≤ T := by have : (0 : ℝ) ≤ t := t.cast_nonneg; linarith
  have MatrixLinearNs2180 : 0 ≤ T := by linarith
  have h_le_hyp_1668 : (G : ℝ) ≤ t := by exact_mod_cast (le_add_right (le_add_right (le_add_right le_rfl)) : G ≤ t)
  have hG : (G : ℝ) ≤ T := h_le_hyp_1668.trans coreArithmeticDef_1746
  have hD : (D : ℝ) ≤ T := le_trans (by exact_mod_cast (le_add_left le_rfl : D ≤ t)) coreArithmeticDef_1746
  have h_le_hyp_14614 : δ ≤ t := le_add_right (le_add_right (le_add_left le_rfl))
  have hδ : (δ : ℝ) ≤ T := le_trans (by exact_mod_cast h_le_hyp_14614) coreArithmeticDef_1746
  have h_norm_lt_hyp_22 : (16 : ℝ) ^ G ≤ T := le_trans (by exact_mod_cast (le_add_right (le_add_left le_rfl) : 16 ^ G ≤ t)) coreArithmeticDef_1746
  have PolynomialRingsNs736 : 4 ≤ T ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) MatrixLinearNs352 2
    norm_num at this
    exact this
  set X : ℝ := 1 + h with hX
  have PolynomialRingsNs1846 : 1 ≤ X := by linarith
  set P : ℝ := T ^ t with hP
  have PolynomialRingsNs244 : 1 ≤ P := one_le_pow₀ (by linarith)
  have BinaryPolynomial : 1 ≤ P ^ 2 := one_le_pow₀ PolynomialRingsNs244
  have hA : (G + 2 : ℝ) ^ δ ≤ P :=
    (pow_le_pow_left₀ (by positivity) (by linarith) δ).trans (pow_le_pow_right₀ (by linarith) h_le_hyp_14614)
  have h_ne_zero_hyp_1368 : 0 ≤ (G + 2 : ℝ) ^ δ := by positivity
  have CoreArithmeticNs646 : (0 : ℝ) ≤ D := D.cast_nonneg
  have core_arithmetic_prop_lem_2620 : (G + 2 : ℝ) ^ δ * D + δ * h ≤ P * T * X := by
    have e1 : (G + 2 : ℝ) ^ δ * D ≤ P * T := mul_le_mul hA hD CoreArithmeticNs646 (by linarith)
    have e2 : (δ : ℝ) * h ≤ P * T * h := by
      have : (δ : ℝ) ≤ P * T := hδ.trans (le_mul_of_one_le_left MatrixLinearNs2180 PolynomialRingsNs244)
      exact mul_le_mul_of_nonneg_right this h₀
    have matrix_linear_eq_lem_9940 : P * T * X = P * T + P * T * h := by rw [hX]; ring
    linarith
  have hH : 1 + 2 * ((G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h)) ≤ T ^ 3 * P ^ 2 * X := by
    have e1 : (G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h) ≤ P * (P * T * X) :=
      mul_le_mul hA core_arithmetic_prop_lem_2620 (by positivity) (by linarith)
    have e2 : (1 : ℝ) ≤ P ^ 2 * (T * X) := by
      have : (1 : ℝ) ≤ T * X := by
        have := mul_le_mul MatrixLinearNs352 PolynomialRingsNs1846 zero_le_one MatrixLinearNs2180
        linarith
      have := mul_le_mul BinaryPolynomial this zero_le_one (by positivity)
      linarith
    have matrix_linear_eq_lem_9940 : 3 * T ≤ T ^ 3 := by
      have := mul_le_mul_of_nonneg_left PolynomialRingsNs736 MatrixLinearNs2180
      have e : T ^ 3 = T * T ^ 2 := by ring
      linarith
    have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_right matrix_linear_eq_lem_9940 (by positivity : (0 : ℝ) ≤ P ^ 2 * X)
    have matrix_linear_eq_lem_8308 : P * (P * T * X) = P ^ 2 * (T * X) := by ring
    have core_arithmetic_eq_lem_18972 : 3 * T * (P ^ 2 * X) = 3 * (P ^ 2 * (T * X)) := by ring
    have h_eq_hyp_5750 : T ^ 3 * (P ^ 2 * X) = T ^ 3 * P ^ 2 * X := by ring
    linarith
  have hlk : abs_exists_lem_148 ≤ T ^ 12 * P ^ 2 * X := by
    refine hk.trans ?_
    calc T ^ 9 * (1 + 2 * ((G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h)))
        ≤ T ^ 9 * (T ^ 3 * P ^ 2 * X) := by gcongr
      _ = T ^ 12 * P ^ 2 * X := by ring
  have hlm : 2 * lm ≤ 4 * T ^ 2 * X := by
    have e1 : (16 : ℝ) ^ G * (F * (2 * h)) ≤ T * (T * (2 * h)) := by
      gcongr
      exact hF.trans hD
    have e2 : 4 * T ^ 2 * h ≤ 4 * T ^ 2 * X := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have matrix_linear_eq_lem_9940 : T * (T * (2 * h)) = 2 * T ^ 2 * h := by ring
    linarith
  have h_lt_hyp_74 : G * Real.log 4 ≤ 3 * T ^ 2 * X := by
    have e1 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have e2 : (G : ℝ) * Real.log 4 ≤ T * 3 := mul_le_mul hG e1 (Real.log_nonneg (by norm_num)) MatrixLinearNs2180
    have matrix_linear_eq_lem_9940 : T ≤ T ^ 2 := by
      have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ T) MatrixLinearNs2180
      have e : T ^ 2 = T * T := by ring
      linarith
    have matrix_linear_eq_lem_662 : 3 * T ^ 2 ≤ 3 * T ^ 2 * X := le_mul_of_one_le_right (by positivity) PolynomialRingsNs1846
    linarith
  have key : 7 * T ^ 2 ≤ T ^ 12 * P ^ 2 := by
    have a2 : (7 : ℝ) ≤ T ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) MatrixLinearNs352 10)
    calc 7 * T ^ 2 ≤ T ^ 10 * T ^ 2 := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ ≤ T ^ 10 * T ^ 2 * P ^ 2 := le_mul_of_one_le_right (by positivity) BinaryPolynomial
      _ = T ^ 12 * P ^ 2 := by ring
  have mvpoly_poly_eq_lem_1986 : 2 * (T ^ 12 * P ^ 2) ≤ T ^ 14 * P ^ 2 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ T ^ 2)
      (by positivity : (0 : ℝ) ≤ T ^ 12 * P ^ 2)
    have e : T ^ 14 * P ^ 2 = T ^ 2 * (T ^ 12 * P ^ 2) := by ring
    linarith
  have fin : T ^ (2 * t + 14) = T ^ 14 * P ^ 2 := by rw [pow_add, pow_mul', ← hP, mul_comm]
  rw [fin]
  have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_right key (by linarith : (0 : ℝ) ≤ X)
  have linear_recurrence_eq_lem_500 := mul_le_mul_of_nonneg_right mvpoly_poly_eq_lem_1986 (by linarith : (0 : ℝ) ≤ X)
  have e1 : 3 * T ^ 2 * X + 4 * T ^ 2 * X = 7 * T ^ 2 * X := by ring
  have e2 : 2 * (T ^ 12 * P ^ 2) * X = 2 * (T ^ 12 * P ^ 2 * X) := by ring
  linarith

end ArtinGaloisNs1392

open ArtinGaloisNs1392 in
theorem mvpolyPolyDerivDef_4 : IsMatrixNeZeroPred → IsMvpolyPolyLogHeightExistsPred → IsMvpolyPolyLogHeightExistsPred62 → IsFinrankLogExpExistsPred → CardNatDegStruct := by
  intro hA hC hR hM _ G M L _ z hz M₀ hdvd f D hf hD
  obtain ⟨m, m₀, hm, matrix_linear_le_lem_250⟩ := log_height_finrank_log_ne_zero_lem_4 hA hC z hz (dvd_trans (dvd_mul_right 4 _) hdvd) M₀
  obtain ⟨k, k₀, hk, u₀, l, Φ, heq⟩ := log_ne_zero_of_finrank_lem hC hR hM z hz M₀ hdvd hf hD
  refine ⟨4 ^ G * m ^ 2 * k, mul_ne_zero (mul_ne_zero (pow_ne_zero _ four_ne_zero) (pow_ne_zero _ m₀)) k₀, ?_,
    artin_galois_prop_lem_1092 matrix_linear_le_lem_250 k, u₀, l, Φ, artin_galois_prop_of_mvpoly_poly_lem_182 heq _⟩
  have e : Real.log ((4 ^ G * m ^ 2 * k : ℕ) : ℝ) = G * Real.log 4 + 2 * Real.log m + Real.log k := by
    push_cast
    rw [Real.log_mul (by positivity) (by exact_mod_cast k₀), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have key := log_le_lem_582 (δ := wittSubspaceDef_174 G 4) (by exact_mod_cast hD) (Nat.cast_nonneg _)
    (logHeight_nonneg z.y) hm hk
  rw [e, abelianHeightsDef_440]
  push_cast at key ⊢
  exact key

end CoreArithmeticNs2522.RelativeForm
